import FormalDP.Statistics.DensityModels.Score
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Defs
import FormalDP.Analysis.Lp

/-!
# Statistics / DensityModels / Differentiation

Directional expansions of density differences in L¹ identify their first-order norms.
-/

section

/-! The L1 norm expansion behind `prop:directional-envelope-tv`.
The identification of half the density L1 distance with probability TV is separate. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A Banach-valued derivative controls the two-sided absolute increment ratio. -/
theorem norm_increment_ratio_tendsto (F : ℝ → H) (v : H) (hF : HasDerivAt F v 0) :
    Tendsto (fun t => ‖F t - F 0‖ / |t|) (𝓝[≠] (0 : ℝ)) (𝓝 ‖v‖) := by
  simpa only [zero_add, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul] using
    hF.tendsto_slope_zero.norm

/-- Directional restriction of a Frechet derivative gives the same norm expansion. -/
theorem norm_directional_increment_ratio_tendsto {p : ℕ}
    (F : E p → H) (D : E p →L[ℝ] H) (θ h : E p) (hF : HasFDerivAt F D θ) :
    Tendsto (fun t : ℝ => ‖F (θ + t • h) - F θ‖ / |t|)
      (𝓝[≠] (0 : ℝ)) (𝓝 ‖D h‖) := by
  have hp : HasDerivAt (fun t : ℝ => θ + t • h) h 0 := by
    convert! (hasDerivAt_const (0 : ℝ) θ).add ((hasDerivAt_id (0 : ℝ)).smul_const h) using 1
    simp
  have hd : HasDerivAt (fun t : ℝ => F (θ + t • h)) (D h) 0 := by
    exact (by simpa using hF : HasFDerivAt F D (θ + (0 : ℝ) • h)).comp_hasDerivAt 0 hp
  simpa using norm_increment_ratio_tendsto _ _ hd

/-- First-order distance from a smooth local model to an arbitrary affine
comparison direction, including directions outside the model tangent image. -/
theorem norm_directional_affine_comparison_ratio_tendsto {p : ℕ}
    (F : E p → H) (D : E p →L[ℝ] H) (θ h : E p) (g : H)
    (hF : HasFDerivAt F D θ) :
    Tendsto (fun t : ℝ => ‖F (θ + t • h) - (F θ + t • g)‖ / |t|)
      (𝓝[≠] (0 : ℝ)) (𝓝 ‖D h - g‖) := by
  have hp : HasDerivAt (fun t : ℝ => θ + t • h) h 0 := by
    convert! (hasDerivAt_const (0 : ℝ) θ).add
      ((hasDerivAt_id (0 : ℝ)).smul_const h) using 1
    simp
  have hd : HasDerivAt (fun t : ℝ => F (θ + t • h)) (D h) 0 := by
    exact (by simpa using hF : HasFDerivAt F D (θ + (0 : ℝ) • h)).comp_hasDerivAt 0 hp
  have ha : HasDerivAt (fun t : ℝ => F θ + t • g) g 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (F θ)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const g) using 1
    simp
  simpa using norm_increment_ratio_tendsto _ _ (hd.sub ha)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Half-L1 density distance; its probability interpretation must be justified separately. -/
def densityHalfL1 (f k : X → ℝ) (μ : Measure X) : ℝ :=
  (∫ x, ‖f x - k x‖ ∂μ) / 2

theorem densityHalfL1_eq_norm (f k : X → ℝ) (hf : Integrable f μ) (hk : Integrable k μ) :
    densityHalfL1 f k μ = ‖hf.toL1 f - hk.toL1 k‖ / 2 := by
  rw [densityHalfL1, integral_norm_sub_eq_toL1_dist f k hf hk, dist_eq_norm]

/-- Exact factor one-half and both signs of the scalar increment are retained. -/
theorem densityHalfL1_ratio_tendsto (f : ℝ → X → ℝ) (hf : ∀ t, Integrable (f t) μ)
    (g : X → ℝ) (hg : Integrable g μ)
    (hd : HasDerivAt (fun t => (hf t).toL1 (f t)) (hg.toL1 g) 0) :
    Tendsto (fun t => densityHalfL1 (f t) (f 0) μ / |t|)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((∫ x, ‖g x‖ ∂μ) / 2)) := by
  have he := (norm_increment_ratio_tendsto _ _ hd).div_const 2
  simp_rw [densityHalfL1_eq_norm _ _ (hf _) (hf 0)]
  rw [integral_norm_eq_toL1_norm g hg]
  convert he using 1
  funext t
  ring

/-- The directional density mass equals the probability score absolute moment. -/
theorem densityScore_directional_mass (k : X → ℝ≥0) (hk : AEMeasurable k μ)
    {p : ℕ} (s : Score (μ.withDensity fun x => k x) p) (h : E p) :
    (∫ x, ‖⟪densityWeightedScore k s x, h⟫‖ ∂μ) =
      ∫ x, ‖⟪s.toFun x, h⟫‖ ∂μ.withDensity (fun x => k x) := by
  rw [integral_withDensity_eq_integral_smul₀ hk]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [densityWeightedScore, real_inner_smul_left, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (k x).coe_nonneg, NNReal.smul_def, smul_eq_mul]

/-- Under the directional density derivative identity, the coefficient is half the
probability score absolute moment. Probability-TV identification remains a separate step. -/
theorem densityHalfL1_score_ratio_tendsto (f : ℝ → X → ℝ)
    (hf : ∀ t, Integrable (f t) μ) (k : X → ℝ≥0) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => k x)]
    {p : ℕ} (s : Score (μ.withDensity fun x => k x) p) (h : E p)
    (hd : HasDerivAt (fun t => (hf t).toL1 (f t))
      (((densityWeightedScore_integrable k hk s).inner_const (𝕜 := ℝ) h).toL1
        (fun x => ⟪densityWeightedScore k s x, h⟫)) 0) :
    Tendsto (fun t => densityHalfL1 (f t) (f 0) μ / |t|) (𝓝[≠] (0 : ℝ))
      (𝓝 ((∫ x, ‖⟪s.toFun x, h⟫‖ ∂μ.withDensity (fun x => k x)) / 2)) := by
  rw [← densityScore_directional_mass k hk s h]
  exact densityHalfL1_ratio_tendsto f hf _ _ hd
end FormalDP
end

end

section

/-! Finite-dimensional reconstruction of an L1-valued density derivative.
This connects operator-valued derivative continuity to vector L1 continuity. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- Insert a scalar coordinate into a fixed Euclidean basis direction. -/
def l1CoordinateEmbedding (i : Fin p) : Lp ℝ 1 μ →L[ℝ] Lp (E p) 1 μ :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin p) ℝ i)).compLpL 1 μ

/-- Reconstruct the vector density derivative from its scalar directional derivatives. -/
def l1DerivativeVector (D : E p →L[ℝ] Lp ℝ 1 μ) : Lp (E p) 1 μ :=
  ∑ i : Fin p, l1CoordinateEmbedding i (D (EuclideanSpace.basisFun (Fin p) ℝ i))

theorem continuous_l1DerivativeVector :
    Continuous (l1DerivativeVector : (E p →L[ℝ] Lp ℝ 1 μ) → Lp (E p) 1 μ) := by
  unfold l1DerivativeVector
  fun_prop

theorem l1CoordinateEmbedding_coe (i : Fin p) (u : Lp ℝ 1 μ) :
    l1CoordinateEmbedding i u =ᵐ[μ]
      fun x => u x • EuclideanSpace.basisFun (Fin p) ℝ i :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- Only almost-everywhere coordinate identities are needed. -/
theorem l1DerivativeVector_eq_toL1 (D : E p →L[ℝ] Lp ℝ 1 μ)
    (g : X → E p) (hg : Integrable g μ)
    (hcoord : ∀ i : Fin p, D (EuclideanSpace.basisFun (Fin p) ℝ i) =ᵐ[μ] fun x => g x i) :
    l1DerivativeVector D = hg.toL1 g := by
  apply Lp.ext
  have he := fun i : Fin p => l1CoordinateEmbedding_coe i
    (D (EuclideanSpace.basisFun (Fin p) ℝ i))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i : Fin p => l1CoordinateEmbedding i (D (EuclideanSpace.basisFun (Fin p) ℝ i))),
    ae_all_iff.mpr he, ae_all_iff.mpr hcoord, hg.coeFn_toL1] with x hsum he hc hgx
  change (∑ i : Fin p, l1CoordinateEmbedding i
    (D (EuclideanSpace.basisFun (Fin p) ℝ i))) x = _
  rw [hsum, hgx]
  simp only [Finset.sum_apply]
  simp_rw [he, hc]
  exact (EuclideanSpace.basisFun (Fin p) ℝ).sum_repr (g x)

variable {T : Type*} [TopologicalSpace T]

theorem continuousAt_vectorDensity_of_derivative (D : T → E p →L[ℝ] Lp ℝ 1 μ)
    (g : T → X → E p) (hg : ∀ θ, Integrable (g θ) μ) {θ₀ : T}
    (hD : ContinuousAt D θ₀)
    (hcoord : ∀ θ (i : Fin p), D θ (EuclideanSpace.basisFun (Fin p) ℝ i) =ᵐ[μ]
      fun x => g θ x i) :
    ContinuousAt (fun θ => (hg θ).toL1 (g θ)) θ₀ := by
  have he : (fun θ => (hg θ).toL1 (g θ)) = fun θ => l1DerivativeVector (D θ) :=
    funext fun θ => (l1DerivativeVector_eq_toL1 (D θ) (g θ) (hg θ) (hcoord θ)).symm
  rw [he]
  exact continuous_l1DerivativeVector.continuousAt.comp hD
end FormalDP
end

end

section

/-! The open-domain C1-to-vector-L1 bridge for `ass:score-density-l1`.
Scalar L1 derivatives determine a continuous vector L1 representative. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- No regularity outside the open parameter domain is required. -/
theorem continuous_vectorDensity_of_C1 (U : Set (E p)) (hU : IsOpen U)
    (F : E p → Lp ℝ 1 μ) (hF : ContDiffOn ℝ 1 F U)
    (g : U → X → E p) (hg : ∀ θ, Integrable (g θ) μ)
    (hcoord : ∀ (θ : U) (i : Fin p),
      fderiv ℝ F θ.val (EuclideanSpace.basisFun (Fin p) ℝ i) =ᵐ[μ]
        fun x => g θ x i) :
    Continuous (fun θ : U => (hg θ).toL1 (g θ)) := by
  have hD : Continuous (fun θ : U => fderiv ℝ F θ.val) :=
    continuousOn_iff_continuous_restrict.mp
      (hF.continuousOn_fderiv_of_isOpen hU le_rfl)
  have he : (fun θ : U => (hg θ).toL1 (g θ)) =
      fun θ : U => l1DerivativeVector (fderiv ℝ F θ.val) :=
    funext fun θ => (l1DerivativeVector_eq_toL1 _ _ (hg θ) (hcoord θ)).symm
  rw [he]
  exact continuous_l1DerivativeVector.comp hD
end FormalDP
end

end

section

/-! An explicit open-domain realization of `ass:score-density-l1`, with the
centered L2 score data used by `lem:score-density-stability`. DQM is not asserted here. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- All regularity and probability requirements are fields to be verified by a model.
The scalar L1 map is tied to the actual densities almost everywhere on the domain. -/
structure C1DensityScoreModel (μ : Measure X) (U : Set (E p)) where
  open_domain : IsOpen U
  density : E p → X → ℝ≥0
  measurable_density : ∀ θ : U, AEMeasurable (density θ.val) μ
  probability : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ.val x)
  score : ∀ θ : U, Score (μ.withDensity fun x => density θ.val x) p
  densityMap : E p → Lp ℝ 1 μ
  densityMap_eq : ∀ θ : U, densityMap θ.val =ᵐ[μ] fun x => (density θ.val x : ℝ)
  smooth : ContDiffOn ℝ 1 densityMap U
  derivative_eq : ∀ (θ : U) (i : Fin p),
    fderiv ℝ densityMap θ.val (EuclideanSpace.basisFun (Fin p) ℝ i) =ᵐ[μ]
      fun x => densityWeightedScore (density θ.val) (score θ) x i

namespace C1DensityScoreModel
variable {U : Set (E p)} (M : C1DensityScoreModel μ U)

instance probabilityAt (θ : U) :
    IsProbabilityMeasure (μ.withDensity fun x => M.density θ.val x) := M.probability θ

/-- The vector L1 continuity needed in the stability proof is derived, not assumed. -/
theorem continuous_densityScore :
    Continuous (fun θ : U =>
      (densityWeightedScore_integrable (M.density θ.val) (M.measurable_density θ) (M.score θ)).toL1
        (densityWeightedScore (M.density θ.val) (M.score θ))) :=
  continuous_vectorDensity_of_C1 U M.open_domain M.densityMap M.smooth
    (fun θ => densityWeightedScore (M.density θ.val) (M.score θ))
    (fun θ => densityWeightedScore_integrable _ (M.measurable_density θ) (M.score θ))
    M.derivative_eq

end C1DensityScoreModel
end FormalDP
end

end

section

/-! Arbitrary directional derivatives for `prop:directional-envelope-tv`.
Coordinate identities suffice for every parameter direction. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

theorem l1Derivative_apply_ae (D : E p →L[ℝ] Lp ℝ 1 μ) (g : X → E p)
    (hcoord : ∀ i : Fin p, D (EuclideanSpace.basisFun (Fin p) ℝ i) =ᵐ[μ] fun x => g x i)
    (h : E p) : D h =ᵐ[μ] fun x => ⟪g x, h⟫ :=
  lpDerivative_apply_ae D g hcoord h

theorem l1Derivative_apply_eq_toL1 (D : E p →L[ℝ] Lp ℝ 1 μ)
    (g : X → E p) (hg : Integrable g μ)
    (hcoord : ∀ i : Fin p, D (EuclideanSpace.basisFun (Fin p) ℝ i) =ᵐ[μ] fun x => g x i)
    (h : E p) : D h = (hg.inner_const (𝕜 := ℝ) h).toL1 (fun x => ⟪g x, h⟫) := by
  apply Lp.ext
  exact (l1Derivative_apply_ae D g hcoord h).trans
    ((hg.inner_const (𝕜 := ℝ) h).coeFn_toL1.symm)

namespace C1DensityScoreModel
variable {U : Set (E p)} (M : C1DensityScoreModel μ U)

/-- The derivative in any direction is the density-weighted directional score in L1. -/
theorem derivative_apply_eq (θ : U) (h : E p) :
    fderiv ℝ M.densityMap θ.val h =
      (((densityWeightedScore_integrable (M.density θ.val) (M.measurable_density θ) (M.score θ)).inner_const
        (𝕜 := ℝ) h).toL1 (fun x => ⟪densityWeightedScore (M.density θ.val) (M.score θ) x, h⟫)) :=
  l1Derivative_apply_eq_toL1 _ _ (densityWeightedScore_integrable _ (M.measurable_density θ) (M.score θ))
    (M.derivative_eq θ) h

/-- The L1 derivative norm is the probability absolute score moment, with no missing density factor. -/
theorem norm_derivative_apply (θ : U) (h : E p) :
    ‖fderiv ℝ M.densityMap θ.val h‖ =
      ∫ x, ‖⟪(M.score θ).toFun x, h⟫‖ ∂μ.withDensity (fun x => M.density θ.val x) := by
  rw [M.derivative_apply_eq θ h, ← integral_norm_eq_toL1_norm]
  exact densityScore_directional_mass _ (M.measurable_density θ) (M.score θ) h

/-- The C1 density map gives the two-sided L1 norm increment in an arbitrary direction. -/
theorem densityMap_directional_ratio (θ : U) (h : E p) :
    Filter.Tendsto (fun t : ℝ => ‖M.densityMap (θ.val + t • h) - M.densityMap θ.val‖ / |t|)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x, ‖⟪(M.score θ).toFun x, h⟫‖ ∂μ.withDensity (fun x => M.density θ.val x))) := by
  rw [← M.norm_derivative_apply θ h]
  apply norm_directional_increment_ratio_tendsto
  exact ((M.smooth.differentiableOn (by norm_num)) θ.val θ.property).differentiableAt
    (M.open_domain.mem_nhds θ.property) |>.hasFDerivAt
end C1DensityScoreModel
end FormalDP
end

end
