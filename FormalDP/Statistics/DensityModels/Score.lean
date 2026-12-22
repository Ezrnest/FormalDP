import FormalDP.Statistics.Scores.Basic
import FormalDP.LinearAlgebra.Operators
import FormalDP.LinearAlgebra.HilbertSchmidt

/-!
# Statistics / DensityModels / Score

Integrating bounded statistics against density derivatives controls their score Gram matrices.
-/

section

/-! L1 density-derivative operators over a common dominating measure,
for `ass:score-density-l1` and `lem:score-density-stability`.
These are not probability-measure score operators until a density bridge is proved. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}

/-- Fixing an anchor translates any diameter-one statistic into the unit ball. -/
def UnitDiameterStatistic.anchor (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) : UnitDiameterStatistic X (E d) :=
  Φ.translate (-Φ.toFun x₀)

theorem UnitDiameterStatistic.anchor_norm_le (Φ : UnitDiameterStatistic X (E d)) (x₀ x : X) :
    ‖(Φ.anchor x₀).toFun x‖ ≤ 1 := by
  simpa only [UnitDiameterStatistic.anchor, UnitDiameterStatistic.translate, ← sub_eq_add_neg] using Φ.diameter_le x x₀

theorem UnitDiameterStatistic.anchor_diameter (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) :
    diameter (Φ.anchor x₀).toFun = diameter Φ.toFun :=
  diameter_translate Φ.toFun (-Φ.toFun x₀)

theorem densityScore_integrand_integrable {g : X → E p} (hg : Integrable g μ)
    (Φ : UnitDiameterStatistic X (E d)) (hΦ : ∀ x, ‖Φ.toFun x‖ ≤ 1) (h : E p) :
    Integrable (fun x => ⟪g x, h⟫ • Φ.toFun x) μ := by
  apply (hg.norm.mul_const ‖h‖).mono'
  · exact (hg.inner_const (𝕜 := ℝ) h).aestronglyMeasurable.smul Φ.measurable_toFun.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hΦ x) (norm_nonneg _)).trans
      (by simpa using norm_inner_le_norm (𝕜 := ℝ) (g x) h)


/-- Integration against the vector density derivative; the dominating measure need not be finite. -/
def densityScoreOperator (g : X → E p) (hg : Integrable g μ)
    (Φ : UnitDiameterStatistic X (E d)) (hΦ : ∀ x, ‖Φ.toFun x‖ ≤ 1) : E p →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h => ∫ x, ⟪g x, h⟫ • Φ.toFun x ∂μ
    map_add' := by
      intro h k
      simp only [inner_add_right, add_smul]
      exact integral_add (densityScore_integrand_integrable hg Φ hΦ h)
        (densityScore_integrand_integrable hg Φ hΦ k)
    map_smul' := by
      intro r h
      simp only [inner_smul_right, mul_smul]
      exact integral_smul r _ }

@[simp] theorem densityScoreOperator_apply (g : X → E p) (hg : Integrable g μ)
    (Φ : UnitDiameterStatistic X (E d)) (hΦ : ∀ x, ‖Φ.toFun x‖ ≤ 1) (h : E p) :
    densityScoreOperator g hg Φ hΦ h = ∫ x, ⟪g x, h⟫ • Φ.toFun x ∂μ := rfl

/-- The estimate is uniform over all normalized diameter-one statistics and all output dimensions. -/
theorem densityScoreOperator_norm_le (g : X → E p) (hg : Integrable g μ)
    (Φ : UnitDiameterStatistic X (E d)) (hΦ : ∀ x, ‖Φ.toFun x‖ ≤ 1) :
    ‖densityScoreOperator g hg Φ hΦ‖ ≤ ∫ x, ‖g x‖ ∂μ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro h
  rw [densityScoreOperator_apply]
  calc
    _ ≤ ∫ x, ‖⟪g x, h⟫ • Φ.toFun x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖g x‖ * ‖h‖ ∂μ := by
      apply integral_mono (densityScore_integrand_integrable hg Φ hΦ h).norm (hg.norm.mul_const _)
      intro x
      dsimp only
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hΦ x) (norm_nonneg _)).trans
        (by simpa using norm_inner_le_norm (𝕜 := ℝ) (g x) h)
    _ = _ := integral_mul_const _ _

theorem densityScoreOperator_sub (g k : X → E p) (hg : Integrable g μ) (hk : Integrable k μ)
    (Φ : UnitDiameterStatistic X (E d)) (hΦ : ∀ x, ‖Φ.toFun x‖ ≤ 1) :
    densityScoreOperator (g - k) (hg.sub hk) Φ hΦ =
      densityScoreOperator g hg Φ hΦ - densityScoreOperator k hk Φ hΦ := by
  apply ContinuousLinearMap.ext
  intro h
  simp only [densityScoreOperator_apply, Pi.sub_apply, inner_sub_left, sub_smul, sub_apply]
  exact integral_sub (densityScore_integrand_integrable hg Φ hΦ h)
    (densityScore_integrand_integrable hk Φ hΦ h)

/-- The operator depends only on the almost-everywhere class of its density derivative. -/
theorem densityScoreOperator_congr_ae (g k : X → E p) (hg : Integrable g μ)
    (hk : Integrable k μ) (heq : g =ᵐ[μ] k)
    (Φ : UnitDiameterStatistic X (E d)) (hΦ : ∀ x, ‖Φ.toFun x‖ ≤ 1) :
    densityScoreOperator g hg Φ hΦ = densityScoreOperator k hk Φ hΦ := by
  apply ContinuousLinearMap.ext
  intro h
  simp only [densityScoreOperator_apply]
  apply integral_congr_ae
  filter_upwards [heq] with x hx
  rw [hx]

/-- L1 changes of the vector density derivative control operator changes with constant one. -/
theorem densityScoreOperator_dist_le (g k : X → E p) (hg : Integrable g μ) (hk : Integrable k μ)
    (Φ : UnitDiameterStatistic X (E d)) (hΦ : ∀ x, ‖Φ.toFun x‖ ≤ 1) :
    dist (densityScoreOperator g hg Φ hΦ) (densityScoreOperator k hk Φ hΦ) ≤
      ∫ x, ‖g x - k x‖ ∂μ := by
  rw [dist_eq_norm, ← densityScoreOperator_sub]
  exact densityScoreOperator_norm_le (g - k) (hg.sub hk) Φ hΦ

/-- Gram information inherits the L1 perturbation bound. This is an operator-norm estimate;
the manuscript's Hilbert--Schmidt conversion is a separate finite-dimensional step. -/
theorem densityScoreOperator_gram_dist_le (g k : X → E p) (hg : Integrable g μ) (hk : Integrable k μ)
    (Φ : UnitDiameterStatistic X (E d)) (hΦ : ∀ x, ‖Φ.toFun x‖ ≤ 1) :
    dist (gram (densityScoreOperator g hg Φ hΦ)) (gram (densityScoreOperator k hk Φ hΦ)) ≤
      ((∫ x, ‖g x‖ ∂μ) + ∫ x, ‖k x‖ ∂μ) * (∫ x, ‖g x - k x‖ ∂μ) := by
  rw [dist_eq_norm]
  apply (gram_sub_norm_le _ _).trans
  apply mul_le_mul
  · exact add_le_add (densityScoreOperator_norm_le g hg Φ hΦ) (densityScoreOperator_norm_le k hk Φ hΦ)
  · simpa only [dist_eq_norm] using densityScoreOperator_dist_le g k hg hk Φ hΦ
  · exact norm_nonneg _
  · exact add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
end FormalDP
end

end

section

/-! Anchor-independent normalization for `lem:score-density-stability`.
The vector density derivative is assumed integrable with integral zero. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}

/-- Diameter boundedness suffices for the unnormalized integrand as well. -/
theorem densityScore_raw_integrable (g : X → E p) (hg : Integrable g μ)
    (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) (h : E p) :
    Integrable (fun x => ⟪g x, h⟫ • Φ.toFun x) μ := by
  have ha := densityScore_integrand_integrable hg (Φ.anchor x₀) (Φ.anchor_norm_le x₀) h
  have hc := (hg.inner_const (𝕜 := ℝ) h).smul_const (Φ.toFun x₀)
  apply (ha.add hc).congr
  filter_upwards [] with x
  change ⟪g x, h⟫ • (Φ.toFun x + -Φ.toFun x₀) +
    ⟪g x, h⟫ • Φ.toFun x₀ = ⟪g x, h⟫ • Φ.toFun x
  module

theorem densityScore_mean_inner (g : X → E p) (hg : Integrable g μ)
    (hzero : ∫ x, g x ∂μ = 0) (h : E p) :
    (∫ x, ⟪g x, h⟫ ∂μ) = 0 := by
  have he := integral_inner (𝕜 := ℝ) hg h
  rw [hzero, inner_zero_right] at he
  simpa only [real_inner_comm h] using he

/-- Anchoring leaves the density-derivative integral unchanged. -/
theorem densityScore_anchor_integral (g : X → E p) (hg : Integrable g μ)
    (hzero : ∫ x, g x ∂μ = 0) (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) (h : E p) :
    densityScoreOperator g hg (Φ.anchor x₀) (Φ.anchor_norm_le x₀) h =
      ∫ x, ⟪g x, h⟫ • Φ.toFun x ∂μ := by
  rw [densityScoreOperator_apply]
  simp only [UnitDiameterStatistic.anchor, UnitDiameterStatistic.translate, smul_add]
  rw [integral_add (densityScore_raw_integrable g hg Φ x₀ h)
    ((hg.inner_const (𝕜 := ℝ) h).smul_const (-Φ.toFun x₀)),
    integral_smul_const, densityScore_mean_inner g hg hzero h, zero_smul, add_zero]

/-- No choice of a reference sample is retained by the normalized operator. -/
theorem densityScore_anchor_independent (g : X → E p) (hg : Integrable g μ)
    (hzero : ∫ x, g x ∂μ = 0) (Φ : UnitDiameterStatistic X (E d)) (x₀ x₁ : X) :
    densityScoreOperator g hg (Φ.anchor x₀) (Φ.anchor_norm_le x₀) =
      densityScoreOperator g hg (Φ.anchor x₁) (Φ.anchor_norm_le x₁) := by
  apply ContinuousLinearMap.ext
  intro h
  rw [densityScore_anchor_integral g hg hzero, densityScore_anchor_integral g hg hzero]

/-- Two density derivatives may use unrelated anchors without affecting the uniform bound. -/
theorem densityScore_anchored_dist_le (g k : X → E p) (hg : Integrable g μ) (hk : Integrable k μ)
    (hkzero : ∫ x, k x ∂μ = 0) (Φ : UnitDiameterStatistic X (E d)) (x₀ x₁ : X) :
    dist (densityScoreOperator g hg (Φ.anchor x₀) (Φ.anchor_norm_le x₀))
      (densityScoreOperator k hk (Φ.anchor x₁) (Φ.anchor_norm_le x₁)) ≤
      ∫ x, ‖g x - k x‖ ∂μ := by
  rw [densityScore_anchor_independent k hk hkzero Φ x₁ x₀]
  exact densityScoreOperator_dist_le g k hg hk (Φ.anchor x₀) (Φ.anchor_norm_le x₀)

/-- Gram information has the same bound when the two operators use different anchors. -/
theorem densityScore_anchored_gram_dist_le (g k : X → E p)
    (hg : Integrable g μ) (hk : Integrable k μ) (hkzero : ∫ x, k x ∂μ = 0)
    (Φ : UnitDiameterStatistic X (E d)) (x₀ x₁ : X) :
    dist (gram (densityScoreOperator g hg (Φ.anchor x₀) (Φ.anchor_norm_le x₀)))
      (gram (densityScoreOperator k hk (Φ.anchor x₁) (Φ.anchor_norm_le x₁))) ≤
      ((∫ x, ‖g x‖ ∂μ) + ∫ x, ‖k x‖ ∂μ) * (∫ x, ‖g x - k x‖ ∂μ) := by
  rw [densityScore_anchor_independent k hk hkzero Φ x₁ x₀]
  exact densityScoreOperator_gram_dist_le g k hg hk (Φ.anchor x₀) (Φ.anchor_norm_le x₀)

/-- Translating a statistic does not change its anchored version. -/
theorem UnitDiameterStatistic.anchor_translate (Φ : UnitDiameterStatistic X (E d)) (c : E d) (x₀ : X) :
    ((Φ.translate c).anchor x₀).toFun = (Φ.anchor x₀).toFun := by
  funext x
  change (Φ.toFun x + c) + -(Φ.toFun x₀ + c) = Φ.toFun x + -Φ.toFun x₀
  abel
end FormalDP
end

end

section

/-! Probability-to-density bridges for `ass:score-density-l1` and
`lem:score-density-stability`. The dominating measure need not be finite. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}

/-- Density times score, represented under the common dominating measure. -/
def densityWeightedScore (f : X → ℝ≥0) (s : Score (μ.withDensity fun x => f x) p) : X → E p :=
  fun x => (f x : ℝ) • s.toFun x

theorem densityWeightedScore_integrable (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    (s : Score (μ.withDensity fun x => f x) p) :
    Integrable (densityWeightedScore f s) μ :=
  (integrable_withDensity_iff_integrable_coe_smul₀ hf).mp
    (s.memLp.integrable (by norm_num))

/-- Centering under the probability law becomes zero integral under the dominating measure. -/
theorem densityWeightedScore_centered (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    (s : Score (μ.withDensity fun x => f x) p) :
    (∫ x, densityWeightedScore f s x ∂μ) = 0 := by
  rw [show (∫ x, densityWeightedScore f s x ∂μ) =
      ∫ x, s.toFun x ∂μ.withDensity (fun x => f x) from
    (integral_withDensity_eq_integral_smul₀ hf s.toFun).symm]
  exact s.centered

/-- The same score operator can be evaluated using a density-weighted integral. -/
theorem scoreOperator_eq_density_integral (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    (s : Score (μ.withDensity fun x => f x) p) (Φ : X → E d)
    (hΦ : MemLp Φ 2 (μ.withDensity fun x => f x)) (h : E p) :
    scoreOperator s Φ hΦ h = ∫ x, ⟪densityWeightedScore f s x, h⟫ • Φ x ∂μ := by
  rw [scoreOperator_apply, integral_withDensity_eq_integral_smul₀ hf]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [densityWeightedScore, real_inner_smul_left, NNReal.smul_def, mul_smul]

/-- Actual globally diameter-bounded statistics are identified with their normalized
L1 operators, without a positivity lower bound on the density. -/
theorem scoreOperator_eq_anchored_density (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    (s : Score (μ.withDensity fun x => f x) p) (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) :
    scoreOperator s Φ.toFun (Φ.memLp _ 2) =
      densityScoreOperator (densityWeightedScore f s) (densityWeightedScore_integrable f hf s)
        (Φ.anchor x₀) (Φ.anchor_norm_le x₀) := by
  apply ContinuousLinearMap.ext
  intro h
  rw [scoreOperator_eq_density_integral f hf,
    densityScore_anchor_integral _ _ (densityWeightedScore_centered f hf s)]

/-- A representative of the L1 derivative inherits integrability from density times score. -/
theorem densityDerivative_integrable_of_ae (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    (s : Score (μ.withDensity fun x => f x) p) (g : X → E p)
    (hg : g =ᵐ[μ] densityWeightedScore f s) : Integrable g μ :=
  (densityWeightedScore_integrable f hf s).congr hg.symm

/-- The zero-integral condition also holds for arbitrary L1 representatives. -/
theorem densityDerivative_centered_of_ae (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    (s : Score (μ.withDensity fun x => f x) p) (g : X → E p)
    (hg : g =ᵐ[μ] densityWeightedScore f s) : (∫ x, g x ∂μ) = 0 :=
  (integral_congr_ae hg).trans (densityWeightedScore_centered f hf s)

/-- The model interface needs only almost-everywhere identification of the density derivative. -/
theorem scoreOperator_eq_densityDerivative (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    (s : Score (μ.withDensity fun x => f x) p) (g : X → E p)
    (hg : g =ᵐ[μ] densityWeightedScore f s) (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) :
    scoreOperator s Φ.toFun (Φ.memLp _ 2) =
      densityScoreOperator g (densityDerivative_integrable_of_ae f hf s g hg)
        (Φ.anchor x₀) (Φ.anchor_norm_le x₀) := by
  rw [scoreOperator_eq_anchored_density f hf s Φ x₀]
  exact densityScoreOperator_congr_ae _ _ _ _ hg.symm _ _

/-- L1 density-score control now compares operators under different probability laws. -/
theorem scoreOperator_density_dist_le (f k : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => k x)]
    (s : Score (μ.withDensity fun x => f x) p)
    (t : Score (μ.withDensity fun x => k x) p) (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) :
    dist (scoreOperator s Φ.toFun (Φ.memLp _ 2))
      (scoreOperator t Φ.toFun (Φ.memLp _ 2)) ≤
      ∫ x, ‖densityWeightedScore f s x - densityWeightedScore k t x‖ ∂μ := by
  rw [scoreOperator_eq_anchored_density f hf s Φ x₀,
    scoreOperator_eq_anchored_density k hk t Φ x₀]
  exact densityScoreOperator_dist_le _ _ _ _ (Φ.anchor x₀) (Φ.anchor_norm_le x₀)

/-- Same-statistic information matching across probability laws, in operator norm. -/
theorem scoreOperator_density_gram_dist_le (f k : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => k x)]
    (s : Score (μ.withDensity fun x => f x) p)
    (t : Score (μ.withDensity fun x => k x) p) (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) :
    dist (gram (scoreOperator s Φ.toFun (Φ.memLp _ 2)))
      (gram (scoreOperator t Φ.toFun (Φ.memLp _ 2))) ≤
      ((∫ x, ‖densityWeightedScore f s x‖ ∂μ) +
        ∫ x, ‖densityWeightedScore k t x‖ ∂μ) *
        (∫ x, ‖densityWeightedScore f s x - densityWeightedScore k t x‖ ∂μ) := by
  rw [scoreOperator_eq_anchored_density f hf s Φ x₀,
    scoreOperator_eq_anchored_density k hk t Φ x₀]
  exact densityScoreOperator_gram_dist_le _ _ _ _ (Φ.anchor x₀) (Φ.anchor_norm_le x₀)
end FormalDP
end

end

section

/-! Hilbert--Schmidt bounds at the actual-statistic level of
`lem:score-density-stability`. Parameter continuity and region closure are separate steps. -/
noncomputable section
open MeasureTheory
open scoped NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}

theorem densityScoreOperator_hilbertSchmidtNorm_le (g : X → E p) (hg : Integrable g μ)
    (Φ : UnitDiameterStatistic X (E d)) (hΦ : ∀ x, ‖Φ.toFun x‖ ≤ 1) :
    hilbertSchmidtNorm (densityScoreOperator g hg Φ hΦ) ≤
      Real.sqrt p * (∫ x, ‖g x‖ ∂μ) :=
  (hilbertSchmidtNorm_le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (densityScoreOperator_norm_le g hg Φ hΦ) (Real.sqrt_nonneg _))

theorem densityScoreOperator_sub_hilbertSchmidtNorm_le (g k : X → E p)
    (hg : Integrable g μ) (hk : Integrable k μ)
    (Φ : UnitDiameterStatistic X (E d)) (hΦ : ∀ x, ‖Φ.toFun x‖ ≤ 1) :
    hilbertSchmidtNorm (densityScoreOperator g hg Φ hΦ - densityScoreOperator k hk Φ hΦ) ≤
      Real.sqrt p * (∫ x, ‖g x - k x‖ ∂μ) := by
  rw [← densityScoreOperator_sub]
  exact densityScoreOperator_hilbertSchmidtNorm_le (g - k) (hg.sub hk) Φ hΦ

/-- Actual probability score operators satisfy the same dimension-explicit estimate. -/
theorem scoreOperator_density_sub_hilbertSchmidtNorm_le (f k : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => k x)]
    (s : Score (μ.withDensity fun x => f x) p)
    (t : Score (μ.withDensity fun x => k x) p) (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) :
    hilbertSchmidtNorm (scoreOperator s Φ.toFun (Φ.memLp _ 2) -
      scoreOperator t Φ.toFun (Φ.memLp _ 2)) ≤
      Real.sqrt p * (∫ x, ‖densityWeightedScore f s x - densityWeightedScore k t x‖ ∂μ) := by
  apply (hilbertSchmidtNorm_le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  simpa only [dist_eq_norm] using scoreOperator_density_dist_le f k hf hk s t Φ x₀

/-- The information error is now measured in the manuscript's Hilbert--Schmidt norm. -/
theorem scoreOperator_density_gram_hilbertSchmidtNorm_le (f k : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => k x)]
    (s : Score (μ.withDensity fun x => f x) p)
    (t : Score (μ.withDensity fun x => k x) p) (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) :
    hilbertSchmidtNorm (gram (scoreOperator s Φ.toFun (Φ.memLp _ 2)) -
      gram (scoreOperator t Φ.toFun (Φ.memLp _ 2))) ≤
      Real.sqrt p * (((∫ x, ‖densityWeightedScore f s x‖ ∂μ) +
        ∫ x, ‖densityWeightedScore k t x‖ ∂μ) *
        (∫ x, ‖densityWeightedScore f s x - densityWeightedScore k t x‖ ∂μ)) := by
  apply (hilbertSchmidtNorm_le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  simpa only [dist_eq_norm] using scoreOperator_density_gram_dist_le f k hf hk s t Φ x₀
end FormalDP
end

end

section

/-! L1 parameter continuity supplies the scalar bounds in `lem:score-density-stability`.
The family is represented in L1, rather than assumed pointwise continuous. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X T : Type*} [MeasurableSpace X] [TopologicalSpace T]
  {μ : Measure X} {p : ℕ}

theorem integral_norm_eq_toL1_norm {H : Type*} [NormedAddCommGroup H] (g : X → H) (hg : Integrable g μ) :
    (∫ x, ‖g x‖ ∂μ) = ‖hg.toL1 g‖ := by
  rw [Integrable.norm_toL1_eq_lintegral_norm]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    hg.norm.aestronglyMeasurable

theorem integral_norm_sub_eq_toL1_dist {H : Type*} [NormedAddCommGroup H] (g k : X → H)
    (hg : Integrable g μ) (hk : Integrable k μ) :
    (∫ x, ‖g x - k x‖ ∂μ) = dist (hg.toL1 g) (hk.toL1 k) := by
  rw [dist_eq_norm, ← Integrable.toL1_sub]
  exact integral_norm_eq_toL1_norm (g - k) (hg.sub hk)

variable (g : T → X → E p) (hg : ∀ θ, Integrable (g θ) μ) {θ₀ : T}

theorem densityL1_mass_continuousAt
    (hc : ContinuousAt (fun θ => (hg θ).toL1 (g θ)) θ₀) :
    ContinuousAt (fun θ => ∫ x, ‖g θ x‖ ∂μ) θ₀ := by
  simp_rw [integral_norm_eq_toL1_norm _ (hg _)]
  exact hc.norm

/-- The manuscript's epsilon is exactly the L1 distance, so it tends to zero. -/
theorem densityL1_error_tendsto_zero
    (hc : ContinuousAt (fun θ => (hg θ).toL1 (g θ)) θ₀) :
    Tendsto (fun θ => ∫ x, ‖g θ x - g θ₀ x‖ ∂μ) (𝓝 θ₀) (𝓝 0) := by
  simp_rw [integral_norm_sub_eq_toL1_dist _ _ (hg _) (hg θ₀)]
  simpa using hc.dist (continuousAt_const (y := (hg θ₀).toL1 (g θ₀)))

/-- L1 continuity gives a concrete local bound for the density-score mass. -/
theorem densityL1_eventually_mass_le
    (hc : ContinuousAt (fun θ => (hg θ).toL1 (g θ)) θ₀) :
    ∀ᶠ θ in 𝓝 θ₀, (∫ x, ‖g θ x‖ ∂μ) ≤ (∫ x, ‖g θ₀ x‖ ∂μ) + 1 := by
  have he := (densityL1_mass_continuousAt g hg hc).eventually
    (eventually_lt_nhds (lt_add_one (∫ x, ‖g θ₀ x‖ ∂μ)))
  exact he.mono fun _ h => h.le

/-- One parameter neighborhood controls every output dimension and every anchored statistic. -/
theorem densityL1_eventually_uniform_hilbertSchmidt_bound
    (hc : ContinuousAt (fun θ => (hg θ).toL1 (g θ)) θ₀) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)) (x₀ : X),
      hilbertSchmidtNorm (densityScoreOperator (g θ) (hg θ)
        (Φ.anchor x₀) (Φ.anchor_norm_le x₀)) ≤
        Real.sqrt p * ((∫ x, ‖g θ₀ x‖ ∂μ) + 1) := by
  filter_upwards [densityL1_eventually_mass_le g hg hc] with θ hθ
  intro d Φ x₀
  exact (densityScoreOperator_hilbertSchmidtNorm_le _ _ _ _).trans
    (mul_le_mul_of_nonneg_left hθ (Real.sqrt_nonneg _))

/-- The common majorant for information errors vanishes at the reference parameter. -/
theorem densityL1_gram_error_tendsto_zero
    (hc : ContinuousAt (fun θ => (hg θ).toL1 (g θ)) θ₀) :
    Tendsto (fun θ => Real.sqrt p *
      (((∫ x, ‖g θ x‖ ∂μ) + ∫ x, ‖g θ₀ x‖ ∂μ) *
        (∫ x, ‖g θ x - g θ₀ x‖ ∂μ))) (𝓝 θ₀) (𝓝 0) := by
  have hm := (densityL1_mass_continuousAt g hg hc).add
    (continuousAt_const (y := ∫ x, ‖g θ₀ x‖ ∂μ))
  simpa using (tendsto_const_nhds.mul (hm.tendsto.mul
    (densityL1_error_tendsto_zero g hg hc)))

omit [TopologicalSpace T] in
/-- The scalar error majorant is uniform in output dimension and statistic. -/
theorem densityL1_uniform_gram_bound (θ θ₀ : T) (d : ℕ) (Φ : UnitDiameterStatistic X (E d)) (x₀ : X) :
    hilbertSchmidtNorm
      (gram (densityScoreOperator (g θ) (hg θ) (Φ.anchor x₀) (Φ.anchor_norm_le x₀)) -
        gram (densityScoreOperator (g θ₀) (hg θ₀) (Φ.anchor x₀) (Φ.anchor_norm_le x₀))) ≤
      Real.sqrt p * (((∫ x, ‖g θ x‖ ∂μ) + ∫ x, ‖g θ₀ x‖ ∂μ) *
        (∫ x, ‖g θ x - g θ₀ x‖ ∂μ)) := by
  apply (hilbertSchmidtNorm_le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  simpa only [dist_eq_norm] using
    densityScoreOperator_gram_dist_le (g θ) (g θ₀) (hg θ) (hg θ₀)
      (Φ.anchor x₀) (Φ.anchor_norm_le x₀)

/-- The neighborhood is chosen before all statistics, preserving the uniform quantifier. -/
theorem densityL1_eventually_uniform_gram_lt
    (hc : ContinuousAt (fun θ => (hg θ).toL1 (g θ)) θ₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)) (x₀ : X),
      hilbertSchmidtNorm
        (gram (densityScoreOperator (g θ) (hg θ) (Φ.anchor x₀) (Φ.anchor_norm_le x₀)) -
          gram (densityScoreOperator (g θ₀) (hg θ₀) (Φ.anchor x₀) (Φ.anchor_norm_le x₀))) < ε := by
  filter_upwards [(densityL1_gram_error_tendsto_zero g hg hc).eventually
    (eventually_lt_nhds hε)] with θ hθ
  intro d Φ x₀
  exact (densityL1_uniform_gram_bound g hg θ θ₀ d Φ x₀).trans_lt hθ
end FormalDP
end

end
