import FormalDP.Statistics.Models.BinomialThree
import FormalDP.Papers.PreciseEfficiency.Setup.DPCountStateLimit
import FormalDP.PrivateStatistics.Risk.ScalarProfileEquality

/-!
# The full Binomial DP count geometry

Source: `subsec:binomial-transition-proof`, `eq:binomial-conditional-profile`,
and `eq:binomial-strict-bounds`. These coordinates retain the two ancillary
count directions. The efficient readout has unit sensitivity on a replacement
line even though the model score direction has sensitivity 3/2.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

/-- The efficient coordinate and both ancillary coordinates, in source order. -/
def binomialDPCountCoordinates : CountChannelCentered (Option (Fin 3)) →L[ℝ] E 3 :=
  CountChannelCentered.readout
    ![fun a => a.elim (-1/2) (fun i => ![-1/6, 1/6, 1/2] i),
      fun a => a.elim 1 (fun i => ![-1, -1, 1] i),
      fun a => a.elim (-1) (fun i => ![1, -1, 1] i)]

theorem binomialDPCountCoordinates_apply (x : CountChannelCentered (Option (Fin 3))) :
    binomialDPCountCoordinates x = WithLp.toLp 2
      ![-x.val none/2 - x.val (some 0)/6 + x.val (some 1)/6 + x.val (some 2)/2,
        x.val none - x.val (some 0) - x.val (some 1) + x.val (some 2),
        -x.val none + x.val (some 0) - x.val (some 1) + x.val (some 2)] := by
  unfold binomialDPCountCoordinates
  erw [CountChannelCentered.readout_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [Matrix.mulVec,
      dotProduct, Fintype.sum_option, Fin.sum_univ_succ] <;> ring

/-- Inverse coordinates `x = B u + D r`; the baseline is restored by the
zero-sum constraint instead of deleting either ancillary direction. -/
def binomialDPCountFromCoordinates (v : E 3) : CountChannelCentered (Option (Fin 3)) :=
  countStateCenteredEmbedding (WithLp.toLp 2
    ![-3/4*v 0 - 1/4*v 1 + 3/8*v 2,
       3/4*v 0 - 1/4*v 1 - 3/8*v 2,
       3/4*v 0 + 1/4*v 1 + 1/8*v 2])

theorem binomialDPCountCoordinates_from (v : E 3) :
    binomialDPCountCoordinates (binomialDPCountFromCoordinates v) = v := by
  rw [binomialDPCountCoordinates_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [binomialDPCountFromCoordinates, countStateCenteredEmbedding, Fin.sum_univ_succ] <;> ring

theorem binomialDPCountFrom_coordinates (x : CountChannelCentered (Option (Fin 3))) :
    binomialDPCountFromCoordinates (binomialDPCountCoordinates x) = x := by
  have hx := (Fintype.sum_option x.val).symm.trans x.property
  simp [Fin.sum_univ_succ] at hx
  rw [binomialDPCountCoordinates_apply]
  apply Subtype.ext
  funext a
  cases a with
  | none =>
      simp [binomialDPCountFromCoordinates, countStateCenteredEmbedding, Fin.sum_univ_succ]
      linarith
  | some i =>
      fin_cases i <;> simp [binomialDPCountFromCoordinates, countStateCenteredEmbedding] <;> linarith

/-- A linear homeomorphism with the full original half-L¹ count space. -/
def binomialDPCountCoordinateEquiv : CountChannelCentered (Option (Fin 3)) ≃L[ℝ] E 3 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := binomialDPCountCoordinates
    invFun := binomialDPCountFromCoordinates
    left_inv := binomialDPCountFrom_coordinates
    right_inv := binomialDPCountCoordinates_from
    map_add' := binomialDPCountCoordinates.map_add
    map_smul' := binomialDPCountCoordinates.map_smul }

/-- The one-dimensional efficient readout `ell^T x`, with coefficients s₀/12. -/
def binomialDPCountReadout (x : CountChannelCentered (Option (Fin 3))) : ℝ :=
  binomialDPCountCoordinates x 0

/-- The genuine replacement direction h(e₃-e₀), not a model-score direction. -/
def binomialDPCountReplacementLine (h : ℝ) : CountChannelCentered (Option (Fin 3)) :=
  countStateCenteredEmbedding (WithLp.toLp 2 ![0, 0, h])

theorem binomialDPCountReplacementLine_isometry : Isometry binomialDPCountReplacementLine := by
  apply isometry_iff_dist_eq.mpr
  intro s t
  rw [binomialDPCountReplacementLine, binomialDPCountReplacementLine,
    countStateCenteredEmbedding_dist]
  simp [Fin.sum_univ_succ, Real.dist_eq]
  ring

theorem binomialDPCountReadout_replacement (h : ℝ) :
    binomialDPCountReadout (binomialDPCountReplacementLine h) = h := by
  rw [binomialDPCountReadout, binomialDPCountCoordinates_apply]
  simp [binomialDPCountReplacementLine, countStateCenteredEmbedding, Fin.sum_univ_succ]

/-- The putative equality-case kernel violates the full count-space profile,
for every privacy share including uniform and Laplace endpoints. -/
theorem binomialDPCount_optimalScaledNoise_not_feasible
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ¬ ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ,
      ∀ x, K.kernel x = ((scalarProfileOptimalLaw κ).map (fun z : ℝ => (2/3)*z)).map
        (fun z : ℝ => binomialDPCountReadout x+z) := by
  exact not_profile_linearReadout_of_scaled_optimalLaw hκ hκ1 (by norm_num : (2/3 : ℝ)^2 < 1)
    binomialDPCountReadout binomialDPCountReplacementLine
    binomialDPCountReplacementLine_isometry.continuous.measurable
    (fun s t => (binomialDPCountReplacementLine_isometry.dist_eq s t).le)
    binomialDPCountReadout_replacement

/-- The actual model derivative becomes the first coordinate, leaving both
ancillary coordinates zero. -/
theorem binomialDPCountCoordinates_score (h : E 1) :
    binomialDPCountCoordinates (countStateCenteredEmbedding (binomialThreeCountDerivative h)) =
      WithLp.toLp 2 ![h 0, 0, 0] := by
  rw [binomialDPCountCoordinates_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [countStateCenteredEmbedding, binomialThreeCountDerivative_apply,
    Fin.sum_univ_succ] <;> ring

/-- The original scalar model direction in the full count space. -/
def binomialDPCountModelLine : ℝ →L[ℝ] CountChannelCentered (Option (Fin 3)) :=
  ContinuousLinearMap.toSpanSingleton ℝ
    (countStateCenteredEmbedding (binomialThreeCountDerivative (scalarE1 1)))

@[simp] theorem binomialDPCountModelLine_apply (t : ℝ) :
    binomialDPCountModelLine t =
      countStateCenteredEmbedding (binomialThreeCountDerivative (scalarE1 t)) := by
  simp only [binomialDPCountModelLine, ContinuousLinearMap.toSpanSingleton_apply]
  rw [← countStateCenteredEmbedding_smul, ← map_smul]
  congr 2
  simp [scalarE1]

/-- Adding the model direction changes only the efficient coordinate. -/
theorem binomialDPCountFromCoordinates_add_modelLine (r : E 2) (u : ℝ) :
    binomialDPCountFromCoordinates (WithLp.toLp 2 ![0, r 0, r 1]) +
      binomialDPCountModelLine u =
        binomialDPCountFromCoordinates (WithLp.toLp 2 ![u, r 0, r 1]) := by
  apply binomialDPCountCoordinateEquiv.injective
  change binomialDPCountCoordinates _ = binomialDPCountCoordinates _
  rw [map_add, binomialDPCountCoordinates_from, binomialDPCountCoordinates_from,
    binomialDPCountModelLine_apply, binomialDPCountCoordinates_score]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [scalarE1, EuclideanSpace.basisFun_apply]

/-- Two points with the same ancillary coordinates are separated by the
original score norm, 3|u-v|/2. -/
theorem binomialDPCountFromCoordinates_fiber_dist (r : E 2) (u v : ℝ) :
    dist (binomialDPCountFromCoordinates (WithLp.toLp 2 ![u, r 0, r 1]))
      (binomialDPCountFromCoordinates (WithLp.toLp 2 ![v, r 0, r 1])) =
      (3/2) * dist u v := by
  rw [binomialDPCountFromCoordinates, binomialDPCountFromCoordinates,
    countStateCenteredEmbedding_dist]
  simp [Fin.sum_univ_succ]
  have ha : -3/4*u - -3/4*v = -(3/4)*(u-v) := by ring
  have hb : 3/4*u - 3/4*v = (3/4)*(u-v) := by ring
  have hs : (-3/4*u - 1/4*r 0 + 3/8*r 1 +
      (3/4*u - 1/4*r 0 - 3/8*r 1 + (3/4*u + 1/4*r 0 + 1/8*r 1))) -
      (-3/4*v - 1/4*r 0 + 3/8*r 1 +
      (3/4*v - 1/4*r 0 - 3/8*r 1 + (3/4*v + 1/4*r 0 + 1/8*r 1))) = (3/4)*(u-v) := by ring
  simp only [one_div] at hs
  rw [ha, hb, hs]
  simp [abs_mul, Real.dist_eq]
  ring

/-- Unit-distance parametrization of a fixed ancillary fibre. -/
def binomialDPCountFiberLine (r : E 2) (t : ℝ) : CountChannelCentered (Option (Fin 3)) :=
  binomialDPCountFromCoordinates (WithLp.toLp 2 ![(2/3)*t, r 0, r 1])

theorem binomialDPCountFiberLine_isometry (r : E 2) : Isometry (binomialDPCountFiberLine r) := by
  apply isometry_iff_dist_eq.mpr
  intro s t
  rw [binomialDPCountFiberLine, binomialDPCountFiberLine, binomialDPCountFromCoordinates_fiber_dist]
  rw [Real.dist_eq, show (2/3)*s - (2/3)*t = (2/3)*(s-t) by ring, abs_mul]
  simp [Real.dist_eq]
  ring

/-- The conditional noise on every equivariant fibre has moment at least
4vκ/9, in the original output units and without a centering assumption. -/
theorem binomialDPCount_conditionalNoise_lower
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (r : E 2) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ u : ℝ, K.kernel (binomialDPCountFromCoordinates (WithLp.toLp 2 ![u, r 0, r 1])) =
      μ.map (fun z : ℝ => u+z)) :
    ENNReal.ofReal (4*scalarProfileMoment κ/9) ≤ ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ := by
  let line := binomialDPCountFiberLine r
  have hi : Isometry line := binomialDPCountFiberLine_isometry r
  let L := K.pullback line hi.continuous.measurable hκ hκ1 (fun s t => (hi.dist_eq s t).le)
  have ha : ∀ t : ℝ, L.kernel t = μ.map (fun z : ℝ => (2/3)*t+z) := by
    intro t
    exact hμ ((2/3)*t)
  have hh := scaledAdditiveProfile_secondMoment_lower_bound μ L ha hκ hκ1 (by norm_num : (2/3 : ℝ) ≠ 0)
  convert hh using 1
  congr 1
  ring

/-- Equality on an equivariant fibre forces exactly (2/3) times the canonical
scalar law, uniformly including the two endpoint profiles. -/
theorem binomialDPCount_conditionalNoise_eq_iff
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (r : E 2) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ u : ℝ, K.kernel (binomialDPCountFromCoordinates (WithLp.toLp 2 ![u, r 0, r 1])) =
      μ.map (fun z : ℝ => u+z)) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) = ENNReal.ofReal (4*scalarProfileMoment κ/9) ↔
      μ = (scalarProfileOptimalLaw κ).map (fun z : ℝ => (2/3)*z) := by
  let line := binomialDPCountFiberLine r
  have hi : Isometry line := binomialDPCountFiberLine_isometry r
  let L := K.pullback line hi.continuous.measurable hκ hκ1 (fun s t => (hi.dist_eq s t).le)
  have ha : ∀ t : ℝ, L.kernel t = μ.map (fun z : ℝ => (2/3)*t+z) := by
    intro t
    exact hμ ((2/3)*t)
  have hh := scaledAdditiveProfile_secondMoment_eq_iff_optimalLaw μ L ha hκ hκ1
    (by norm_num : (2/3 : ℝ) ≠ 0)
  convert hh using 2
  congr 1
  ring

private theorem binomialDPCount_zeroFiber_continuous :
    Continuous (fun r : E 2 => binomialDPCountFromCoordinates (WithLp.toLp 2 ![0, r 0, r 1])) := by
  have hc : Continuous binomialDPCountFromCoordinates := binomialDPCountCoordinateEquiv.symm.continuous
  exact hc.comp (by fun_prop)

/-- The residual law is the actual kernel on the zero-location fibre. -/
def binomialDPCountResidualLaw {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ) (r : E 2) : Measure ℝ :=
  K.kernel (binomialDPCountFromCoordinates (WithLp.toLp 2 ![0, r 0, r 1]))

instance {κ : ℝ} (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ) (r : E 2) :
    IsProbabilityMeasure (binomialDPCountResidualLaw K r) := by
  unfold binomialDPCountResidualLaw
  infer_instance

/-- Exact equivariance along the model direction, expressed using the
kernel's own residual laws; it is not assumed for arbitrary profile kernels. -/
def BinomialDPCountEquivariant {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ) : Prop :=
  ∀ (r : E 2) (u : ℝ),
    K.kernel (binomialDPCountFromCoordinates (WithLp.toLp 2 ![u, r 0, r 1])) =
      (binomialDPCountResidualLaw K r).map (fun z : ℝ => u+z)

/-- Rescaling an action equivariant for the normalized model direction gives
exact equivariance in the manuscript's unscaled effective coordinate. -/
theorem binomialDPCountEquivariant_of_scaled_slice {κ : ℝ}
    (A : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    {L : ℝ} (hL : L ≠ 0)
    (hA : ∀ (x : CountChannelCentered (Option (Fin 3))) (a : ℝ),
      A.kernel (x+(L • binomialDPCountModelLine) a) =
        (A.kernel x).map (fun z : ℝ => a+z)) :
    BinomialDPCountEquivariant (A.postprocess (fun z : ℝ => L*z) (by fun_prop)) := by
  intro r u
  have hs : (L • binomialDPCountModelLine) (u/L) = binomialDPCountModelLine u := by
    rw [smul_apply, ← map_smul, smul_eq_mul, mul_div_cancel₀ u hL]
  rw [ProfileKernel.postprocess_kernel, ← binomialDPCountFromCoordinates_add_modelLine,
    ← hs, hA, Measure.map_map (by fun_prop) (by fun_prop)]
  unfold binomialDPCountResidualLaw
  rw [ProfileKernel.postprocess_kernel, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  dsimp only [Function.comp_def]
  field_simp

/-- Every residual event probability is continuous in both ancillary coordinates. -/
theorem binomialDPCountResidualLaw_continuous_event
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) :
    Continuous (fun r : E 2 => binomialDPCountResidualLaw K r A) :=
  (K.continuous_event hκ hκ1 A hA).comp binomialDPCount_zeroFiber_continuous

/-- An equivariant profile cannot have the canonical minimal law on every
ancillary fibre: that would violate the genuine replacement direction. -/
theorem binomialDPCountResidualLaw_not_all_optimal
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (hK : BinomialDPCountEquivariant K) :
    ¬ ∀ r : E 2, binomialDPCountResidualLaw K r =
      (scalarProfileOptimalLaw κ).map (fun z : ℝ => (2/3)*z) := by
  intro he
  apply binomialDPCount_optimalScaledNoise_not_feasible hκ hκ1
  refine ⟨K, ?_⟩
  intro x
  let c := binomialDPCountCoordinates x
  have hc : WithLp.toLp 2 ![c 0, c 1, c 2] = c := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have hh := hK (WithLp.toLp 2 ![c 1, c 2]) (c 0)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hh
  rw [hc, binomialDPCountFrom_coordinates, he] at hh
  exact hh

/-- Every equivariant full-count profile has strictly larger integrated
residual noise risk than the scalar endpoint bound under any full-support
ancillary probability law. Attainment of the unrestricted minimax value is
not assumed or asserted here. -/
theorem binomialDPCount_equivariantResidualRisk_strict
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (hK : BinomialDPCountEquivariant K)
    (Q : Measure (E 2)) [IsProbabilityMeasure Q] [Q.IsOpenPosMeasure] :
    ENNReal.ofReal (4*scalarProfileMoment κ/9) <
      ∫⁻ r : E 2, ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂binomialDPCountResidualLaw K r ∂Q := by
  by_contra hn
  have hle := le_of_not_gt hn
  let f : E 2 → ℝ≥0∞ := fun r => ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂binomialDPCountResidualLaw K r
  have hf : Measurable f :=
    (Measurable.lintegral_kernel (κ := K.kernel) (by fun_prop : Measurable (fun z : ℝ =>
      ENNReal.ofReal (z^2)))).comp binomialDPCount_zeroFiber_continuous.measurable
  have hlow (r : E 2) : ENNReal.ofReal (4*scalarProfileMoment κ/9) ≤ f r :=
    binomialDPCount_conditionalNoise_lower hκ hκ1 K r _ (hK r)
  have hae : (fun _ : E 2 => ENNReal.ofReal (4*scalarProfileMoment κ/9)) =ᵐ[Q] f := by
    apply ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hlow)
      (by simp) hf.aemeasurable
    simpa using hle
  have hnoise : ∀ᵐ r ∂Q, binomialDPCountResidualLaw K r =
      (scalarProfileOptimalLaw κ).map (fun z : ℝ => (2/3)*z) := by
    filter_upwards [hae] with r hr
    exact (binomialDPCount_conditionalNoise_eq_iff hκ hκ1 K r _ (hK r)).mp hr.symm
  apply binomialDPCountResidualLaw_not_all_optimal hκ hκ1 K hK
  intro r
  apply Measure.ext
  intro A hA
  have he : (fun r : E 2 => binomialDPCountResidualLaw K r A) =ᵐ[Q]
      (fun _ : E 2 => ((scalarProfileOptimalLaw κ).map (fun z : ℝ => (2/3)*z)) A) := by
    filter_upwards [hnoise] with r hr
    rw [hr]
  exact congrFun (Measure.eq_of_ae_eq he
    (binomialDPCountResidualLaw_continuous_event hκ hκ1 K A hA) continuous_const) r

end FormalDP
