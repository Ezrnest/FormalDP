import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetNoise
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.UniformEndpointNoise

/-!
# Actual finite-budget scalar releases

Privacy and output rescaling for scalar queries, independently of a particular
count or mean application. The raw noise and normalized law remain identical.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP

/-- Explicit sensitivity allowed by the proved finite-budget release certificates.
The positive branch retains the sufficient `min(radius, 1)` calibration. -/
def dpFiniteBudgetSensitivity (ε δ : ℝ) : ℝ :=
  if ε = 0 then δ else if δ = 0 then dpGamma ε 0
  else dpGamma ε δ * min (dpTruncatedLaplaceRadius ε δ) 1

/-- The same actual normalized noise has a finite-budget privacy certificate.
The total scale must be positive; the zero-total-budget mechanism is constant. -/
theorem dpFiniteBudgetNormalizedNoise_isApproxDP_of_sensitivity
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0)
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (hsens : ∀ S T, Adjacent S T → |q S - q T| ≤ dpFiniteBudgetSensitivity ε δ) :
    IsApproxDP ((dpFiniteBudgetNormalizedNoise ε δ hε hδ).mechanism
      (fun S => scalarE1 (q S)) (scalarE1_measurable.comp hq)) ε δ := by
  by_cases he : ε = 0
  · subst ε
    have hd : 0 < δ := by
      have hh := dpGamma_pos_of_ne_zero hε hδ hγ
      simpa [dpGamma] using hh
    simpa [dpFiniteBudgetNormalizedNoise, uniformEndpointNormalizedNoiseMechanism] using
      uniformEndpointNormalizedNoiseMechanism_isApproxDP_of_sensitivity q hq hd
        (by simpa [dpFiniteBudgetSensitivity] using hsens)
  have hep : 0 < ε := lt_of_le_of_ne hε (Ne.symm he)
  by_cases hd : δ = 0
  · subst δ
    simpa [dpFiniteBudgetNormalizedNoise, he, dpPureLaplaceNormalizedNoise] using
      dpPureLaplaceNormalizedNoise_isApproxDP_of_sensitivity hep q hq
        (by simpa [dpFiniteBudgetSensitivity, he] using hsens)
  have hdp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hd)
  simpa [dpFiniteBudgetNormalizedNoise, he, hd] using
    dpTruncatedLaplaceNormalizedNoise_isApproxDP_of_sensitivity hep hdp q hq
      (by simpa [dpFiniteBudgetSensitivity, he, hd] using hsens)


/-- The original finite-budget scalar noise protects gamma-sensitive queries.
The truncated branch uses its full boundary-strip certificate, including strips
crossing zero; no radius-at-least-one condition is imposed. -/
theorem dpFiniteBudgetNormalizedNoise_isApproxDP_of_gamma_sensitivity
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0)
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (hsens : ∀ S T, Adjacent S T → |q S - q T| ≤ dpGamma ε δ) :
    IsApproxDP ((dpFiniteBudgetNormalizedNoise ε δ hε hδ).mechanism
      (fun S => scalarE1 (q S)) (scalarE1_measurable.comp hq)) ε δ := by
  by_cases hd1 : 1 ≤ δ
  · exact isApproxDP_of_one_le_delta _ ε hd1
  have hdlt : δ < 1 := lt_of_not_ge hd1
  by_cases he : ε = 0
  · subst ε
    have hd : 0 < δ := by simpa [dpGamma] using dpGamma_pos_of_ne_zero hε hδ hγ
    simpa [dpFiniteBudgetNormalizedNoise, uniformEndpointNormalizedNoiseMechanism] using
      uniformEndpointNormalizedNoiseMechanism_isApproxDP_of_sensitivity q hq hd
        (by simpa [dpGamma] using hsens)
  have hep : 0 < ε := lt_of_le_of_ne hε (Ne.symm he)
  by_cases hd : δ = 0
  · subst δ
    simpa [dpFiniteBudgetNormalizedNoise, he, dpPureLaplaceNormalizedNoise] using
      dpPureLaplaceNormalizedNoise_isApproxDP_of_sensitivity hep q hq hsens
  have hdp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hd)
  simp only [dpFiniteBudgetNormalizedNoise, dite_eq_right he, dite_eq_right hd]
  rw [dpTruncatedLaplaceNormalizedNoise_mechanism_eq_postprocess hep hdp q hq]
  apply IsApproxDP.postprocess
  apply isApproxDP_truncatedLaplaceRelease_of_dpRadius_unit _ _ hep hdp hdlt
  intro S T hST
  have hg := dpGamma_pos_of_ne_zero hε hδ hγ
  rw [← sub_div, abs_div, abs_of_pos hg]
  exact (div_le_one hg).mpr (hsens S T hST)

/-! ## Original sensitivity-one queries and the raw noise moment

Manuscript `lem:truncated-laplace-query`: the same real-valued mechanism
retains every budget branch and the fixed zero-output convention. The raw
noise identities below identify the original laws, not merely their limits.
-/

/-- Raw real-valued finite-budget noise, before multiplying by gamma. -/
def dpFiniteBudgetRawNoiseLaw (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Measure ℝ :=
  (dpFiniteBudgetNormalizedNoise ε δ hε hδ).law.map (fun z : E 1 => z 0 / dpGamma ε δ)

/-- Release any real query with the original raw noise, using fixed zero output
at a doubly zero budget. -/
def dpFiniteBudgetQueryMechanism {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Mechanism X ℝ n :=
  if dpGamma ε δ = 0 then Mechanism.deterministic (fun _ => 0) measurable_const else
    ((dpFiniteBudgetNormalizedNoise ε δ hε hδ).mechanism
      (fun S => scalarE1 (dpGamma ε δ * q S))
      (scalarE1_measurable.comp (hq.const_mul (dpGamma ε δ)))).postprocess
        (fun z : E 1 => z 0 / dpGamma ε δ) (by fun_prop)

theorem dpFiniteBudgetQueryMechanism_isApproxDP
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hsens : ∀ S T, Adjacent S T → |q S - q T| ≤ 1) :
    IsApproxDP (dpFiniteBudgetQueryMechanism q hq ε δ hε hδ) ε δ := by
  by_cases hg : dpGamma ε δ = 0
  · simpa [dpFiniteBudgetQueryMechanism, hg] using isApproxDP_constant (X := X) (n := n) (0 : ℝ) ε δ hε hδ
  simp only [dpFiniteBudgetQueryMechanism, ite_eq_right hg]
  apply IsApproxDP.postprocess
  apply dpFiniteBudgetNormalizedNoise_isApproxDP_of_gamma_sensitivity hε hδ hg
    (fun S => dpGamma ε δ * q S) (hq.const_mul (dpGamma ε δ))
  intro S T hST
  rw [← mul_sub, abs_mul, abs_of_nonneg (dpGamma_nonneg hε hδ)]
  exact (mul_le_mul_of_nonneg_left (hsens S T hST) (dpGamma_nonneg hε hδ)).trans_eq (mul_one _)

theorem dpFiniteBudgetQueryMechanism_apply
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hg : dpGamma ε δ ≠ 0)
    (S : Dataset X n) :
    (dpFiniteBudgetQueryMechanism q hq ε δ hε hδ).kernel S =
      (dpFiniteBudgetRawNoiseLaw ε δ hε hδ).map (fun z => q S + z) := by
  simp only [dpFiniteBudgetQueryMechanism, ite_eq_right hg]
  rw [Mechanism.postprocess_apply, FiniteDimensionalCenteredNoise.mechanism_apply,
    FiniteDimensionalCenteredNoise.noiseKernel_apply, FiniteDimensionalCenteredNoise.translatedLaw,
    dpFiniteBudgetRawNoiseLaw, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [scalarE1, EuclideanSpace.basisFun_apply, add_div, hg]

theorem dpFiniteBudgetRawNoiseLaw_scaled_secondMoment
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hg : dpGamma ε δ ≠ 0) :
    dpGamma ε δ ^ 2 * (∫ z, z^2 ∂dpFiniteBudgetRawNoiseLaw ε δ hε hδ) =
      (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment := by
  rw [dpFiniteBudgetRawNoiseLaw, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [div_pow]
  rw [integral_div]
  have heq : (∫ z : E 1, (z 0)^2 ∂(dpFiniteBudgetNormalizedNoise ε δ hε hδ).law) =
      (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment := by
    unfold FiniteDimensionalCenteredNoise.secondMoment
    congr 1
    funext z
    simp [EuclideanSpace.norm_sq_eq]
  rw [heq]
  field_simp

theorem dpFiniteBudgetRawNoiseLaw_scaled_secondMoment_tendsto
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun n => dpGamma (ε n) (δ n)^2 *
      (∫ z, z^2 ∂dpFiniteBudgetRawNoiseLaw (ε n) (δ n) (hε n) (hδ n)))
      atTop (𝓝 (scalarProfileMoment κ)) := by
  have he := ((dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ0).1
  have hh := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto ε δ hε hδ hγ he hκ hκ0 hκ1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hh
  apply hh.congr'
  filter_upwards [hγ] with n hn
  exact (dpFiniteBudgetRawNoiseLaw_scaled_secondMoment (ε n) (δ n) (hε n) (hδ n) hn).symm


theorem dpFiniteBudgetRawNoiseLaw_positive {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    dpFiniteBudgetRawNoiseLaw ε δ hε.le hδ.le =
      truncatedLaplaceLaw ε (dpTruncatedLaplaceRadius ε δ) := by
  have hg : dpGamma ε δ ≠ 0 := (dpGamma_pos_of_epsilon_pos hε hδ.le).ne'
  rw [dpFiniteBudgetRawNoiseLaw, dpFiniteBudgetNormalizedNoise_positive hε hδ,
    dpTruncatedLaplaceNormalizedNoise_law_eq]
  change Measure.map (fun z : E 1 => z 0 / dpGamma ε δ)
    (Measure.map scalarE1 (Measure.map (fun x : ℝ => dpGamma ε δ * x)
      (truncatedLaplaceLaw ε (dpTruncatedLaplaceRadius ε δ)))) = _
  have ha : Measurable (fun z : E 1 => z 0 / dpGamma ε δ) := by fun_prop
  rw [Measure.map_map ha scalarE1_measurable,
    Measure.map_map (ha.comp scalarE1_measurable) (by fun_prop)]
  have heq : (fun z : E 1 => z 0 / dpGamma ε δ) ∘ scalarE1 ∘
      (fun x : ℝ => dpGamma ε δ * x) = id := by
    funext x
    simp [Function.comp_def, scalarE1, EuclideanSpace.basisFun_apply, hg]
  rw [Function.comp_assoc, heq, Measure.map_id]

theorem dpFiniteBudgetRawNoiseLaw_zero_epsilon {δ : ℝ} (hδ : 0 < δ) :
    dpFiniteBudgetRawNoiseLaw 0 δ le_rfl hδ.le = uniformLocationLaw 0 δ⁻¹ := by
  rw [dpFiniteBudgetRawNoiseLaw, dpFiniteBudgetNormalizedNoise_zero_epsilon]
  change Measure.map (fun z : E 1 => z 0 / dpGamma 0 δ)
    (Measure.map (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x)) uniformHalfLaw) = _
  rw [Measure.map_map (by fun_prop) (by fun_prop), uniformLocationLaw]
  congr 1
  funext x
  simp [dpGamma, euclideanCoordinateEquiv, div_eq_mul_inv, mul_comm]

theorem dpFiniteBudgetRawNoiseLaw_zero_delta {ε : ℝ} (hε : 0 < ε) :
    dpFiniteBudgetRawNoiseLaw ε 0 hε.le le_rfl = laplaceLocationLaw 0 ε⁻¹ := by
  have hg : dpGamma ε 0 ≠ 0 := (dpGamma_pos_of_epsilon_pos hε le_rfl).ne'
  rw [dpFiniteBudgetRawNoiseLaw, dpFiniteBudgetNormalizedNoise_zero_delta hε]
  change Measure.map (fun z : E 1 => z 0 / dpGamma ε 0)
    (Measure.map (fun z : E 1 => dpGamma ε 0 • z)
      (Measure.map (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x))
        (laplaceLocationLaw 0 ε⁻¹))) = _
  have ha : Measurable (fun z : E 1 => z 0 / dpGamma ε 0) := by fun_prop
  have hb : Measurable (fun z : E 1 => dpGamma ε 0 • z) := by fun_prop
  have hc : Measurable (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x)) := by fun_prop
  rw [Measure.map_map ha hb, Measure.map_map (ha.comp hb) hc]
  have heq : (fun z : E 1 => z 0 / dpGamma ε 0) ∘ (fun z : E 1 => dpGamma ε 0 • z) ∘
      (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x)) = id := by
    funext x
    simp [Function.comp_def, euclideanCoordinateEquiv, hg]
  rw [Function.comp_assoc, heq, Measure.map_id]


end FormalDP
