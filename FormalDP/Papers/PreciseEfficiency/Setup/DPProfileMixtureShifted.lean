import FormalDP.Statistics.Models.Categorical.CountLimits
import FormalDP.PrivateStatistics.Risk.CountProfile

/-!
# Papers / PreciseEfficiency / Setup / DPProfileMixtureShifted

This module supplies the missing weld between the transition-regime state limit
and the fixed-profile-kernel push-forward, i.e. the Lean counterpart of
`eq:gaussian-kernel-output-mixture` in the transition regime.


The paper's state at sample size `n` is `γ_n (C_n - n π_0)`, where `C_n` is the
multinomial count vector, `γ_n → 0` and `n γ_n ^ 2 → λ`.  Writing
`C_n - n π_0 = Σ_{i<n} (indicator(S i) - q_n) + n (q_n - π_0)` exposes the
state as the scaled centered iid sum plus a deterministic shift `β_n`, so the
scaled triangular-array CLT `vectorIIDSumLaw_tendsto_scaled_gaussian` applies
directly and produces the Gaussian with covariance `λ Σ_{π_0}`.

The resulting state law is `normalizedCategoricalCountLawVaryingScaledShifted`
below.  Its push-forward through a fixed profile kernel `K` is exactly the
mixture `∫_{E_k} K_x N_k(√(1+λ) B h, λ Σ_{π_0})(dx)` of
`eq:gaussian-kernel-output-mixture`: the limit law is
`translatedCategoricalGaussianLaw (√λ • A_Σ) (√(1+λ) • B h)` and
`profileKernelOutputProbabilityMeasure K` binds it against `K.kernel`.

The state limit is an *input* (its covariance identity and shift convergence
are explicit hypotheses), and `h` stays a free variable so that a downstream
uniform-over-`H` statement can be derived for each fixed `h`.  No risk closure
and no state-limit bound is re-proved here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter BoundedContinuousFunction
open scoped Topology ENNReal BoundedContinuousFunction RealInnerProductSpace

namespace FormalDP

variable {d : ℕ} {κ : ℝ} {Z : Type*}

variable [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]

/-! ## The scaled local-alternative state -/

/-- The count law of the local alternative at sample size `n`: the law of
`β n + γ n • ∑_{i<n} (indicator(S i) - q_n)`, where the observations are iid
`categoricalLaw (q n)`.

Here `γ n` is the paper's `γ_n`: the state `γ_n (C_n - n π_0)` is recovered by
choosing the shift `β n = n γ_n (q_n - π_0)`.  The library's
`normalizedCategoricalCountLawVaryingShifted` is the unit-scale case
`γ n = (√n)⁻¹` (see `normalizedCategoricalCountLawVaryingScaledShifted_inv_sqrt`
below). -/
def normalizedCategoricalCountLawVaryingScaledShifted
    (q : ℕ → CategoricalParameter d) (γ : ℕ → ℝ) (β : ℕ → E d) (n : ℕ) :
    ProbabilityMeasure (E d) :=
  ⟨(vectorIIDSumLaw (categoricalLaw (q n)) (categoricalCenteredIndicator (q n))
      (measurable_of_countable _) n (γ n) : Measure (E d)).map (β n + ·),
    (Measure.isProbabilityMeasure_map_iff
      (show Measurable (β n + ·) by fun_prop).aemeasurable).mpr inferInstance⟩

@[simp] theorem normalizedCategoricalCountLawVaryingScaledShifted_coe
    (q : ℕ → CategoricalParameter d) (γ : ℕ → ℝ) (β : ℕ → E d) (n : ℕ) :
    (normalizedCategoricalCountLawVaryingScaledShifted q γ β n : Measure (E d)) =
      (vectorIIDSumLaw (categoricalLaw (q n)) (categoricalCenteredIndicator (q n))
        (measurable_of_countable _) n (γ n) : Measure (E d)).map (β n + ·) := rfl

/-- The unit-scale iid sum law is the library's normalized varying count law. -/
private theorem vectorIIDSumLaw_inv_sqrt_varying_eq (q : ℕ → CategoricalParameter d)
    (n : ℕ) :
    (vectorIIDSumLaw (categoricalLaw (q n)) (categoricalCenteredIndicator (q n))
      (measurable_of_countable _) n (Real.sqrt (n : ℝ))⁻¹ : Measure (E d)) =
      (normalizedCategoricalCountLawVarying q n : Measure (E d)) := by
  change (iidLaw (categoricalLaw (q n)) n).map
      (fun S => (Real.sqrt (n : ℝ))⁻¹ •
        ∑ i, categoricalCenteredIndicator (q n) (S i)) =
    (iidLaw (categoricalLaw (q n)) n).map (normalizedCategoricalCountVectorVarying q n)
  apply Measure.map_congr
  filter_upwards [] with S
  simp only [normalizedCategoricalCountVectorVarying]
  simp [categoricalCenteredIndicator, Finset.sum_sub_distrib, ← categoricalCountVector_sum,
    Nat.cast_smul_eq_nsmul]

/-- The unit-scale case is exactly the library's shifted count law. -/
@[simp] theorem normalizedCategoricalCountLawVaryingScaledShifted_inv_sqrt
    (q : ℕ → CategoricalParameter d) (β : ℕ → E d) (n : ℕ) :
    (normalizedCategoricalCountLawVaryingScaledShifted q
        (fun _ : ℕ => (Real.sqrt (n : ℝ))⁻¹) β n : Measure (E d)) =
      (normalizedCategoricalCountLawVaryingShifted q β n : Measure (E d)) := by
  rw [normalizedCategoricalCountLawVaryingScaledShifted_coe,
    normalizedCategoricalCountLawVaryingShifted_coe,
    vectorIIDSumLaw_inv_sqrt_varying_eq]

/-- Scalar multiplication of a continuous linear map does not change the
push-forward up to the pointwise scalar action. -/
private theorem measure_map_smul_clm_eq (c : ℝ) (A : E d →L[ℝ] E d)
    (ν : Measure (E d)) :
    Measure.map (c • A) ν = Measure.map (fun z => c • A z) ν := rfl

/-! ## The state limit -/

/-- Moving categorical CLT with an explicit scale `γ` and deterministic shift
`β`.  When `γ → 0`, `n γ n ^ 2 → λ` and `β n → β_lim`, the scaled state
converges weakly to `translatedCategoricalGaussianLaw (√λ • A) β_lim`: the
Gaussian with covariance factor `λ` times that of `A`, translated by `β_lim`.

The covariance input is the unit-scale identity `⟪t, Σ_{q_n} t⟫ → ‖Aᵀ t‖²`; the
factor `λ` enters only through the scale `γ`. -/
theorem normalizedCategoricalCountLawVaryingScaledShifted_tendsto_gaussian
    (q : ℕ → CategoricalParameter d) (A : E d →L[ℝ] E d)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ a ∂categoricalLaw (q n),
      ‖categoricalCenteredIndicator (q n) a‖ ≤ B)
    (hcov : ∀ t : E d, Tendsto
      (fun n => ⟪t, categoricalCountCovarianceOperator (q n) t⟫)
      atTop (𝓝 (‖A.adjoint t‖ ^ 2)))
    (γ : ℕ → ℝ) (hγc : Tendsto γ atTop (𝓝 0))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lam))
    (β : ℕ → E d) (β_lim : E d) (hβ : Tendsto β atTop (𝓝 β_lim)) :
    Tendsto (fun n => normalizedCategoricalCountLawVaryingScaledShifted q γ β n) atTop
      (𝓝 (translatedCategoricalGaussianLaw (Real.sqrt lam • A) β_lim)) := by
  have hf : ∀ n, Measurable (categoricalCenteredIndicator (q n)) :=
    fun n => measurable_of_countable _
  have h0 : ∀ n, ∫ a, categoricalCenteredIndicator (q n) a ∂categoricalLaw (q n) = 0 :=
    fun n => categoricalCenteredIndicator_mean (q n)
  have hv : ∀ t : E d, Tendsto
      (fun n => ∫ a, ⟪categoricalCenteredIndicator (q n) a, t⟫ ^ 2
        ∂categoricalLaw (q n))
      atTop (𝓝 (‖A.adjoint t‖ ^ 2)) := by
    intro t
    have heq : ∀ n, (∫ a, ⟪categoricalCenteredIndicator (q n) a, t⟫ ^ 2
        ∂categoricalLaw (q n)) =
        ⟪t, categoricalCountCovarianceOperator (q n) t⟫ := by
      intro n
      have hquad := secondMoment_quadratic (categoricalCenteredIndicator (q n))
        (categoricalLaw_memLp (q n) _ 2) t
      have hsecond : secondMoment (categoricalCenteredIndicator (q n))
          (categoricalLaw_memLp (q n) _ 2) = categoricalCountCovarianceOperator (q n) := by
        apply (operatorMatrix d).injective
        rw [categoricalCenteredIndicator_secondMoment]
        change categoricalCovariance (q n).val =
          (operatorMatrix d) ((operatorMatrix d).symm (categoricalCovariance (q n).val))
        rw [(operatorMatrix d).apply_symm_apply]
      rw [hsecond] at hquad
      exact hquad.symm
    apply (hcov t).congr'
    filter_upwards [] with n
    exact (heq n).symm
  have hclt := vectorIIDSumLaw_tendsto_scaled_gaussian
    (P := fun n : ℕ => categoricalLaw (q n))
    (X := fun n => categoricalCenteredIndicator (q n))
    hf hB hbound h0 γ hγc hlam hγ A hv
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have hbase := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hclt t
  have hphase : Tendsto
      (fun n => Complex.exp ((⟪β n, t⟫ : ℝ) * Complex.I)) atTop
      (𝓝 (Complex.exp ((⟪β_lim, t⟫ : ℝ) * Complex.I))) := by
    apply Complex.continuous_exp.tendsto _ |>.comp
    have hi_cont : Continuous (fun x : E d => ⟪x, t⟫) :=
      continuous_id.inner continuous_const
    have hi : Tendsto (fun n => ⟪β n, t⟫) atTop (𝓝 ⟪β_lim, t⟫) :=
      hi_cont.continuousAt.tendsto.comp hβ
    exact ((Complex.continuous_ofReal.tendsto _).comp hi).mul_const Complex.I
  have hprod := hbase.mul hphase
  have hleft :
      (fun n => charFun
        (normalizedCategoricalCountLawVaryingScaledShifted q γ β n : Measure (E d)) t) =
        (fun n => charFun
          (vectorIIDSumLaw (categoricalLaw (q n)) (categoricalCenteredIndicator (q n))
            (measurable_of_countable _) n (γ n) : Measure (E d)) t *
            Complex.exp ((⟪β n, t⟫ : ℝ) * Complex.I)) := by
    funext n
    rw [normalizedCategoricalCountLawVaryingScaledShifted_coe, charFun_map_const_add]
  rw [hleft]
  simpa only [translatedCategoricalGaussianLaw_coe, charFun_map_const_add,
    measure_map_smul_clm_eq, ProbabilityMeasure.coe_mk] using hprod

/-- Parametric form of the scaled state limit: convergence of the categorical
parameters discharges both the envelope and the covariance identity. -/
theorem normalizedCategoricalCountLawVaryingScaledShifted_tendsto_gaussian_of_parameter_tendsto
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (γ : ℕ → ℝ) (hγc : Tendsto γ atTop (𝓝 0))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lam))
    (β : ℕ → E d) (β_lim : E d) (hβ : Tendsto β atTop (𝓝 β_lim)) :
    Tendsto (fun n => normalizedCategoricalCountLawVaryingScaledShifted q γ β n) atTop
      (𝓝 (translatedCategoricalGaussianLaw (Real.sqrt lam • A) β_lim)) := by
  refine normalizedCategoricalCountLawVaryingScaledShifted_tendsto_gaussian
    q A 2 (by norm_num) ?_ ?_ γ hγc lam hlam hγ β β_lim hβ
  · intro n
    exact Filter.Eventually.of_forall (categoricalCenteredIndicator_norm_le_two (q n))
  · intro t
    have hcov :=
      categoricalCountCovarianceOperator_quadratic_tendsto_of_parameter_tendsto q q₀ hq t
    simpa [hA t] using hcov

/-! ## The output mixture -/

/-- **The missing weld.**  A fixed profile kernel transports the scaled
local-alternative state limit to the output law, identifying the local output
limit as the mixture `∫_{E_k} K_x N_k(√(1+λ) B h, λ Σ_{π_0})(dx)` of
`eq:gaussian-kernel-output-mixture`.

The state limit is used as an input: `hcov` is the unit-scale covariance
identity, `hγ`/`hβ` are the scale and shift convergences, and `h` (through
`β_lim`) is still free. -/
theorem profileKernelOutputProbabilityMeasure_scaledShifted_tendsto
    (q : ℕ → CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ a ∂categoricalLaw (q n),
      ‖categoricalCenteredIndicator (q n) a‖ ≤ B)
    (hcov : ∀ t : E d, Tendsto
      (fun n => ⟪t, categoricalCountCovarianceOperator (q n) t⟫)
      atTop (𝓝 (‖A.adjoint t‖ ^ 2)))
    (γ : ℕ → ℝ) (hγc : Tendsto γ atTop (𝓝 0))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lam))
    (β : ℕ → E d) (β_lim : E d) (hβ : Tendsto β atTop (𝓝 β_lim)) :
    Tendsto
      (fun n => profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLawVaryingScaledShifted q γ β n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K
        (translatedCategoricalGaussianLaw (Real.sqrt lam • A) β_lim))) :=
  profileKernelOutputProbabilityMeasure_tendsto_of_boundedLipschitzTransfer
    K hK (fun n => normalizedCategoricalCountLawVaryingScaledShifted q γ β n)
    (translatedCategoricalGaussianLaw (Real.sqrt lam • A) β_lim)
    (normalizedCategoricalCountLawVaryingScaledShifted_tendsto_gaussian
      q A B hB hbound hcov γ hγc lam hlam hγ β β_lim hβ)

/-- Bounded-continuous test-function form of the output mixture limit. -/
theorem profileKernelOutputProbabilityMeasure_scaledShifted_integral_tendsto
    (q : ℕ → CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ a ∂categoricalLaw (q n),
      ‖categoricalCenteredIndicator (q n) a‖ ≤ B)
    (hcov : ∀ t : E d, Tendsto
      (fun n => ⟪t, categoricalCountCovarianceOperator (q n) t⟫)
      atTop (𝓝 (‖A.adjoint t‖ ^ 2)))
    (γ : ℕ → ℝ) (hγc : Tendsto γ atTop (𝓝 0))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lam))
    (β : ℕ → E d) (β_lim : E d) (hβ : Tendsto β atTop (𝓝 β_lim))
    (F : Z →ᵇ ℝ) :
    Tendsto
      (fun n => ∫ z, F z ∂(profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLawVaryingScaledShifted q γ β n) : Measure Z)) atTop
      (𝓝 (∫ z, F z ∂(profileKernelOutputProbabilityMeasure K
        (translatedCategoricalGaussianLaw (Real.sqrt lam • A) β_lim) : Measure Z))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (profileKernelOutputProbabilityMeasure_scaledShifted_tendsto
      q K hK A B hB hbound hcov γ hγc lam hlam hγ β β_lim hβ)) F

/-- Profile form of the weld: a legal profile kernel `K` of parameter `κ` needs
no separately supplied transfer certificate. -/
theorem profileKernelOutputProbabilityMeasure_scaledShifted_tendsto_of_profile
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (K : ProfileKernel κ (E d) Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (γ : ℕ → ℝ) (hγc : Tendsto γ atTop (𝓝 0))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lam))
    (β : ℕ → E d) (β_lim : E d) (hβ : Tendsto β atTop (𝓝 β_lim)) :
    Tendsto
      (fun n => profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLawVaryingScaledShifted q γ β n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K
        (translatedCategoricalGaussianLaw (Real.sqrt lam • A) β_lim))) := by
  refine profileKernelOutputProbabilityMeasure_scaledShifted_tendsto
    q K ?_ A 2 (by norm_num) ?_ ?_ γ hγc lam hlam hγ β β_lim hβ
  · exact K.boundedLipschitzTransfer hκ hκ1
  · intro n
    exact Filter.Eventually.of_forall (categoricalCenteredIndicator_norm_le_two (q n))
  · intro t
    have hcov :=
      categoricalCountCovarianceOperator_quadratic_tendsto_of_parameter_tendsto q q₀ hq t
    simpa [hA t] using hcov

/-- Parametric form of the weld with the paper's shift
`β_lim = √(1+λ) • B h`.  The direction `h` is a free parameter, so the result
is available for each fixed `h` and can be uniformized downstream. -/
theorem profileKernelOutputProbabilityMeasure_scaledShifted_tendsto_of_lambda
    {p : ℕ} (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (K : ProfileKernel κ (E d) Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (Bop : E p →L[ℝ] E d) (h : E p)
    (γ : ℕ → ℝ) (hγc : Tendsto γ atTop (𝓝 0))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lam))
    (β : ℕ → E d)
    (hβ : Tendsto β atTop (𝓝 (Real.sqrt (1 + lam) • (Bop h)))) :
    Tendsto
      (fun n => profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLawVaryingScaledShifted q γ β n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K
        (translatedCategoricalGaussianLaw (Real.sqrt lam • A)
          (Real.sqrt (1 + lam) • (Bop h))))) :=
  profileKernelOutputProbabilityMeasure_scaledShifted_tendsto_of_profile
    q q₀ hq K hκ hκ1 A hA γ hγc lam hlam hγ β (Real.sqrt (1 + lam) • (Bop h)) hβ

/-! ## Identification of the Gaussian mixture -/

/-- The translated categorical Gaussian `translatedCategoricalGaussianLaw (√λ • A) μ`
is the law of `μ + √λ • A X` for `X` standard Gaussian.  With
`μ = √(1+λ) • B h` this is the paper's
`√(1+λ) B h + √λ G_{π_0}`. -/
theorem translatedCategoricalGaussianLaw_smul_sqrt_coe
    (A : E d →L[ℝ] E d) (lam : ℝ) (μ : E d) :
    (translatedCategoricalGaussianLaw (Real.sqrt lam • A) μ : Measure (E d)) =
      (stdGaussian (E d)).map (fun x => μ + Real.sqrt lam • A x) := by
  rw [translatedCategoricalGaussianLaw_coe,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The paper's limiting mixture law written out: it is the law of
`√(1+λ) B h + √λ G_{π_0}` for a covariance factor `A` of `Σ_{π_0}`. -/
theorem translatedCategoricalGaussianLaw_sqrt_smul_eq_affine
    {p : ℕ} (A : E d →L[ℝ] E d) (lam : ℝ) (Bop : E p →L[ℝ] E d) (h : E p) :
    (translatedCategoricalGaussianLaw (Real.sqrt lam • A)
        (Real.sqrt (1 + lam) • (Bop h)) : Measure (E d)) =
      (stdGaussian (E d)).map
        (fun x => Real.sqrt (1 + lam) • (Bop h) + Real.sqrt lam • A x) :=
  translatedCategoricalGaussianLaw_smul_sqrt_coe A lam (Real.sqrt (1 + lam) • (Bop h))

end FormalDP
