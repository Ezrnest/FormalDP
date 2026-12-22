import FormalDP.Statistics.Models.GaussianDesign
import FormalDP.Probability.Poisson

/-!
# Gaussian-design Poisson log-linear regression

Actual Poisson(exp η) response identification, normalization, residual moments
and null score for `tab:glm-regime-constants`. Joint regression DQM / L¹-C¹
is proved in `PoissonRegression/Regularity`; actual risk conclusions are in
the paper application module.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace FormalDP
/-- Positive Poisson rate corresponding to the log natural parameter. -/
def poissonLogRate (η : ℝ) : ℝ≥0 := ⟨Real.exp η, (Real.exp_pos _).le⟩

/-- Canonical response law relative to Poisson(1) at the null center. -/
def poissonLogResponseLaw (η : ℝ) : Measure ℕ := (poissonMeasure 1).withDensity
  (fun n => ENNReal.ofReal (canonicalResponseWeight (fun k : ℕ => (k : ℝ)) Real.exp 1 η n))

theorem poissonLogResponse_mass (η : ℝ) (n : ℕ) :
    canonicalResponseWeight (fun k : ℕ => (k : ℝ)) Real.exp 1 η n *
      (Real.exp (-1)*(1 : ℝ)^n/(n.factorial : ℝ)) =
      Real.exp (-Real.exp η)*(Real.exp η)^n/(n.factorial : ℝ) := by
  simp only [canonicalResponseWeight, Real.exp_zero, div_one, one_pow, mul_one]
  rw [← mul_div_assoc, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  ring

theorem poissonLogResponseLaw_eq (η : ℝ) : poissonLogResponseLaw η = poissonMeasure (poissonLogRate η) := by
  apply Measure.ext_of_singleton
  intro n
  rw [poissonLogResponseLaw, withDensity_apply _ (MeasurableSet.singleton _), lintegral_singleton,
    poissonMeasure_singleton, poissonMeasure_singleton]
  rw [← ENNReal.ofReal_mul (show 0 ≤ canonicalResponseWeight (fun k : ℕ => (k : ℝ)) Real.exp 1 η n from (Real.exp_pos _).le)]
  congr 1
  exact poissonLogResponse_mass η n

instance poissonLogResponseLaw_probability (η : ℝ) : IsProbabilityMeasure (poissonLogResponseLaw η) := by
  rw [poissonLogResponseLaw_eq]
  infer_instance

theorem poissonLogResponse_normalized (η : ℝ) :
    (∫ n, canonicalResponseWeight (fun k : ℕ => (k : ℝ)) Real.exp 1 η n ∂poissonMeasure 1) = 1 := by
  have he := integral_withDensity_eq_integral_toReal_smul
    (μ := poissonMeasure 1)
    (measurable_of_countable (fun n => ENNReal.ofReal (canonicalResponseWeight (fun k : ℕ => (k : ℝ)) Real.exp 1 η n)))
    (Filter.Eventually.of_forall fun n => ENNReal.ofReal_lt_top) (fun _ : ℕ => (1 : ℝ))
  change (∫ n, (1 : ℝ) ∂poissonLogResponseLaw η) = _ at he
  have hp (n : ℕ) : 0 ≤ canonicalResponseWeight (fun k : ℕ => (k : ℝ)) Real.exp 1 η n := (Real.exp_pos _).le
  simp only [integral_const, probReal_univ, smul_eq_mul, ENNReal.toReal_ofReal (hp _), mul_one] at he
  exact he.symm

theorem poissonLogCumulant_secondDeriv_zero : iteratedDeriv 2 Real.exp 0 = 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp only [Real.deriv_exp, Real.exp_zero]

theorem poissonLogResponse_abs_mean :
    (∫ n : ℕ, |((n : ℝ)-deriv Real.exp 0)/1| ∂poissonMeasure 1) = 2/Real.exp 1 := by
  simp only [Real.deriv_exp, Real.exp_zero, div_one]
  have he := poisson_integral_centered_abs (1 : ℝ≥0)
  norm_num [poissonMeasure_real_singleton, Real.exp_neg] at he
  simpa only [div_eq_mul_inv] using he

/-- Actual canonical Poisson log-linear regression under Gaussian design. -/
def poissonRegressionLaw (θ : E p) : Measure (E p × ℕ) :=
  canonicalGaussianLaw (poissonMeasure 1) (fun n : ℕ => (n : ℝ)) Real.exp 1 θ

instance poissonRegressionLaw_probability (θ : E p) : IsProbabilityMeasure (poissonRegressionLaw θ) := by
  exact canonicalGaussianLaw_probability (measurable_of_countable _) Real.continuous_exp.measurable 1
    poissonLogResponse_normalized θ

/-- Centered L² null score of the actual Poisson regression law. -/
def poissonRegressionNullScore (p : ℕ) : Score (poissonRegressionLaw (0 : E p)) p :=
  canonicalGaussianNullScore (fun n : ℕ => (n : ℝ)) Real.exp 1 (deriv Real.exp 0)
    (measurable_of_countable _) (canonicalResponse_amplitude_memLp poissonLogResponse_normalized (deriv Real.exp 0))

theorem poissonRegressionNullScore_value (z : E p × ℕ) :
    (poissonRegressionNullScore p).toFun z = ((z.2 : ℝ)-1) • z.1 := by
  simp only [poissonRegressionNullScore, canonicalGaussianNullScore, Real.deriv_exp, Real.exp_zero, div_one]

theorem poissonRegressionNullScore_fisher (hp : 0 < p) :
    fisherInformation (poissonRegressionNullScore p) = ContinuousLinearMap.id ℝ (E p) := by
  have hh := canonicalGaussianNullScore_fisher_cumulant hp (measurable_of_countable (fun n : ℕ => (n : ℝ)))
    poissonLogResponse_normalized
  rw [poissonLogCumulant_secondDeriv_zero, div_one, one_smul] at hh
  exact hh

theorem poissonRegression_radius_integral (f : ℝ → ℝ) :
    (∫ z, f ‖(poissonRegressionNullScore p).toFun z‖ ∂poissonRegressionLaw (0 : E p)) =
      ∫ z : E p × ℕ, f (|(z.2 : ℝ)-1| *‖z.1‖) ∂gaussianDesignLaw p (poissonMeasure 1) := by
  simp only [poissonRegressionNullScore_value, norm_smul, Real.norm_eq_abs]
  change (∫ z, f (|(z.2 : ℝ)-1| *‖z.1‖) ∂canonicalGaussianLaw (poissonMeasure 1)
    (fun n : ℕ => (n : ℝ)) Real.exp 1 (0 : E p)) = _
  rw [canonicalGaussianLaw_zero]

theorem poissonLogResponse_residual_memLp (η : ℝ) :
    MemLp (fun n : ℕ => (n : ℝ)-Real.exp η) 2 (poissonLogResponseLaw η) := by
  rw [poissonLogResponseLaw_eq]
  exact (poisson_memLp_two (poissonLogRate η)).sub (memLp_const (Real.exp η))

theorem poissonLogResponse_residual_centered (η : ℝ) :
    (∫ n : ℕ, (n : ℝ)-Real.exp η ∂poissonLogResponseLaw η) = 0 := by
  rw [poissonLogResponseLaw_eq, integral_sub (poisson_integrable_id _) (integrable_const _), poisson_integral_id]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, poissonLogRate]
  exact sub_self _

theorem poissonLogResponse_residual_secondMoment (η : ℝ) :
    (∫ n : ℕ, ((n : ℝ)-Real.exp η)^2 ∂poissonLogResponseLaw η) = Real.exp η := by
  rw [poissonLogResponseLaw_eq]
  exact poisson_integral_centered_sq (poissonLogRate η)

theorem poissonLogResponse_integral (η : ℝ) (f : ℕ → ℝ) :
    (∫ n, f n ∂poissonLogResponseLaw η) =
      ∫ n, canonicalResponseWeight (fun k : ℕ => (k : ℝ)) Real.exp 1 η n * f n ∂poissonMeasure 1 := by
  have he := integral_withDensity_eq_integral_toReal_smul
    (μ := poissonMeasure 1)
    (measurable_of_countable (fun n => ENNReal.ofReal (canonicalResponseWeight (fun k : ℕ => (k : ℝ)) Real.exp 1 η n)))
    (Filter.Eventually.of_forall fun n => ENNReal.ofReal_lt_top) f
  have hp (n : ℕ) : 0 ≤ canonicalResponseWeight (fun k : ℕ => (k : ℝ)) Real.exp 1 η n := (Real.exp_pos _).le
  simpa only [poissonLogResponseLaw, ENNReal.toReal_ofReal (hp _), smul_eq_mul] using he

/-- `tab:glm-regime-constants`: Exact Poisson radius law under the independent null response and design. -/
theorem poissonRegression_radius_law {p : ℕ} :
    (poissonRegressionLaw (0 : E p)).map (fun z => ‖(poissonRegressionNullScore p).toFun z‖) =
      ((stdGaussian (E p)).prod (poissonMeasure 1)).map
        (fun z : E p × ℕ => |(z.2 : ℝ)-1| *‖z.1‖) := by
  simp_rw [poissonRegressionNullScore_value, norm_smul, Real.norm_eq_abs]
  change (canonicalGaussianLaw (poissonMeasure 1) (fun n : ℕ => (n : ℝ)) Real.exp 1 (0 : E p)).map _ = _
  rw [canonicalGaussianLaw_zero]
  rfl

end FormalDP
