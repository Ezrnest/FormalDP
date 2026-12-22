import FormalDP.Statistics.Models.BernoulliSample
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Fisher information of a Bernoulli count passed through an arbitrary kernel. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {Y : Type*} [MeasurableSpace Y] {n : ℕ}

/-- The sum of the count-conditioned output laws dominates the experiment at
every success probability, independently of the parameter. -/
def bernoulliCountOutputReference (K : Kernel (Fin (n + 1)) Y) : Measure Y :=
  ∑ k, K k

instance bernoulliCountOutputReference_isFiniteMeasure (K : Kernel (Fin (n + 1)) Y)
    [IsMarkovKernel K] : IsFiniteMeasure (bernoulliCountOutputReference K) := by
  unfold bernoulliCountOutputReference
  infer_instance

theorem bernoulliCountOutput_le_reference (K : Kernel (Fin (n + 1)) Y) (k : Fin (n + 1)) :
    K k ≤ bernoulliCountOutputReference K := by
  classical
  exact Finset.single_le_sum (fun i _ => Measure.zero_le (K i)) (Finset.mem_univ k)

/-- Each count-conditioned law is dominated by the common reference. -/
theorem bernoulliCountOutput_ac_reference (K : Kernel (Fin (n + 1)) Y) (k : Fin (n + 1)) :
    K k ≪ bernoulliCountOutputReference K :=
  Measure.absolutelyContinuous_of_le (bernoulliCountOutput_le_reference K k)

/-- The real density of the output law at a fixed input count. -/
def bernoulliCountOutputDensity (K : Kernel (Fin (n + 1)) Y) (k : Fin (n + 1)) (y : Y) : ℝ :=
  ((K k).rnDeriv (bernoulliCountOutputReference K) y).toReal

theorem measurable_bernoulliCountOutputDensity (K : Kernel (Fin (n + 1)) Y) (k : Fin (n + 1)) :
    Measurable (bernoulliCountOutputDensity K k) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem bernoulliCountOutputDensity_nonneg (K : Kernel (Fin (n + 1)) Y)
    (k : Fin (n + 1)) (y : Y) : 0 ≤ bernoulliCountOutputDensity K k y := ENNReal.toReal_nonneg

theorem bernoulliCountOutputDensity_le_one_ae (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    (k : Fin (n + 1)) : ∀ᵐ y ∂bernoulliCountOutputReference K, bernoulliCountOutputDensity K k y ≤ 1 := by
  filter_upwards [Measure.rnDeriv_le_one_of_le (bernoulliCountOutput_le_reference K k)] with y hy
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hy).trans_eq ENNReal.toReal_one

theorem integrable_bernoulliCountOutputDensity (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    (k : Fin (n + 1)) : Integrable (bernoulliCountOutputDensity K k) (bernoulliCountOutputReference K) :=
  Measure.integrable_toReal_rnDeriv

theorem integral_bernoulliCountOutputDensity (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    (k : Fin (n + 1)) : ∫ y, bernoulliCountOutputDensity K k y ∂bernoulliCountOutputReference K = 1 := by
  unfold bernoulliCountOutputDensity
  rw [Measure.integral_toReal_rnDeriv (bernoulliCountOutput_ac_reference K k)]
  exact probReal_univ

/-- The common-reference density of the output under the Bernoulli experiment. -/
def bernoulliCountMixtureDensity (K : Kernel (Fin (n + 1)) Y) (p : ℝ) (y : Y) : ℝ :=
  ∑ k : Fin (n + 1), bernoulliCountMass n p k * bernoulliCountOutputDensity K k y

/-- The derivative of the output density with respect to success probability. -/
def bernoulliCountMixtureDerivative (K : Kernel (Fin (n + 1)) Y) (p : ℝ) (y : Y) : ℝ :=
  ∑ k : Fin (n + 1), bernoulliCountMass n p k *
    (((k.val : ℝ) - n * p) / (p * (1 - p))) * bernoulliCountOutputDensity K k y

theorem measurable_bernoulliCountMixtureDensity (K : Kernel (Fin (n + 1)) Y) (p : ℝ) :
    Measurable (bernoulliCountMixtureDensity K p) := by
  unfold bernoulliCountMixtureDensity
  exact Finset.measurable_fun_sum _ fun k _ =>
    measurable_const.mul (measurable_bernoulliCountOutputDensity K k)

theorem hasDerivAt_bernoulliCountMixtureDensity (K : Kernel (Fin (n + 1)) Y) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (y : Y) :
    HasDerivAt (fun u => bernoulliCountMixtureDensity K u y) (bernoulliCountMixtureDerivative K p y) p := by
  unfold bernoulliCountMixtureDensity bernoulliCountMixtureDerivative
  have h := HasDerivAt.sum fun (k : Fin (n + 1)) (_ : k ∈ Finset.univ) =>
    (hasDerivAt_bernoulliCountMass n k hp hp' (Nat.le_of_lt_succ k.isLt)).mul_const
      (bernoulliCountOutputDensity K k y)
  have he : (∑ k : Fin (n + 1), fun u =>
      bernoulliCountMass n u k * bernoulliCountOutputDensity K k y) =
      (fun u => ∑ k : Fin (n + 1), bernoulliCountMass n u k * bernoulliCountOutputDensity K k y) := by
    funext u
    simp only [Finset.sum_apply]
  rwa [he] at h

theorem hasDerivAt_log_bernoulliCountMixtureDensity (K : Kernel (Fin (n + 1)) Y) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (y : Y) (hy : bernoulliCountMixtureDensity K p y ≠ 0) :
    HasDerivAt (fun u => Real.log (bernoulliCountMixtureDensity K u y))
      (bernoulliCountMixtureDerivative K p y / bernoulliCountMixtureDensity K p y) p :=
  (hasDerivAt_bernoulliCountMixtureDensity K hp hp' y).log hy

/-- The density used for Fisher information is that of the actual count release. -/
theorem bernoulliCountOutputLaw_withDensity (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    (p : Set.Icc (0 : ℝ) 1) :
    ((bernoulliSampleLaw n p).map bernoulliPositiveCount).bind K =
      (bernoulliCountOutputReference K).withDensity fun y =>
        ENNReal.ofReal (bernoulliCountMixtureDensity K p y) := by
  ext A hA
  rw [Measure.bind_apply hA K.aemeasurable, lintegral_fintype,
    withDensity_apply _ hA]
  have hmixture :
      (fun y => ENNReal.ofReal (bernoulliCountMixtureDensity K p y)) =ᵐ[bernoulliCountOutputReference K]
        fun y => ∑ k : Fin (n + 1), ENNReal.ofReal (bernoulliCountMass n p k) *
          (K k).rnDeriv (bernoulliCountOutputReference K) y := by
    have hfinite : ∀ᵐ y ∂bernoulliCountOutputReference K,
        ∀ k : Fin (n + 1), (K k).rnDeriv (bernoulliCountOutputReference K) y ≠ ⊤ :=
      ae_all_iff.mpr fun k => (Measure.rnDeriv_lt_top _ _).mono fun _ h => h.ne
    filter_upwards [hfinite] with y hy
    unfold bernoulliCountMixtureDensity
    rw [ENNReal.ofReal_sum_of_nonneg (fun (i : Fin (n + 1)) _ => mul_nonneg
      (bernoulliCountMass_nonneg n p.property.1 p.property.2 i)
      (bernoulliCountOutputDensity_nonneg K i y))]
    apply Finset.sum_congr rfl
    intro k _
    rw [ENNReal.ofReal_mul (bernoulliCountMass_nonneg n p.property.1 p.property.2 k),
      bernoulliCountOutputDensity, ENNReal.ofReal_toReal (hy k)]
  rw [lintegral_congr_ae (ae_restrict_of_ae hmixture), lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [bernoulliSampleLaw_map_positiveCount_singleton, lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
      Measure.setLIntegral_rnDeriv (bernoulliCountOutput_ac_reference K k), mul_comm]
  · intro k _
    exact measurable_const.mul (Measure.measurable_rnDeriv _ _)

/-- The output Fisher information in success probability. The ratio is zero
where the mixture density vanishes. -/
def bernoulliCountOutputFisher (K : Kernel (Fin (n + 1)) Y) (p : ℝ) : ℝ :=
  ∫ y, (bernoulliCountMixtureDerivative K p y) ^ 2 / bernoulliCountMixtureDensity K p y
    ∂bernoulliCountOutputReference K

/-- Output mass of a singleton, extended polynomially in the probability parameter. -/
def bernoulliCountOutputMass (K : Kernel (Fin (n + 1)) Y) (p : ℝ) (y : Y) : ℝ :=
  ∑ k : Fin (n + 1), bernoulliCountMass n p k * (K k).real {y}

/-- The polynomial output-mass derivative at an interior success probability. -/
def bernoulliCountOutputMassDerivative (K : Kernel (Fin (n + 1)) Y) (p : ℝ) (y : Y) : ℝ :=
  ∑ k : Fin (n + 1), bernoulliCountMass n p k *
    (((k.val : ℝ) - n * p) / (p * (1 - p))) * (K k).real {y}

theorem hasDerivAt_bernoulliCountOutputMass (K : Kernel (Fin (n + 1)) Y) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (y : Y) :
    HasDerivAt (fun u => bernoulliCountOutputMass K u y) (bernoulliCountOutputMassDerivative K p y) p := by
  unfold bernoulliCountOutputMass bernoulliCountOutputMassDerivative
  have h := HasDerivAt.sum fun (k : Fin (n + 1)) (_ : k ∈ Finset.univ) =>
    (hasDerivAt_bernoulliCountMass n k hp hp' (Nat.le_of_lt_succ k.isLt)).mul_const ((K k).real {y})
  have he : (∑ k : Fin (n + 1), fun u => bernoulliCountMass n u k * (K k).real {y}) =
      (fun u => ∑ k : Fin (n + 1), bernoulliCountMass n u k * (K k).real {y}) := by
    funext u
    simp only [Finset.sum_apply]
  rwa [he] at h

private theorem density_singleton_mul_reference (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    [MeasurableSingletonClass Y] (k : Fin (n + 1)) (y : Y) :
    bernoulliCountOutputDensity K k y * (bernoulliCountOutputReference K).real {y} = (K k).real {y} := by
  have h := Measure.setIntegral_toReal_rnDeriv (bernoulliCountOutput_ac_reference K k) {y}
  simpa [bernoulliCountOutputDensity, smul_eq_mul, mul_comm, measureReal_def] using h

/-- For a finite output alphabet, the same Fisher information is the sum of
squared mass derivatives divided by the corresponding masses. -/
theorem bernoulliCountOutputFisher_eq_sum (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    [Fintype Y] [MeasurableSingletonClass Y] (p : ℝ) :
    bernoulliCountOutputFisher K p =
      ∑ y, (bernoulliCountOutputMassDerivative K p y) ^ 2 / bernoulliCountOutputMass K p y := by
  classical
  unfold bernoulliCountOutputFisher
  rw [integral_fintype (Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro y _
  let v := (bernoulliCountOutputReference K).real {y}
  have hm : bernoulliCountOutputMass K p y = bernoulliCountMixtureDensity K p y * v := by
    unfold bernoulliCountOutputMass bernoulliCountMixtureDensity
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_assoc, v, density_singleton_mul_reference]
  have hd : bernoulliCountOutputMassDerivative K p y = bernoulliCountMixtureDerivative K p y * v := by
    unfold bernoulliCountOutputMassDerivative bernoulliCountMixtureDerivative
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_assoc, v, density_singleton_mul_reference]
  rw [hm, hd, smul_eq_mul]
  change v * (bernoulliCountMixtureDerivative K p y ^ 2 / bernoulliCountMixtureDensity K p y) = _
  by_cases hv : v = 0
  · simp [hv]
  by_cases hq : bernoulliCountMixtureDensity K p y = 0
  · simp [hq]
  field_simp

end FormalDP
end
