import FormalDP.PrivateStatistics.BernoulliFisherAttainment
import FormalDP.PrivateStatistics.BernoulliFisherUpper

/-! Matching Fisher information bounds in the sign-mean parameter. -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace FormalDP

variable {Y : Type*} [MeasurableSpace Y] {n : ℕ}

/-- Output Fisher information in the sign mean `θ`, with success probability `(1 + θ) / 2`. -/
def bernoulliSignOutputFisher (M : Mechanism Bool Y n) (θ : ℝ) : ℝ :=
  bernoulliCountOutputFisher (bernoulliCountKernel M) ((1 + θ) / 2) / 4

/-- The common-reference density represents the output law of the full-data mechanism. -/
theorem bernoulliRelease_outputLaw_withDensity (M : Mechanism Bool Y n) (p : Set.Icc (0 : ℝ) 1) :
    (bernoulliSampleLaw n p).bind M.kernel =
      (bernoulliCountOutputReference (bernoulliCountKernel M)).withDensity fun y =>
        ENNReal.ofReal (bernoulliCountMixtureDensity (bernoulliCountKernel M) p y) := by
  rw [← bernoulliCountKernel_output M p, bernoulliCountOutputLaw_withDensity]

/-- The derivative in the sign-mean parametrization is half the derivative in success probability. -/
theorem hasDerivAt_bernoulliSignOutputDensity (M : Mechanism Bool Y n) {θ : ℝ}
    (hθ₀ : -1 < θ) (hθ₁ : θ < 1) (y : Y) :
    HasDerivAt (fun u => bernoulliCountMixtureDensity (bernoulliCountKernel M) ((1 + u) / 2) y)
      (bernoulliCountMixtureDerivative (bernoulliCountKernel M) ((1 + θ) / 2) y / 2) θ := by
  have hscale : HasDerivAt (fun u : ℝ => (1 + u) / 2) (1 / 2) θ :=
    (HasDerivAt.const_add 1 (hasDerivAt_id θ)).div_const 2
  have h := hasDerivAt_bernoulliCountMixtureDensity (bernoulliCountKernel M)
    (p := (1 + θ) / 2) (by linarith) (by linarith) y
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using h.comp θ hscale

/-- Equivalently, integrate the squared sign-mean derivative divided by its density. -/
theorem bernoulliSignOutputFisher_eq_integral (M : Mechanism Bool Y n) (θ : ℝ) :
    bernoulliSignOutputFisher M θ =
      ∫ y, (bernoulliCountMixtureDerivative (bernoulliCountKernel M) ((1 + θ) / 2) y / 2) ^ 2 /
        bernoulliCountMixtureDensity (bernoulliCountKernel M) ((1 + θ) / 2) y
        ∂bernoulliCountOutputReference (bernoulliCountKernel M) := by
  unfold bernoulliSignOutputFisher bernoulliCountOutputFisher
  rw [div_eq_mul_inv, mul_comm, ← integral_const_mul]
  congr 1
  funext y
  ring

/-- Fisher information upper bound for every private release. -/
theorem bernoulliSignOutputFisher_le (M : Mechanism Bool Y n) {θ ε δ : ℝ}
    (hn : 0 < n) (hθ : |θ| ≤ 1 / 2) (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    bernoulliSignOutputFisher M θ ≤ 32768 * (n : ℝ) *
      min 1 ((n : ℝ) * (Real.exp ε - 1) ^ 2 + δ * Real.sqrt n) := by
  have hθ' := abs_le.mp hθ
  have h := bernoulliCountKernel_fisher_le M (p := (1 + θ) / 2) (ξ := 1 / 4)
    hn (by norm_num) (by linarith) (by linarith) hM hε hδ
  unfold bernoulliSignOutputFisher
  calc
    _ ≤ (512 / (1 / 4 : ℝ) ^ 4 * (n : ℝ) *
        min 1 ((n : ℝ) * (Real.exp ε - 1) ^ 2 + δ * Real.sqrt n)) / 4 :=
          div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by norm_num; ring

private theorem bernoulliCountKernel_eq_of_factor (M : Mechanism Bool Y n)
    (K : Kernel (Fin (n + 1)) Y) (hK : ∀ S, M.kernel S = K (bernoulliPositiveCount S)) :
    bernoulliCountKernel M = K := by
  apply Kernel.ext
  intro k
  obtain ⟨S, rfl⟩ := bernoulliPositiveCount_surjective n k
  rw [bernoulliCountKernel_factor]
  ext A hA
  rw [symmetrize_apply_event]
  have hcount (σ : Equiv.Perm (Fin n)) : bernoulliPositiveCount (S ∘ σ) = bernoulliPositiveCount S := by
    apply Fin.ext
    simpa only [bernoulliPositiveCount, Fin.val_mk, datasetCounts, Fintype.card_subtype] using
      congrFun (datasetCounts_permute S σ) true
  simp_rw [hK, hcount, ← Finset.sum_mul, permWeight_sum, one_mul]

/-- A matching release for the Fisher information bound. One parameter-independent
kernel works on the entire local window and includes its independent fair branch. -/
theorem bernoulliSignOutputFisher_attainment (hn : 0 < n) {ε ε₀ δ : ℝ}
    (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) (hδ : 0 ≤ δ) :
    ∃ M : Mechanism Bool (Bool × Bool) n, IsApproxDP M ε δ ∧
      (∀ S b, (M.kernel S).real {y | y.1 = b} = 1 / 2) ∧
      ∀ θ : ℝ, |θ| ≤ 1 / (2 * Real.sqrt (n : ℝ)) →
        (n : ℝ) * min 1 ((n : ℝ) * (Real.exp ε - 1) ^ 2 + δ * Real.sqrt n) /
            (4096 * Real.exp ε₀ ^ 2) ≤ bernoulliSignOutputFisher M θ := by
  let M := bernoulliFisherAttainmentRelease hn hε hδ
  refine ⟨M, isApproxDP_mono M (bernoulliFisherAttainmentRelease_isApproxDP hn hε hδ)
    le_rfl (by linarith), bernoulliFisherAttainmentRelease_branch_real hn hε hδ, ?_⟩
  intro θ hθ
  unfold bernoulliSignOutputFisher
  rw [bernoulliCountKernel_eq_of_factor M (bernoulliFisherAttainmentKernel hn hε hδ)
    (fun S => by simp [M, bernoulliFisherAttainmentRelease])]
  exact bernoulliFisherAttainment_information_lower hn hε hε₀ hδ hθ

end FormalDP
end
