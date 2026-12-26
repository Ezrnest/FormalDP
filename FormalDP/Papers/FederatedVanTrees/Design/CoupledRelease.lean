import FormalDP.Papers.FederatedVanTrees.Design.CoupledExperiment

/-!
# Private estimation across coupled prior coordinates

An estimator of the second coordinate uses only the first-coordinate
data. Its uniform risk beats the second diagonal entry of the inverse
prior information. This distinguishes the two prior quantities in the
example after III.7 without assuming that optimal allocations can be
implemented by a protocol.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace InformationExamples
namespace Coupled
open Directional

def budget (_ : Unit) : ℝ := 1

theorem budget_nonneg (i : Unit) : 0 ≤ budget i := zero_le_one

def message (N : ℕ) (_ : Unit) : Mechanism Bool (E 1) N :=
  release SignExperiment.value 2 N 1

def readout (z : Unit → E 1) : E 1 := (16:ℝ) • z ()

variable {N : ℕ}

theorem message_private (N : ℕ) (i : Unit) : IsZCDP (message N i) (budget i) :=
  private_release SignExperiment.value (by norm_num : (0:ℝ) ≤ 2)
    (fun x y => by cases x <;> cases y <;> norm_num [SignExperiment.value])
    N (show (0:ℝ) ≤ 1 by norm_num)

theorem message_moments (hN : 0 < N) {θ : E 2} (hθ : θ ∈ region) (i : Unit) :
    MeanVariance (((sample N).law θ i).bind (message N i).kernel)
      (fun z => z 0) (θ 0) (1 / (N:ℝ) + 2^2 / (2 * (N:ℝ)^2 * 1)) := by
  rw [sample_law, message, release, privateAverage, ite_eq_left zero_lt_one]
  exact boundedGaussianMean_moments (f := scalar SignExperiment.value)
    (measurable_of_countable _) hN zero_lt_one 0 (RankOne.moments (bounds hθ).1)

/-- The first coordinate predicts the second to within one throughout
the support. Each client has budget one and there is a single client. -/
theorem achieves (hN : 128 ≤ N) :
    OneRound.Achieves (X := fun _ => Bool) (E 1) (fun _ => N) budget region
      (sample N).law RankOne.TwoDirections.second (ENNReal.ofReal 4) := by
  apply OneRound.achieves (message N) (message_private N) readout (by unfold readout; fun_prop)
  intro θ hθ
  let μ := fun i : Unit => ((sample N).law θ i).bind (message N i).kernel
  have hm := ((message_moments (by omega : 0 < N) hθ ()).comp
    (measurePreserving_eval μ ())).scale 16
  let v : ℝ := 16^2 * (1 / (N:ℝ) + 2^2 / (2 * (N:ℝ)^2 * 1))
  have hr : ∀ i, MeanVariance (Measure.pi μ) (fun z => readout z i) (16 * θ 0) v := by
    intro i
    fin_cases i
    exact hm
  refine (MeanVariance.vector_biased_risk (T := readout) (m := fun _ => 16 * θ 0)
    (e := fun _ => v) hr _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Fin.sum_univ_one]
  change v + (16 * θ 0 - θ 1)^2 ≤ 4
  have hN' : (128:ℝ) ≤ N := by exact_mod_cast hN
  have hv : v ≤ 16^2 * (1 / (128:ℝ) + 2^2 / (2 * (128:ℝ)^2 * 1)) := by
    unfold v
    gcongr
  have hb : (θ 1 - 16 * θ 0)^2 ≤ 1^2 := sq_le_sq.mpr (by simpa using (bounds hθ).2)
  nlinarith

theorem risk_lt (hN : 128 ≤ N) :
    federatedMinimaxRisk (X := fun _ => Bool) (fun _ => N) budget region
        (sample N).law RankOne.TwoDirections.second <
      ENNReal.ofReal (second * prior.information⁻¹ * secondᵀ).trace :=
  lt_of_le_of_lt (achieves hN).minimax_le
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith [prior_only_gt])).mpr prior_only_gt)

theorem bayes_lt (hN : 128 ≤ N) :
    ∃ P : InteractiveEstimator (fun _ : Unit => Bool) (fun _ => N) budget (E 1),
      (∫⁻ θ, P.risk ((sample N).law θ) (RankOne.TwoDirections.second θ) ∂prior.law) <
        ENNReal.ofReal (second * prior.information⁻¹ * secondᵀ).trace := by
  obtain ⟨K,hK,T,hT,hr⟩ := achieves hN
  refine ⟨OneRound.estimator K hK T hT, lt_of_le_of_lt ?_
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith [prior_only_gt])).mpr prior_only_gt)⟩
  have he : (∫⁻ _ : E 2, ENNReal.ofReal 4 ∂prior.law) = ENNReal.ofReal 4 := by simp
  rw [← he]
  exact lintegral_mono_ae (prior.concentrated.mono hr)

def problem (N : ℕ) :=
  (sample N).problem prior.density prior.smooth prior.energy budget_nonneg (integrable_info N)

/-- The inverse of the *restricted* prior precision still gives a
valid lower bound, even though restricting the inverse fails here. -/
theorem allocation_lower (N : ℕ) :
    ENNReal.ofReal (Real.pi ^ 2)⁻¹ ≤
      ⨅ B, ⨅ _ : B ∈ (problem N).feasible, ENNReal.ofReal ((problem N).loss second B) := by
  have he : (problem N).J₀ = prior.information := prior.fisher
  have hp : (problem N).J₀.PosDef := he.symm ▸ prior.posDef
  have hl : second * secondᵀ = 1 := by
    ext i j
    have hij := Subsingleton.elim i j
    simp [hij, second, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hn : ∀ᵐ θ ∂(problem N).prior, ∀ i, 0 < (problem N).budget i →
      (problem N).J θ i * secondᵀ = 0 := by
    filter_upwards [prior.concentrated] with θ hθ
    intro i _
    change (sample N).info θ i * secondᵀ = 0
    rw [raw_information N θ i hθ, (first_orthogonal_second _).2]
  have hi : second * (problem N).J₀ * secondᵀ =
      Real.pi ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [he, prior_information]
    ext i j
    have hij := Subsingleton.elim i j
    simp [hij, second, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  have hh := (problem N).orthogonal_prior_lower hp second hl hn
  letI : Invertible (Real.pi ^ 2) := invertibleOfNonzero (by positivity)
  rw [hi, Matrix.inv_smul (A := (1 : Matrix (Fin 1) (Fin 1) ℝ)) _ (by simp), invOf_eq_inv,
    inv_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_one, smul_eq_mul, mul_one] at hh
  exact hh

theorem minimax_lower (N : ℕ) :
    ENNReal.ofReal (Real.pi ^ 2)⁻¹ ≤
      federatedMinimaxRisk (X := fun _ => Bool) (fun _ => N) budget region
        (sample N).law RankOne.TwoDirections.second := by
  have hh := (sample N).prior_minimax budget_nonneg prior.density prior.smooth prior.energy
    (integrable_info N) prior.support RankOne.TwoDirections.second
  simp only [target_matrix] at hh
  exact (allocation_lower N).trans hh

/-- The exact optimized allocation bound of B.2 is strictly below
the prior-only value even though the sample Fisher matrix annihilates
the target. There is no achievability assumption about allocations. -/
theorem allocation_lt (hN : 128 ≤ N) :
    (⨅ B, ⨅ _ : B ∈ (problem N).feasible, ENNReal.ofReal ((problem N).loss second B)) <
      ENNReal.ofReal (second * prior.information⁻¹ * secondᵀ).trace := by
  have hh := (sample N).prior_minimax budget_nonneg prior.density prior.smooth prior.energy
    (integrable_info N) prior.support RankOne.TwoDirections.second
  simp only [target_matrix] at hh
  exact lt_of_le_of_lt hh (risk_lt hN)

end Coupled
end InformationExamples
end FormalDP
end
