import FormalDP.Probability.PsiTwo
import FormalDP.Statistics.Models.RandomCurve
import FormalDP.Statistics.Models.Sobolev

/-! A common centered pointwise ψ₂ condition for both curve observation designs. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace RandomCurve
open CosinePrior Sobolev TrigonometricSystem

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {a B : ℝ}

/-- The bound holds at every point, including points of a deterministic public grid. -/
def psiClass (S : Set (RegressionFunction μ)) (B : ℝ) : Set (RandomCurve μ) :=
  {P | P.mean ∈ S ∧ ∀ x, HasPsiTwoBound (fun ω => (P.path ω).eval x - P.mean.eval x) B P.law}

theorem deterministic_mem_psi {S : Set (RegressionFunction μ)} (hB : 0 < B)
    {f : RegressionFunction μ} (hf : f ∈ S) : deterministic f ∈ psiClass S B := by
  refine ⟨hf,fun x => ?_⟩
  change HasPsiTwoBound (fun _ => f.eval x - f.eval x) B (deterministic f).law
  simp only [sub_self]
  exact HasPsiTwoBound.zero hB

private theorem indep_coordinates (p : ℕ) (ha : 0 < a) :
    iIndepFun (fun i (η : E p) => η i) (prior p a) := by
  letI := probability p ha
  letI := law_probability ha
  apply (iIndepFun_iff_map_fun_eq_pi_map (by fun_prop)).2
  rw [prior_eq p ha, Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.pi (fun _ : Fin p => CosinePrior.law a)).map id = _
  rw [Measure.map_id]
  congr 1
  funext i
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval (fun _ : Fin p => CosinePrior.law a) i).map_eq.symm

private theorem coordinate_mgf (ha : 0 < a) (i : Fin p) :
    HasSubgaussianMGF (fun η : E p => η i) ⟨a^2, sq_nonneg _⟩ (prior p a) := by
  letI := probability p ha
  have hb : ∀ᵐ η ∂prior p a, η i ∈ Icc (-a) a := by
    filter_upwards [CosineLocation.ae_cube p ha] with η hη
    exact abs_le.mp (hη i)
  have hi : Integrable (fun η => η) (prior p a) :=
    (CosineLocation.memLp p ha).integrable (by norm_num)
  have hz := (EuclideanSpace.proj i).integral_comp_comm hi
  change (∫ η, η i ∂prior p a) = (∫ η, η ∂prior p a) i at hz
  rw [CosineLocation.centered p ha] at hz
  have he : (‖a - -a‖₊ / 2)^2 = (⟨a^2, sq_nonneg _⟩ : ℝ≥0) := by
    apply NNReal.eq
    change (‖a - -a‖ / (2:ℝ))^2 = a^2
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a - -a)]
    ring
  rw [← he]
  exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (by fun_prop) hb hz

/-- Bounded, centered independent cosine coefficients give a pointwise moment
bound even though the trigonometric basis functions overlap. -/
theorem perturbed_mem_psi (j : Fin p ↪ (Fin 1 → ℕ)) (ha : 0 < a)
    {S : Set (RegressionFunction (uniform 1))} (hB : 0 < B) (hb : p * a^2 ≤ (B/4)^2)
    {θ : E p} (hθ : (features j).regression θ ∈ S) :
    perturbed (features j) ha θ ∈ psiClass S B := by
  refine ⟨hθ, fun x => ?_⟩
  letI := probability p ha
  let v := (features j).v x
  change HasPsiTwoBound (fun η : E p => ⟪v, θ + η⟫ - ⟪v, θ⟫) B (prior p a)
  let f (i : Fin p) (η : E p) := v i * η i
  let c (i : Fin p) : ℝ≥0 := ⟨(v i)^2 * a^2, by positivity⟩
  have hi : iIndepFun f (prior p a) :=
    (indep_coordinates p ha).comp (fun i z => v i * z) (by fun_prop)
  have hf (i : Fin p) : HasSubgaussianMGF (f i) (c i) (prior p a) :=
    (coordinate_mgf ha i).const_mul (v i)
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hi (s := Finset.univ) (fun i _ => hf i)
  refine HasPsiTwoBound.of_subgaussian hB (hs.congr ?_) ?_
  · filter_upwards with η
    rw [inner_add_right, add_sub_cancel_left, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct]
    simp [f, mul_comm]
  · rw [NNReal.coe_sum]
    have hc : ∑ i, (c i : ℝ) ≤ ∑ _ : Fin p, 2 * a^2 := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      change (tensor (j i) x)^2 ≤ 2
      simp only [tensor, Fin.prod_univ_one, mode, wave, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      have hc' (t : ℝ) : 2 * Real.cos t ^ 2 ≤ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
      exact hc' _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    linarith

end RandomCurve
end FormalDP
end
