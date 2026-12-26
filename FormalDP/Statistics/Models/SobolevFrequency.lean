import FormalDP.Statistics.Models.Sobolev

/-!
# Sobolev ellipsoids defined by maximum frequency

Section IV.8 does not specify a norm on the Sobolev space. We compare
the maximum-frequency and Euclidean-frequency conventions at the same
period and radius. The former admits a resolution bound uniform in the
dimension. The comparison with the latter displays the radius change.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace Sobolev
open TrigonometricSystem
variable {d q p : ℕ} {α R : ℝ}

/-- Squared Fourier weight with the ℓ∞ norm on frequency vectors. -/
def maxFrequencyWeight (q : ℕ) (α : ℝ) (k : Fin d → ℤ) : ℝ :=
  (1 + ‖fun i => (k i : ℝ) / q‖^2)^α

private theorem maxFrequency_sq (f : Fin d → ℝ) : ‖f‖^2 ≤ ∑ i, (f i)^2 := by
  have hs : 0 ≤ ∑ i, (f i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖f‖ ≤ √(∑ i, (f i)^2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hs)

theorem maxFrequencyWeight_le (q : ℕ) (hα : 0 ≤ α) (k : Fin d → ℤ) :
    maxFrequencyWeight q α k ≤ weight q α k :=
  Real.rpow_le_rpow (by positivity)
    (add_le_add_right (maxFrequency_sq (fun i => (k i : ℝ) / q)) _) hα

theorem weight_le_maxFrequencyWeight (hd : 0 < d) (q : ℕ) (hα : 0 ≤ α) (k : Fin d → ℤ) :
    weight q α k ≤ (d : ℝ)^α * maxFrequencyWeight q α k := by
  let f := fun i => (k i : ℝ) / q
  have hm : ∑ i, (f i)^2 ≤ d * ‖f‖^2 := by
    have hh (i : Fin d) : (f i)^2 ≤ ‖f‖^2 := by
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm f i) 2
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  unfold weight maxFrequencyWeight
  rw [← Real.mul_rpow (by positivity) (by positivity), mul_add, mul_one]
  exact Real.rpow_le_rpow (by positivity) (add_le_add (by exact_mod_cast hd) hm) hα

/-- Finite Fourier polynomials with an arbitrary weight. Here
`weightedPolynomials q (weight q α) R` unfolds to `polynomials d q α R`. -/
def weightedPolynomials (q : ℕ) (W : (Fin d → ℤ) → ℝ) (R : ℝ) :
    Set (Lp ℝ 2 (uniform d)) :=
  {g | ∃ (m : ℕ) (k : Fin m ↪ (Fin d → ℤ)) (θ : E m) (f : RegressionFunction (uniform d)),
    (∑ r, W (k r) * (θ r)^2) ≤ R^2 ∧
    (∀ x, f.eval x = ∑ r, θ r * ∏ i, basis q (k r i) (x i)) ∧ g = f.toLp}

theorem weightedPolynomials_mono {V W : (Fin d → ℤ) → ℝ} {a S : ℝ}
    (ha : 0 ≤ a) (h : ∀ k, V k ≤ a * W k) (hR : a * R^2 ≤ S^2) :
    weightedPolynomials q W R ⊆ weightedPolynomials q V S := by
  rintro g ⟨m,k,θ,f,hθ,hf,hg⟩
  refine ⟨m,k,θ,f,?_,hf,hg⟩
  calc
    _ ≤ ∑ i, a * W (k i) * (θ i)^2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)
    _ = a * (∑ i, W (k i) * (θ i)^2) := by simp only [mul_assoc, Finset.mul_sum]
    _ ≤ S^2 := (mul_le_mul_of_nonneg_left hθ ha).trans hR

/-- The same real tensor basis and closure as in `ball`, with maximum frequency. -/
def maxFrequencyBall (d q : ℕ) (α R : ℝ) : Set (RegressionFunction (uniform d)) :=
  {f | (d / (2 : ℝ) < α → Continuous f.eval) ∧
    f.toLp ∈ closure (weightedPolynomials q (maxFrequencyWeight q α) R)}

theorem ball_subset_maxFrequencyBall (d q : ℕ) (hα : 0 ≤ α) (R : ℝ) :
    ball d q α R ⊆ maxFrequencyBall d q α R := by
  intro f hf
  refine ⟨hf.1, closure_mono (weightedPolynomials_mono (W := weight q α) (R := R)
    zero_le_one (fun k => ?_) (by simp)) hf.2⟩
  simpa only [one_mul] using maxFrequencyWeight_le q hα k

theorem maxFrequencyBall_subset_ball (hd : 0 < d) (q : ℕ) (hα : 0 ≤ α) (R : ℝ) :
    maxFrequencyBall d q α R ⊆ ball d q α ((d : ℝ)^(α/2) * R) := by
  intro f hf
  refine ⟨hf.1, closure_mono (weightedPolynomials_mono (R := R) (S := (d : ℝ)^(α/2) * R)
    (by positivity) (weight_le_maxFrequencyWeight hd q hα) ?_) hf.2⟩
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem maxFrequencyBall_one (q : ℕ) (hα : 0 ≤ α) (R : ℝ) :
    maxFrequencyBall 1 q α R = ball 1 q α R := by
  refine Set.Subset.antisymm ?_ (ball_subset_maxFrequencyBall _ _ hα R)
  simpa using maxFrequencyBall_subset_ball Nat.one_pos q hα R
/-- Only the largest coordinate frequency enters this estimate. -/
theorem maxFrequencyWeight_indices (hq : 0 < q) (hp : 0 < p) (hα : 0 ≤ α)
    (j : Fin p ↪ (Fin d → ℕ)) (r : Fin p)
    (hj : ∀ i, (j r i : ℝ) + 1 ≤ 2 * p ^ (1 / (d : ℝ))) :
    maxFrequencyWeight q α (indices hq j r) ≤ (5 : ℝ)^α * p^(2*α/(d : ℝ)) := by
  let x := (p : ℝ) ^ (1 / (d : ℝ))
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hp) (by positivity)
  have he : ‖fun i => (indices hq j r i : ℝ) / q‖ ≤ 2 * x := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs, show indices hq j r i = (q : ℤ) * ((j r i : ℤ) + 1) from rfl]
    push_cast
    rw [mul_div_cancel_left₀ _ (by positivity : (q : ℝ) ≠ 0), abs_of_nonneg (by positivity)]
    exact hj i
  have hb : 1 + ‖fun i => (indices hq j r i : ℝ) / q‖^2 ≤ 5 * x^2 := by
    nlinarith [one_le_pow₀ (n := 2) hx, pow_le_pow_left₀ (norm_nonneg _) he 2]
  refine (Real.rpow_le_rpow (by positivity) hb hα).trans_eq ?_
  unfold x
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring

/-- The factor 5^α is independent of the dimension, period and resolution. -/
theorem maxFrequency_blocks (hd : 0 < d) (hq : 0 < q) (hα : 0 ≤ α) (R : ℝ) :
    HasSpectralBlocks (maxFrequencyBall d q α R) (2 * α / d) (R^2 / (5 : ℝ)^α) := by
  intro p hp
  obtain ⟨j,hj⟩ := frequencies hd hp
  refine ⟨features j, fun θ hθ => ⟨fun _ => ?_,subset_closure ?_⟩⟩
  · exact (vectors_continuous j).inner continuous_const
  refine ⟨p, indices hq j, θ, (features j).regression θ, ?_, ?_, rfl⟩
  · have hs : ∑ r, (θ r)^2 = ‖θ‖^2 := by simp [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ r, ((5 : ℝ)^α * p^(2 * α / (d : ℝ))) * (θ r)^2 :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_right (maxFrequencyWeight_indices hq hp hα j r (hj r)) (sq_nonneg _)
      _ = ((5 : ℝ)^α * p^(2 * α / (d : ℝ))) * ‖θ‖^2 := by rw [← Finset.mul_sum, hs]
      _ ≤ R^2 := by
        rw [div_div] at hθ
        exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hθ)
  · intro x
    change ⟪vectors j x, θ⟫ = _
    simp_rw [basis_indices hq j]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rfl

end Sobolev
end FormalDP
end
