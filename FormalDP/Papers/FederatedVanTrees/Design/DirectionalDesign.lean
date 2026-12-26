import FormalDP.Papers.FederatedVanTrees.Design.InformationEnvelope
import FormalDP.Statistics.Models.BinaryExperiment

/-!
# Privacy weights and directional experiments

Both sign regression and pairwise comparisons have a rank-one raw
information envelope. The precision parameter b is 2 in the first
model and 1 in the second.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate
namespace Directional
variable {p d : ℕ} {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

/-- Inverse variance of a client with noise variance b/(ρ n²). -/
def weight (b : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  if 0 < n ∧ 0 < ρ then (1 / (n : ℝ) + b / (ρ * n^2))⁻¹ else 0

theorem weight_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) (ρ : ℝ) : 0 ≤ weight b n ρ := by
  unfold weight
  split
  · rename_i h
    obtain ⟨_,_⟩ := h
    positivity
  · exact le_rfl

theorem weight_comparison {b ρ C : ℝ} (hb : 0 ≤ b) (n : ℕ) (hρ : 0 ≤ ρ) (hC : ρ ≤ C) :
    n * min 1 ((Real.exp (2 * ρ) - 1) * (n : ℝ)) ≤
      factor C * (1 + b) * weight b n ρ := by
  have hf := factor_pos C
  have hu := client_bound zero_lt_one (Nat.cast_nonneg n) hρ hC
  simp only [precision, div_one, one_pow, mul_one] at hu
  refine hu.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hf.le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weight]
  rcases hρ.eq_or_lt with he | hp
  · simp [← he, weight]
  rw [weight, ite_eq_left ⟨hn,hp⟩, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add]
  apply add_le_add
  · calc
      _ ≤ n * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = 1 := by field_simp
  · calc
      _ ≤ ρ * (n : ℝ)^2 * (b / (ρ * n^2)) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = b := by field_simp

def design (u : ι → E p) (w : ι → ℝ) : Mat := ∑ i, w i • directionMatrix (u i)

def op (H : Mat) : E p →L[ℝ] E p := (operatorMatrix p).symm H

theorem op_matrix (H : Mat) : operatorMatrix p (op H) = H := (operatorMatrix p).apply_symm_apply _

theorem op_inverse {H : Mat} (hH : H.PosDef) (x : E p) : op H⁻¹ (op H x) = x := by
  letI := hH.isUnit.invertible
  have he : (op H⁻¹).comp (op H) = ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [operatorMatrix_comp, op_matrix, op_matrix]
    rw [Matrix.inv_mul_of_invertible]
    exact (LinearMap.toMatrix_id _).symm
  exact congrArg (fun T : E p →L[ℝ] E p => T x) he

theorem op_design (u : ι → E p) (w : ι → ℝ) (x : E p) :
    op (design u w) x = ∑ i, (w i * ⟪u i,x⟫) • u i := by
  have hd (v : E p) : op (directionMatrix v) x = ⟪v,x⟫ • v := by
    apply WithLp.ofLp_injective
    rw [← operatorMatrix_mulVec, op_matrix, directionMatrix, Matrix.vecMulVec_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    funext j
    exact mul_comm _ _
  simp only [design, op, map_sum, map_smul, sum_apply,
    smul_apply, ← smul_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z => w i • z) (hd (u i))

theorem design_inner (u : ι → E p) (w : ι → ℝ) (x : E p) :
    ⟪x, op (design u w) x⟫ = ∑ i, w i * ⟪u i,x⟫^2 := by
  simp only [op_design, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm x]; ring

theorem direction_map (L : E p →L[ℝ] E d) (v : E p) :
    rectangularOperatorMatrix L * directionMatrix v * (rectangularOperatorMatrix L)ᵀ =
      directionMatrix (L v) := by
  rw [directionMatrix, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose, rectangularOperatorMatrix_mulVec]
  rfl

theorem design_map (L : E p →L[ℝ] E d) (u : ι → E p) (w : ι → ℝ) :
    rectangularOperatorMatrix L * design u w * (rectangularOperatorMatrix L)ᵀ =
      design (fun i => L (u i)) w := by
  simp only [design, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, direction_map]

theorem design_trace (u : ι → E p) (w : ι → ℝ) :
    (design u w).trace = ∑ i, w i * ‖u i‖^2 := by
  simp only [design, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, directionMatrix_trace]


variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {U : Set (E p)} (F : FederatedSample U X n)

/-- Directional lower bound under a prior comparison. The directions
can have arbitrary lengths, including zero, and need not be distinct. -/
theorem lower (u : ι → E p) {a b c C r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 < r) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
    (hs : cube p a ⊆ U) (L : E p →L[ℝ] E d)
    (hj : ∀ θ ∈ cube p a, ∀ i, ((c * n i) • directionMatrix (u i) - F.info θ i).PosSemidef)
    (hH : (design u (fun i => weight b (n i) (ρ i))).PosDef)
    (hπ : (r • design u (fun i => weight b (n i) (ρ i)) - information a • (1 : Mat)).PosSemidef) :
    let R := rectangularOperatorMatrix L
    let H := design u (fun i => weight b (n i) (ρ i))
    ENNReal.ofReal (Matrix.trace (R * H⁻¹ * Rᵀ) / (r + c * (factor C * (1 + b)))) ≤
      federatedMinimaxRisk n ρ U F.law L := by
  let k := c * (factor C * (1 + b))
  have hk := factor_pos C
  have hi := fun i => F.integrable_info_of_bound ha i _ (fun θ hθ => hj θ hθ i)
  apply F.envelope_minimax ha hρ hi hs L
    (fun i => (k * weight b (n i) (ρ i)) • directionMatrix (u i)) _ hH (by positivity)
  · change ((r + k) • design u (fun i => weight b (n i) (ρ i)) - _).PosSemidef
    rw [add_smul, show k • design u (fun i => weight b (n i) (ρ i)) =
      ∑ i, (k * weight b (n i) (ρ i)) • directionMatrix (u i) by
        simp only [design, Finset.smul_sum, smul_smul], add_sub_add_right_eq_sub]
    exact hπ
  intro θ hθ i
  let t := min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ))
  have ht : 0 ≤ t := le_min zero_le_one (mul_nonneg
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (hρ i)))) (Nat.cast_nonneg _))
  have hm : t * (c * n i) ≤ k * weight b (n i) (ρ i) := by
    calc
      _ = c * (n i * t) := by ring
      _ ≤ c * (factor C * (1 + b) * weight b (n i) (ρ i)) :=
        mul_le_mul_of_nonneg_left (weight_comparison hb _ (hρ i) (hC i)) hc
      _ = _ := by unfold k; ring
  have hu := ((directionMatrix_posSemidef (u i)).smul (sub_nonneg.mpr hm)).add ((hj θ hθ i).smul ht)
  rw [sub_smul, smul_sub, smul_smul, sub_add_sub_cancel] at hu
  exact hu

end Directional
end FormalDP
end
