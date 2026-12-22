import FormalDP.Papers.FederatedVanTrees.Design.ScalarMessages
import FormalDP.Statistics.Models.SignExperiment

/-!
# Rank-one binary regression

The design is public. Unit length is unnecessary once the maximal
one-norm controls all the success probabilities. The readout applies
the inverse weighted design and then the requested linear map.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate Directional
namespace RankOne

def maxLength {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → E p) :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ∑ j, |u i j|

variable {p d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (u : ι → E p) (n : ι → ℕ) {ρ : ι → ℝ} {a C : ℝ}
    (ha : 0 < a) (hu : a * maxLength u ≤ 1/2)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

include ha hu in
omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem inner_bound (θ : E p) (hθ : θ ∈ cube p a) (i : ι) :
    |⟪u i, θ⟫| ≤ 1/2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hu)
  calc
    _ ≤ ∑ j, a * |u i j| := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hθ j) (abs_nonneg _)
    _ ≤ a * maxLength u := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup'
        (fun i => ∑ j, |u i j|) (Finset.mem_univ i)) ha.le

def sample : FederatedSample (cube p a) (fun _ => Bool) n :=
  fun i _ => SignExperiment.experiment (u i) (fun θ hθ => inner_bound u ha hu θ hθ i)

omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem info (θ : E p) (hθ : θ ∈ cube p a) (i : ι) :
    (((4/3 : ℝ) * n i) • directionMatrix (u i) - (sample u n ha hu).info θ i).PosSemidef := by
  have he := (SignExperiment.information_bounds (inner_bound u ha hu θ hθ i)).2
  rw [FederatedSample.info_eq_sum]
  simp only [sample, SignExperiment.fisher _ _ θ hθ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← sub_smul]
  apply (directionMatrix_posSemidef _).smul
  rw [mul_comm (4/3 : ℝ)]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

theorem moments {x : ℝ} (hx : |x| ≤ 1/2) :
    MeanVariance (SignExperiment.law x) SignExperiment.value x 1 := by
  refine ⟨MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_,
    SignExperiment.mean hx, ?_⟩
  · exact Filter.Eventually.of_forall fun b => (SignExperiment.abs_value b).le
  · rw [variance_eq_integral (measurable_of_countable _).aemeasurable, SignExperiment.mean hx,
      SignExperiment.variance hx]
    exact sub_le_self _ (sq_nonneg _)

omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem inverse_design (w : ι → ℝ) (h : (design u w).PosDef) :
    design (fun i => op (design u w)⁻¹ (u i)) w = (design u w)⁻¹ := by
  let H := design u w
  letI := h.isUnit.invertible
  have he : rectangularOperatorMatrix (op H⁻¹) = H⁻¹ := op_matrix _
  rw [← design_map, he, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    show (H⁻¹)ᴴ = H⁻¹ from h.inv.isHermitian.eq]
  rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]

omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem unbiased (w : ι → ℝ) (h : (design u w).PosDef) (L : E p →L[ℝ] E d) (θ : E p) :
    combine (fun i => L (op (design u w)⁻¹ (u i))) w (fun i => ⟪u i,θ⟫) = L θ := by
  have he := congrArg L (op_inverse h θ)
  rw [op_design] at he
  simpa only [combine, map_sum, map_smul] using he


def weights (n : ι → ℕ) (ρ : ι → ℝ) (i : ι) := weight 2 (n i) (ρ i)

def records (θ : E p) (i : ι) : Measure (Dataset Bool (n i)) :=
  iidLaw (SignExperiment.law ⟪u i,θ⟫) (n i)

include ha hu hρ in
/-- IV.6 upper bound witnessed by one scalar from each client. It holds
for any positive definite weighted design, even below the matching regime. -/
theorem linear_achieves (hH : (design u (weights n ρ)).PosDef) (L : E p →L[ℝ] E d) :
    let R := rectangularOperatorMatrix L
    let H := design u (weights n ρ)
    OneRound.Achieves (X := fun _ => Bool) (E 1) n ρ (cube p a) (records u n) L
      (ENNReal.ofReal (Matrix.trace (R * H⁻¹ * Rᵀ))) := by
  let w := weights n ρ
  let H := design u w
  have hh : H.PosDef := hH
  let v := fun i => L (op H⁻¹ (u i))
  have hu' := Directional.scalar_achieves SignExperiment.value (by norm_num : (0 : ℝ) ≤ 2)
    (fun x y => by cases x <;> cases y <;> norm_num [SignExperiment.value])
    (by norm_num : (2 : ℝ)^2 = 2 * 2) n hρ (cube p a)
    (fun θ i => SignExperiment.law ⟪u i,θ⟫) L (fun θ i => ⟪u i,θ⟫)
    (fun θ hθ i => moments (inner_bound u ha hu θ hθ i)) v id measurable_id
    zero_le_one (by
      intro θ _ y
      erw [one_mul, show combine v _ _ = L θ from unbiased u w hh L θ]
      exact le_rfl)
  have he : design v w = rectangularOperatorMatrix L * H⁻¹ * (rectangularOperatorMatrix L)ᵀ := by
    exact (design_map L (fun i => op H⁻¹ (u i)) w).symm.trans
      (by rw [inverse_design u w hh])
  erw [one_mul, he] at hu'
  exact hu'

include ha hu hρ in
theorem parameter_achieves (hH : (design u (weights n ρ)).PosDef) :
    let H := design u (weights n ρ)
    OneRound.Achieves (X := fun _ => Bool) (E 1) n ρ (cube p a) (records u n) id
      (ENNReal.ofReal H⁻¹.trace) := by
  have h := linear_achieves u n ha hu hρ hH (ContinuousLinearMap.id ℝ (E p))
  dsimp only at h
  rw [rectangularOperatorMatrix_id, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
  exact h

include ha in
omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem design_posDef
    (hH : (design u (weights n ρ) - (a^2)⁻¹ • (1 : Mat)).PosSemidef) :
    (design u (weights n ρ)).PosDef := by
  have h := (Matrix.PosDef.one (n := Fin p) (R := ℝ)).smul
    (show 0 < (a^2)⁻¹ by positivity)
  simpa only [add_sub_cancel] using h.add_posSemidef hH

include ha hu hρ hC in
/-- IV.6, `prop:app-rank-one-binary-regression`, lower bound for any linear target. -/
theorem linear_lower (hH : (design u (weights n ρ) - (a^2)⁻¹ • (1 : Mat)).PosSemidef)
    (L : E p →L[ℝ] E d) :
    let R := rectangularOperatorMatrix L
    let H := design u (weights n ρ)
    let R₀ := federatedMinimaxRisk (X := fun _ => Bool) n ρ (cube p a) (records u n) L
    ENNReal.ofReal (Matrix.trace (R * H⁻¹ * Rᵀ) / (Real.pi^2 + 4 * factor C)) ≤ R₀ := by
  let H := design u (weights n ρ)
  have hh : H.PosDef := design_posDef u n ha hH
  have hp : (Real.pi^2 • H - information a • (1 : Mat)).PosSemidef := by
    simpa only [smul_sub, smul_smul, information, div_eq_mul_inv] using hH.smul (sq_nonneg Real.pi)
  have hl := Directional.lower (sample u n ha hu) u ha (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 4/3) (by positivity : 0 < Real.pi^2)
    hρ hC (Set.Subset.refl _) L (info u n ha hu) hh hp
  dsimp only at hl
  rw [show (4/3 : ℝ) * (factor C * (1 + 2)) = 4 * factor C by ring] at hl
  exact hl

include ha hu hρ hC in
/-- IV.6 lower bound for estimation of the parameter itself. -/
theorem parameter_lower (hH : (design u (weights n ρ) - (a^2)⁻¹ • (1 : Mat)).PosSemidef) :
    let H := design u (weights n ρ)
    let R₀ := federatedMinimaxRisk (X := fun _ => Bool) n ρ (cube p a) (records u n) id
    ENNReal.ofReal (H⁻¹.trace / (Real.pi^2 + 4 * factor C)) ≤ R₀ := by
  have h := linear_lower u n ha hu hρ hC hH (ContinuousLinearMap.id ℝ (E p))
  dsimp only at h
  rw [rectangularOperatorMatrix_id, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
  exact h

include ha hu hρ hC in
/-- IV.6, `prop:app-rank-one-binary-regression`, for every rectangular
linear target, including singular and zero targets. -/
theorem linear (hH : (design u (weights n ρ) - (a^2)⁻¹ • (1 : Mat)).PosSemidef)
    (L : E p →L[ℝ] E d) :
    let R := rectangularOperatorMatrix L
    let H := design u (weights n ρ)
    let R₀ := federatedMinimaxRisk (X := fun _ => Bool) n ρ (cube p a) (records u n) L
    ENNReal.ofReal (Matrix.trace (R * H⁻¹ * Rᵀ) / (Real.pi^2 + 4 * factor C)) ≤ R₀ ∧
      R₀ ≤ ENNReal.ofReal (Matrix.trace (R * H⁻¹ * Rᵀ)) := by
  exact ⟨linear_lower u n ha hu hρ hC hH L,
    (linear_achieves u n ha hu hρ (design_posDef u n ha hH) L).minimax_le⟩

include ha hu hρ hC in
/-- IV.6 for estimation of the parameter itself. -/
theorem parameter (hH : (design u (weights n ρ) - (a^2)⁻¹ • (1 : Mat)).PosSemidef) :
    let H := design u (weights n ρ)
    let R₀ := federatedMinimaxRisk (X := fun _ => Bool) n ρ (cube p a) (records u n) id
    ENNReal.ofReal (H⁻¹.trace / (Real.pi^2 + 4 * factor C)) ≤ R₀ ∧
      R₀ ≤ ENNReal.ofReal H⁻¹.trace := by
  have h := linear u n ha hu hρ hC hH (ContinuousLinearMap.id ℝ (E p))
  dsimp only at h
  rw [rectangularOperatorMatrix_id, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
  exact h

end RankOne
end FormalDP
end
