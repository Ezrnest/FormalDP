import FormalDP.Papers.FederatedVanTrees.Allocation.TargetTrace
import FormalDP.Papers.FederatedVanTrees.Allocation.ScalarFunctional

/-!
# Balanced target-coordinate coverage

A target-relevant client only spends information on its intersection
with the target. The algebra also applies to the bounded sign model with
a one-sided raw information bound.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise ENNReal
namespace FormalDP
variable {Θ ι : Type*} [MeasurableSpace Θ] {p : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => Θ → ι → Matrix (Fin p) (Fin p) ℝ

open scoped RealInnerProductSpace
variable (T : Finset (Fin p))

/-- Orthogonal projection onto a subset of the coordinates. -/
def coordinateMask : Mat := Matrix.diagonal (fun j => if j ∈ T then 1 else 0)

theorem coordinateMask_bounds : (coordinateMask T).PosSemidef ∧
    (1 - coordinateMask T).PosSemidef := by
  constructor
  · exact Matrix.PosSemidef.diagonal fun j => by
      change 0 ≤ (if j ∈ T then (1 : ℝ) else 0)
      split <;> norm_num
  · rw [coordinateMask, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro j
    change 0 ≤ 1 - (if j ∈ T then (1 : ℝ) else 0)
    split <;> norm_num

theorem coordinateMask_trace : (coordinateMask T).trace = T.card := by
  simp [coordinateMask, Matrix.trace_diagonal]

theorem coordinateMask_mul (S : Finset (Fin p)) :
    coordinateMask T * coordinateMask S = coordinateMask (T ∩ S) := by
  rw [coordinateMask, coordinateMask, coordinateMask, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j ∈ T <;> simp [h]

/-- Restrict to target coordinates in increasing order. -/
def coordinateRestriction : E p →L[ℝ] E T.card where
  toFun x := WithLp.toLp 2 fun i => x (T.orderEmbOfFin rfl i)
  map_add' := by intro x y; ext i; rfl
  map_smul' := by intro a x; ext i; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 _ (T.orderEmbOfFin rfl i))

theorem coordinateRestriction_matrix (i : Fin T.card) (j : Fin p) :
    rectangularOperatorMatrix (coordinateRestriction T) i j =
      if T.orderEmbOfFin rfl i = j then 1 else 0 := by
  rw [rectangularOperatorMatrix_apply, real_inner_comm, EuclideanSpace.inner_basisFun_real]
  simp [coordinateRestriction, EuclideanSpace.basisFun_apply, eq_comm]

theorem coordinateRestriction_gram :
    let L := rectangularOperatorMatrix (coordinateRestriction T)
    Lᵀ * L = coordinateMask T := by
  intro L
  ext i j
  simp only [L, Matrix.mul_apply, Matrix.transpose_apply, coordinateRestriction_matrix]
  by_cases h : i ∈ T
  · obtain ⟨k, rfl⟩ : ∃ k, T.orderEmbOfFin rfl k = i := by
      change i ∈ Set.range (T.orderEmbOfFin rfl)
      rwa [Finset.range_orderEmbOfFin]
    rw [Finset.sum_eq_single k]
    · simp [coordinateMask, Matrix.diagonal_apply, h]
    · intro l _ hl
      simp [(T.orderEmbOfFin rfl).injective.ne hl]
    · simp
  · have hn (k : Fin T.card) : T.orderEmbOfFin rfl k ≠ i := fun he =>
      h (he ▸ T.orderEmbOfFin_mem rfl k)
    simp [hn, coordinateMask, Matrix.diagonal_apply, h]

variable [Fintype ι] (S : ι → Finset (Fin p)) {count r : ℕ}

/-- Double-count only incidences involving target coordinates. -/
theorem target_incidence_sum
    (hq : ∀ j ∈ T, (Finset.univ.filter fun i => j ∈ S i).card = count) :
    ∑ i, ((T ∩ S i).card : ℝ) = (T.card : ℝ) * count := by
  calc
    _ = ∑ i, ∑ j ∈ T, if j ∈ S i then (1 : ℝ) else 0 := by
      simp only [Finset.sum_boole, Finset.filter_mem_eq_inter]
    _ = ∑ _j ∈ T, (count : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_boole, hq j hj]
    _ = _ := by simp

namespace AllocationData
variable (D : AllocationData Θ ι p)

/-- A trace bound for arbitrary target incidences. Each client pays
only for the smaller of its whitened budget and the dimension of the
part of its subspace intersecting the target. -/
theorem target_coverage (hp : D.J₀.PosDef) {j₀ b : ℝ} (hj : 0 < j₀)
    (hprior : (j₀ • (1 : Mat) - D.J₀).PosSemidef)
    (hT : T.Nonempty) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hb : 0 ≤ b)
    (hcap : ∑ i, c i * min ((T ∩ S i).card : ℝ) (D.budget i) ≤ (T.card : ℝ) * b)
    (hraw : ∀ᵐ θ ∂D.prior, ∀ i, (c i • coordinateMask (S i) - D.J θ i).PosSemidef) :
    let L := rectangularOperatorMatrix (coordinateRestriction T)
    ENNReal.ofReal ((T.card : ℝ) / (j₀ + b)) ≤
      ⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B) := by
  intro L
  apply D.projected_trace hp L (coordinateMask T) (coordinateRestriction_gram T)
    (coordinateMask_bounds T).2 (coordinateMask_trace T)
    (by exact_mod_cast Finset.card_pos.mpr hT) hprior (by positivity) _ hcap
  filter_upwards [hraw] with θ hθ i
  rcases le_total ((T ∩ S i).card : ℝ) (D.budget i) with h | h
  · left
    have hu := trace_mul_mono_right (coordinateMask_bounds T).1 (hθ i)
    rw [Matrix.mul_smul, coordinateMask_mul, Matrix.trace_smul, smul_eq_mul, coordinateMask_trace] at hu
    rwa [min_eq_left h]
  · right
    refine ⟨c i, hc i, ?_, by rw [min_eq_right h]⟩
    have hu := ((coordinateMask_bounds (S i)).2.smul (hc i)).add (hθ i)
    rwa [smul_sub, sub_add_sub_cancel] at hu

/-- The target-coverage bound with one-sided raw information and budget
constraints. Only an almost sure bound on the model is needed. -/
theorem balanced_coverage (hp : D.J₀.PosDef) {j₀ c t : ℝ}
    (hj : 0 < j₀) (hprior : (j₀ • (1 : Mat) - D.J₀).PosSemidef)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hbudget : ∀ i, D.budget i ≤ t)
    (hT : T.Nonempty) (hr : 0 < r)
    (hw : ∀ i, (T ∩ S i).Nonempty → (T ∩ S i).card = r)
    (hq : ∀ j ∈ T, (Finset.univ.filter fun i => j ∈ S i).card = count)
    (hraw : ∀ᵐ θ ∂D.prior, ∀ i, (c • coordinateMask (S i) - D.J θ i).PosSemidef) :
    let L := rectangularOperatorMatrix (coordinateRestriction T)
    ENNReal.ofReal ((T.card : ℝ) / (j₀ + c * count * min 1 (t / r))) ≤
      ⨅ B, ⨅ _ : IsFeasibleAllocation D.psd D.n D.ρ B,
        ENNReal.ofReal (Matrix.trace (L * (allocationInformation D.prior D.J₀ D.J B)⁻¹ * Lᵀ)) := by
  intro L
  let e (i : ι) := c * (T ∩ S i).card * min 1 (t / r)
  have he : ∑ i, e i = (T.card : ℝ) * (c * count * min 1 (t / r)) := by
    simp only [e, ← Finset.sum_mul, ← Finset.mul_sum, target_incidence_sum T S hq]
    ring
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine D.target_coverage T S hp hj hprior hT (fun _ => c) (fun _ => hc)
    (by positivity) ?_ hraw
  rw [← he]
  apply Finset.sum_le_sum
  intro i _
  unfold e
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rcases (T ∩ S i).eq_empty_or_nonempty with h₀ | h₀
  · simp [h₀]
  rw [hw i h₀, mul_min_of_nonneg _ _ hr'.le, mul_one, mul_div_cancel₀ _ hr'.ne']
  exact min_le_min le_rfl (hbudget i)

end AllocationData

/-- The second display of III.7 with constant one half. Positivity of
the transcript term follows from dominance of the positive prior term. -/
theorem balanced_coverage_rate {j₀ σ κ n d q r : ℝ} (hj : 0 < j₀) (hσ : 0 < σ)
    (hn : 0 < n) (hd : 0 ≤ d) (hq : 0 < q) (hr : 0 < r)
    (hdom : j₀ ≤ n / σ ^ 2 * q * min 1 (κ * n / r)) :
    σ ^ 2 / 2 * max (d / (q * n)) (d * r / (q * κ * n ^ 2)) ≤
      d / (j₀ + n / σ ^ 2 * q * min 1 (κ * n / r)) := by
  let c := n / σ ^ 2 * q * min 1 (κ * n / r)
  have hc : 0 < c := hj.trans_le hdom
  have hm : 0 < min 1 (κ * n / r) := pos_of_mul_pos_right hc (by positivity : 0 ≤ n / σ ^ 2 * q)
  have hk : 0 < κ := by
    have he := (lt_div_iff₀ hr).mp (hm.trans_le (min_le_right _ _))
    exact pos_of_mul_pos_left (by simpa using he : 0 < κ * n) hn.le
  have h₁ : c ≤ n / σ ^ 2 * q := by
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have h₂ : c ≤ n / σ ^ 2 * q * (κ * n / r) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  change j₀ ≤ c at hdom
  change _ ≤ d / (j₀ + c)
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · apply le_trans _ (div_le_div_of_nonneg_left hd (by positivity)
      (show j₀ + c ≤ 2 * (n / σ ^ 2 * q) by linarith))
    exact le_of_eq (by field_simp)
  · apply le_trans _ (div_le_div_of_nonneg_left hd (by positivity)
      (show j₀ + c ≤ 2 * (n / σ ^ 2 * q * (κ * n / r)) by linarith))
    exact le_of_eq (by field_simp)


open ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace FederatedProtocol
variable {n : ι → ℕ} {ρ : ι → ℝ} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
    {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]
    [MeasurableSpace.CountableOrCountablyGenerated (E p) (PublicSeed × (ℕ → ι × Message))]
    (P : FederatedProtocol PublicSeed PrivateSeed X Message n)
    (μ : (i : ι) → Fin (n i) → Kernel (E p) (X i)) [∀ i j, IsMarkovKernel (μ i j)]
    (s : ∀ θ i j, Score (μ i j θ) p)
    (hs : ∀ i j, Measurable (fun z : E p × X i => (s z.1 i j).toFun z.2))
    (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsTranscriptZCDP ρ)

local notation "laws" => (fun θ i j => μ i j θ)
local notation "raw" => (fun θ => clientFisher (laws θ) (s θ))
local notation "G" => PublicSeed × (ℕ → ι × Message)
include hs hρ hP

variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (K : Kernel (E p) (PublicSeed × (ℕ → ι × Message))) [IsMarkovKernel K]
    (t : ∀ θ, Score (K θ) p)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))

/-- `cor:balanced-target-coordinate-coverage` (III.7) under full-transcript zCDP. -/
theorem balancedTarget {ν : Measure G} [SFinite ν]
    (hi : ∀ i, Integrable (fun θ => ‖fisherInformation
      (independentScore (laws θ i) (s θ i))‖) πq)
    (ht : ∀ᵐ θ ∂πq, P.IsIndependentTranscriptScore (laws θ) (s θ) (t θ))
    (hm : Measurable (fun z : E p × G => (t z.1).toFun z.2))
    (f : E p → G → ℝ≥0) (hf : Measurable (fun z : E p × G => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport q, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(t θ).toFun y, b⟫) θ b)
    (hJπ : (Jπ).PosDef) {j₀ σ ρ₀ : ℝ} {n₀ : ℕ} (hj : 0 < j₀) (hσ : 0 < σ)
    (hprior : (j₀ • (1 : Mat) - Jπ).PosSemidef)
    (hsize : ∀ i, n i = n₀) (hcost : ∀ i, ρ i = ρ₀) (hρ₀ : 0 ≤ ρ₀)
    (hsub : T.Nonempty) (hr : 0 < r)
    (hwidth : ∀ i, (T ∩ S i).Nonempty → (T ∩ S i).card = r)
    (hcount : ∀ j ∈ T, (Finset.univ.filter fun i => j ∈ S i).card = count)
    (hraw : ∀ᵐ θ ∂πq, ∀ i, raw θ i = ((n₀ : ℝ) / σ ^ 2) • coordinateMask (S i))
    (U : G → E T.card) (hU : Measurable U) :
    ENNReal.ofReal ((T.card : ℝ) /
      (j₀ + (n₀ : ℝ) / σ ^ 2 * count * min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r))) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖U y - coordinateRestriction T θ‖^2) ∂K θ ∂πq := by
  let D := allocationProblem μ s q hc hI hs hρ hi
  let R := coordinateRestriction T
  have he : fderiv ℝ R = fun _ => R := funext fun _ => R.hasFDerivAt.fderiv
  have hd' : Integrable (fderiv ℝ R) πq := by rw [he]; exact integrable_const _
  have hv := P.functionalVanTrees μ s hs hρ hP q hc hI K t hi ht hm f hf hl hd hJπ R
    (fun _ _ => R.differentiableAt) R.continuous.measurable hd' U hU
  simp only [he, integral_const, probReal_univ, one_smul] at hv
  apply le_trans _ hv
  have ht : 0 ≤ Real.exp (2 * ρ₀) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  apply D.balanced_coverage T S hJπ hj hprior (by positivity)
    (mul_nonneg ht (Nat.cast_nonneg _)) _ hsub hr hwidth hcount
  · filter_upwards [hraw] with θ hθ i
    change (((n₀ : ℝ) / σ ^ 2) • coordinateMask (S i) - raw θ i).PosSemidef
    dsimp only
    rw [hθ, sub_self]
    exact Matrix.PosSemidef.zero
  · intro i
    exact le_of_eq (by simp [D, AllocationData.budget, allocationProblem, hsize, hcost])

end FederatedProtocol
end FormalDP
end
