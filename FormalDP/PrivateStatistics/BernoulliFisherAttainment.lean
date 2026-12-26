import FormalDP.Privacy.ApproximateDP
import FormalDP.Statistics.Experiments.BernoulliOutput

/-!
# Conditional bits for private Bernoulli experiments

The independent public branch and a clipped-linear bit construct the lower
bound on Fisher information. Clipping the shifted count lets the
same one-sided additive branch cover both small and large positive defects.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace FormalDP

private def fisherBitClip (ρ s : ℝ) : ℝ := min (max (s + 4 * ρ) 0) (8 * ρ)

private theorem fisherBitClip_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) :
    0 ≤ fisherBitClip ρ s := le_min (le_max_right _ _) (by positivity)

private theorem fisherBitClip_le (ρ s : ℝ) : fisherBitClip ρ s ≤ 8 * ρ := min_le_right _ _

private theorem fisherBitClip_mono (ρ : ℝ) : Monotone (fisherBitClip ρ) := by
  intro s t hst
  exact min_le_min (max_le_max (add_le_add_left hst _) le_rfl) le_rfl

private theorem fisherBitClip_abs_sub_le (ρ s t : ℝ) :
    |fisherBitClip ρ s - fisherBitClip ρ t| ≤ |s - t| := by
  unfold fisherBitClip
  calc
    _ ≤ max |max (s + 4 * ρ) 0 - max (t + 4 * ρ) 0| |8 * ρ - 8 * ρ| :=
      abs_min_sub_min_le_max _ _ _ _
    _ ≤ |s - t| := by
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      simpa using abs_max_sub_max_le_abs (s + 4 * ρ) (t + 4 * ρ) 0

private def fisherBitSlope (ρ ε δ : ℝ) (pure : Bool) : ℝ :=
  if pure then min (ε / 8) (1 / (16 * ρ)) else min (δ / 2) (1 / (16 * ρ))

private def fisherBitBaseline (pure : Bool) : ℝ := if pure then 1 / 4 else 0

private def fisherBitProbability (ρ ε δ : ℝ) (pure : Bool) (s : ℝ) : ℝ :=
  fisherBitBaseline pure + fisherBitSlope ρ ε δ pure * fisherBitClip ρ s

private theorem fisherBitSlope_nonneg {ρ ε δ : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (pure : Bool) :
    0 ≤ fisherBitSlope ρ ε δ pure := by
  cases pure <;> simp only [fisherBitSlope, Bool.false_eq_true, if_false, if_true] <;> positivity

private theorem fisherBitSlope_le (ρ ε δ : ℝ) (pure : Bool) :
    fisherBitSlope ρ ε δ pure ≤ 1 / (16 * ρ) := by
  cases pure <;> simp only [fisherBitSlope, Bool.false_eq_true, if_false, if_true, min_le_right]

private theorem fisherBitProbability_mem {ρ ε δ : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (pure : Bool) (s : ℝ) :
    fisherBitProbability ρ ε δ pure s ∈ Icc (0 : ℝ) 1 := by
  have hclip0 := fisherBitClip_nonneg hρ.le s
  have hs0 := fisherBitSlope_nonneg hρ hε hδ pure
  have hprod : fisherBitSlope ρ ε δ pure * fisherBitClip ρ s ≤ 1 / 2 := by
    calc
      _ ≤ (1 / (16 * ρ)) * (8 * ρ) := mul_le_mul (fisherBitSlope_le _ _ _ _)
        (fisherBitClip_le _ _) hclip0 (by positivity)
      _ = _ := by field_simp; norm_num
  have hprod0 := mul_nonneg hs0 hclip0
  cases pure <;> simp only [fisherBitProbability, fisherBitBaseline, Bool.false_eq_true,
    if_false, if_true, mem_Icc] <;> constructor <;> linarith

private theorem fisherBitProbability_abs_sub_le {ρ ε δ : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (pure : Bool) (s t : ℝ) :
    |fisherBitProbability ρ ε δ pure s - fisherBitProbability ρ ε δ pure t| ≤
      fisherBitSlope ρ ε δ pure * |s - t| := by
  have hdiff : fisherBitProbability ρ ε δ pure s - fisherBitProbability ρ ε δ pure t =
      fisherBitSlope ρ ε δ pure * (fisherBitClip ρ s - fisherBitClip ρ t) := by
    unfold fisherBitProbability
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (fisherBitSlope_nonneg hρ hε hδ pure)]
  exact mul_le_mul_of_nonneg_left (fisherBitClip_abs_sub_le ρ s t)
    (fisherBitSlope_nonneg hρ hε hδ pure)

private theorem fisherBitProbability_pure_bounds {ρ ε δ : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (s : ℝ) :
    1 / 4 ≤ fisherBitProbability ρ ε δ true s ∧ fisherBitProbability ρ ε δ true s ≤ 3 / 4 := by
  have hclip0 := fisherBitClip_nonneg hρ.le s
  have hs0 := fisherBitSlope_nonneg hρ hε hδ true
  have hprod : fisherBitSlope ρ ε δ true * fisherBitClip ρ s ≤ 1 / 2 := by
    calc
      _ ≤ (1 / (16 * ρ)) * (8 * ρ) := mul_le_mul (fisherBitSlope_le _ _ _ _)
        (fisherBitClip_le _ _) hclip0 (by positivity)
      _ = _ := by field_simp; norm_num
  have hprod0 := mul_nonneg hs0 hclip0
  unfold fisherBitProbability fisherBitBaseline
  simp only [if_true]
  constructor <;> linarith

private def fisherBitBranchLaw {ρ ε δ : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (pure : Bool) (s : ℝ) : Measure (Bool × Bool) :=
  bernoulliMeasure (pure, true) (pure, false)
    ⟨fisherBitProbability ρ ε δ pure s, fisherBitProbability_mem hρ hε hδ pure s⟩

private instance fisherBitBranchLaw_isProbability {ρ ε δ : ℝ} (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (pure : Bool) (s : ℝ) :
    IsProbabilityMeasure (fisherBitBranchLaw hρ hε hδ pure s) := by
  unfold fisherBitBranchLaw
  infer_instance

private theorem fisherBit_pure_event {ρ ε δ : ℝ} (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {s t : ℝ} (hst : |s - t| ≤ 2)
    {A : Set (Bool × Bool)} (hA : MeasurableSet A) :
    (fisherBitBranchLaw hρ hε hδ true s).real A ≤
      Real.exp ε * (fisherBitBranchLaw hρ hε hδ true t).real A := by
  classical
  let u := fisherBitProbability ρ ε δ true s
  let v := fisherBitProbability ρ ε δ true t
  have hdiff : |u - v| ≤ ε / 4 := by
    have h1 := fisherBitProbability_abs_sub_le hρ hε hδ true s t
    have h2 := mul_le_mul (show fisherBitSlope ρ ε δ true ≤ ε / 8 by
      simp only [fisherBitSlope, if_true, min_le_left]) hst (abs_nonneg _) (by positivity)
    exact h1.trans (h2.trans_eq (by ring))
  have hexp := Real.add_one_le_exp ε
  have hv : 1 / 4 ≤ v ∧ v ≤ 3 / 4 := fisherBitProbability_pure_bounds hρ hε hδ t
  have huv : u ≤ Real.exp ε * v := by
    nlinarith [(abs_le.mp hdiff).2, mul_le_mul_of_nonneg_right hexp (by linarith : 0 ≤ v),
      mul_le_mul_of_nonneg_left hv.1 hε]
  have huv' : 1 - u ≤ Real.exp ε * (1 - v) := by
    nlinarith [(abs_le.mp hdiff).1,
      mul_le_mul_of_nonneg_right hexp (by linarith : 0 ≤ 1 - v),
      mul_le_mul_of_nonneg_left (show 1 / 4 ≤ 1 - v by linarith) hε]
  unfold fisherBitBranchLaw
  rw [bernoulliMeasure_real_apply _ hA, bernoulliMeasure_real_apply _ hA]
  split_ifs <;> first | exact huv | exact huv' | simp [hε]

private theorem fisherBit_additive_event {ρ ε δ : ℝ} (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {s t : ℝ} (hst : |s - t| ≤ 2)
    {A : Set (Bool × Bool)} (hA : MeasurableSet A) :
    (fisherBitBranchLaw hρ hε hδ false s).real A ≤
      (fisherBitBranchLaw hρ hε hδ false t).real A + δ := by
  classical
  let u := fisherBitProbability ρ ε δ false s
  let v := fisherBitProbability ρ ε δ false t
  have hdiff : |u - v| ≤ δ := by
    have h1 := fisherBitProbability_abs_sub_le hρ hε hδ false s t
    have h2 := mul_le_mul (show fisherBitSlope ρ ε δ false ≤ δ / 2 by
      simp only [fisherBitSlope, Bool.false_eq_true, if_false, min_le_left]) hst
      (abs_nonneg _) (by positivity)
    exact h1.trans (h2.trans_eq (by ring))
  have huv : u ≤ v + δ := by linarith [(abs_le.mp hdiff).2]
  have huv' : 1 - u ≤ 1 - v + δ := by linarith [(abs_le.mp hdiff).1]
  unfold fisherBitBranchLaw
  rw [bernoulliMeasure_real_apply _ hA, bernoulliMeasure_real_apply _ hA]
  split_ifs <;> first | exact huv | exact huv' | simpa using hδ

private def fisherBitLaw {ρ ε δ : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (s : ℝ) : Measure (Bool × Bool) :=
  (1 / 2 : ℝ≥0∞) • fisherBitBranchLaw hρ hε hδ true s +
    (1 / 2 : ℝ≥0∞) • fisherBitBranchLaw hρ hε hδ false s

private instance fisherBitLaw_isProbability {ρ ε δ : ℝ} (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (s : ℝ) : IsProbabilityMeasure (fisherBitLaw hρ hε hδ s) where
  measure_univ := by
    simp only [fisherBitLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, one_div]
    rw [← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem fisherBitLaw_real_apply {ρ ε δ : ℝ} (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (s : ℝ) (A : Set (Bool × Bool)) :
    (fisherBitLaw hρ hε hδ s).real A =
      ((fisherBitBranchLaw hρ hε hδ true s).real A +
        (fisherBitBranchLaw hρ hε hδ false s).real A) / 2 := by
  unfold fisherBitLaw
  rw [measureReal_add_apply (by rw [Measure.smul_apply, smul_eq_mul]; finiteness)
    (by rw [Measure.smul_apply, smul_eq_mul]; finiteness)]
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

private theorem fisherBitLaw_event {ρ ε δ : ℝ} (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {s t : ℝ} (hst : |s - t| ≤ 2)
    {A : Set (Bool × Bool)} (hA : MeasurableSet A) :
    (fisherBitLaw hρ hε hδ s).real A ≤
      Real.exp ε * (fisherBitLaw hρ hε hδ t).real A + δ / 2 := by
  rw [fisherBitLaw_real_apply, fisherBitLaw_real_apply]
  have hp := fisherBit_pure_event hρ hε hδ hst hA
  have ha := fisherBit_additive_event hρ hε hδ hst hA
  have hnonneg : 0 ≤ (fisherBitBranchLaw hρ hε hδ false t).real A := ENNReal.toReal_nonneg
  have he := mul_le_mul_of_nonneg_right (Real.one_le_exp hε) hnonneg
  nlinarith

private def fisherSignedCount (n k : ℕ) : ℝ := 2 * (k : ℝ) - n

private theorem fisherSignedCount_sensitivity {n : ℕ} {S T : Dataset Bool n}
    (hST : Adjacent S T) :
    |fisherSignedCount n (bernoulliPositiveCount S) -
      fisherSignedCount n (bernoulliPositiveCount T)| ≤ 2 := by
  classical
  have hcount (U : Dataset Bool n) : (bernoulliPositiveCount U).val =
      ∑ i : Fin n, if U i = true then 1 else 0 := by
    simp [bernoulliPositiveCount, Finset.sum_boole]
  obtain ⟨i, _, hrest⟩ := hST
  have hsum : (∑ j : Fin n, if S j = true then (1 : ℝ) else 0) -
      (∑ j : Fin n, if T j = true then (1 : ℝ) else 0) =
      (if S i = true then 1 else 0) - (if T i = true then 1 else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
    rw [hrest j hji, sub_self]
  unfold fisherSignedCount
  rw [hcount S, hcount T]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [show 2 * (∑ i : Fin n, if S i = true then (1 : ℝ) else 0) - n -
      (2 * (∑ i : Fin n, if T i = true then (1 : ℝ) else 0) - n) =
      2 * ((∑ i : Fin n, if S i = true then (1 : ℝ) else 0) -
        (∑ i : Fin n, if T i = true then (1 : ℝ) else 0)) by ring, hsum]
  split_ifs <;> norm_num

/-- Count channel that first chooses a fair public branch and then produces
one conditionally Bernoulli bit. -/
def bernoulliFisherAttainmentKernel {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Kernel (Fin (n + 1)) (Bool × Bool) :=
  Kernel.ofFunOfCountable fun k : Fin (n + 1) =>
    fisherBitLaw (Real.sqrt_pos.2 (by exact_mod_cast hn : 0 < (n : ℝ))) hε hδ
      (fisherSignedCount n k)

instance bernoulliFisherAttainmentKernel_isMarkov {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : IsMarkovKernel (bernoulliFisherAttainmentKernel hn hε hδ) := by
  constructor
  intro k
  change IsProbabilityMeasure (fisherBitLaw (Real.sqrt_pos.2 (by exact_mod_cast hn : 0 < (n : ℝ)))
    hε hδ (fisherSignedCount n k))
  infer_instance

/-- The actual release on the entire binary dataset, with the selected branch
recorded in the first bit and its response in the second. -/
def bernoulliFisherAttainmentRelease {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Mechanism Bool (Bool × Bool) n where
  kernel := (bernoulliFisherAttainmentKernel hn hε hδ).comap bernoulliPositiveCount
    (measurable_of_finite _)
  markov := inferInstance

/-- The genuine release is `(ε, δ/2)`-private for whole-record replacement. -/
theorem bernoulliFisherAttainmentRelease_isApproxDP {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : IsApproxDP (bernoulliFisherAttainmentRelease hn hε hδ) ε (δ / 2) := by
  apply (isApproxDP_iff_real_events _ (by positivity)).2
  intro S T hST A hA
  rw [bernoulliFisherAttainmentRelease, Kernel.comap_apply, Kernel.comap_apply]
  exact fisherBitLaw_event (Real.sqrt_pos.2 (by exact_mod_cast hn : 0 < (n : ℝ)))
    hε hδ (fisherSignedCount_sensitivity hST) hA

private theorem fisherBitLaw_branch_real {ρ ε δ : ℝ} (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (s : ℝ) (b : Bool) :
    (fisherBitLaw hρ hε hδ s).real {y | y.1 = b} = 1 / 2 := by
  rw [fisherBitLaw_real_apply]
  have hA : MeasurableSet {y : Bool × Bool | y.1 = b} := (Set.toFinite _).measurableSet
  simp only [fisherBitBranchLaw, bernoulliMeasure_real_apply _ hA, mem_ofPred_eq]
  cases b <;> norm_num

/-- The revealed branch has a fair conditional law on every input dataset. -/
theorem bernoulliFisherAttainmentRelease_branch_real {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (S : Dataset Bool n) (b : Bool) :
    ((bernoulliFisherAttainmentRelease hn hε hδ).kernel S).real {y | y.1 = b} = 1 / 2 := by
  rw [bernoulliFisherAttainmentRelease, Kernel.comap_apply]
  exact fisherBitLaw_branch_real (Real.sqrt_pos.2 (by exact_mod_cast hn : 0 < (n : ℝ)))
    hε hδ _ b

private theorem fisherBitLaw_success_real {ρ ε δ : ℝ} (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (s : ℝ) (b : Bool) :
    (fisherBitLaw hρ hε hδ s).real {(b, true)} = fisherBitProbability ρ ε δ b s / 2 := by
  rw [fisherBitLaw_real_apply]
  have hA : MeasurableSet ({(b, true)} : Set (Bool × Bool)) := measurableSet_singleton _
  simp only [fisherBitBranchLaw, bernoulliMeasure_real_apply _ hA, mem_singleton_iff,
    Prod.mk.injEq]
  cases b <;> simp [add_zero, zero_add]

private theorem fisherSignedCount_succ (n k : ℕ) :
    fisherSignedCount (n + 1) (k + 1) = fisherSignedCount n k + 1 := by
  unfold fisherSignedCount
  push_cast
  ring

private theorem fisherSignedCount_same_succ (n k : ℕ) :
    fisherSignedCount (n + 1) k = fisherSignedCount n k - 1 := by
  unfold fisherSignedCount
  push_cast
  ring

private theorem fisherSignedCount_secondMoment (m : ℕ) (p : ℝ) :
    (∑ k : Fin (m + 1), fisherSignedCount m k ^ 2 * bernoulliCountMass m p k) =
      4 * ((m : ℝ) * p * (1 - p)) + ((m : ℝ) * (2 * p - 1)) ^ 2 := by
  let c : ℝ := (m : ℝ) * (2 * p - 1)
  have hexpand (k : Fin (m + 1)) : fisherSignedCount m k ^ 2 * bernoulliCountMass m p k =
      4 * (((k.val : ℝ) - m * p) ^ 2 * bernoulliCountMass m p k) +
      (4 * c) * ((k.val : ℝ) * bernoulliCountMass m p k -
        (m * p) * bernoulliCountMass m p k) + c ^ 2 * bernoulliCountMass m p k := by
    unfold fisherSignedCount
    dsimp [c]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    bernoulliCountMass_centered_secondMoment, bernoulliCountMass_firstMoment,
    bernoulliCountMass_sum]
  simp [c]

private theorem fisherSignedCount_secondMoment_le (m : ℕ) {p ρ : ℝ}
    (hρ : 0 < ρ) (hm : (m : ℝ) ≤ ρ ^ 2) (hp : |2 * p - 1| ≤ 1 / (2 * ρ)) :
    (∑ k : Fin (m + 1), fisherSignedCount m k ^ 2 * bernoulliCountMass m p k) ≤ 2 * ρ ^ 2 := by
  have hspread : 4 * ((m : ℝ) * p * (1 - p)) ≤ m := by
    have := mul_nonneg (show (0 : ℝ) ≤ m by positivity) (sq_nonneg (2 * p - 1))
    nlinarith
  have hcenter : |(m : ℝ) * (2 * p - 1)| ≤ ρ / 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    calc
      _ ≤ ρ ^ 2 * (1 / (2 * ρ)) := mul_le_mul hm hp (abs_nonneg _) (sq_nonneg _)
      _ = _ := by field_simp
  have hcenter2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hcenter
  rw [sq_abs] at hcenter2
  rw [fisherSignedCount_secondMoment]
  nlinarith

private theorem fisherBitClip_affine {ρ s : ℝ} (hs : |s| ≤ 4 * ρ) :
    fisherBitClip ρ s = s + 4 * ρ := by
  unfold fisherBitClip
  rw [max_eq_left (by linarith [(abs_le.mp hs).1]), min_eq_left (by linarith [(abs_le.mp hs).2])]

private theorem fisherBitProbability_step_lower {ρ ε δ : ℝ}
    (hρ : 1 ≤ ρ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (b : Bool) (s : ℝ) :
    2 * fisherBitSlope ρ ε δ b * (1 - s ^ 2 / (9 * ρ ^ 2)) ≤
      fisherBitProbability ρ ε δ b (s + 1) - fisherBitProbability ρ ε δ b (s - 1) := by
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hden : 0 < 9 * ρ ^ 2 := by positivity
  have hslope := fisherBitSlope_nonneg hρpos hε hδ b
  -- Inside the central window the clip is affine at both possible new counts.
  -- Outside the window the quadratic term gives a nonpositive lower bound.
  by_cases hs : |s| ≤ 3 * ρ
  · have hsplus : |s + 1| ≤ 4 * ρ := by rcases abs_le.mp hs with ⟨ha, hb⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsminus : |s - 1| ≤ 4 * ρ := by rcases abs_le.mp hs with ⟨ha, hb⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
    unfold fisherBitProbability
    rw [fisherBitClip_affine hsplus, fisherBitClip_affine hsminus]
    have hnorm : 1 - s ^ 2 / (9 * ρ ^ 2) ≤ 1 := sub_le_self _ (by positivity)
    have := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 2 * fisherBitSlope ρ ε δ b by positivity)
    linarith
  · have hsq : 9 * ρ ^ 2 ≤ s ^ 2 := by
      have h := (sq_le_sq₀ (show 0 ≤ 3 * ρ by positivity) (abs_nonneg s)).2 (le_of_lt (lt_of_not_ge hs))
      rw [sq_abs] at h
      linarith
    have hratio := (le_div_iff₀ hden).2 (by simpa using hsq : 1 * (9 * ρ ^ 2) ≤ s ^ 2)
    have hnondiff : 0 ≤ fisherBitProbability ρ ε δ b (s + 1) - fisherBitProbability ρ ε δ b (s - 1) := by
      unfold fisherBitProbability
      exact sub_nonneg.mpr (add_le_add_right
        (mul_le_mul_of_nonneg_left (fisherBitClip_mono ρ (by linarith : s - 1 ≤ s + 1)) hslope) _)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hratio)).trans hnondiff

private theorem fisherBitProbability_average_step_lower (m : ℕ) {p ρ ε δ : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hρ : 1 ≤ ρ) (hm : (m : ℝ) ≤ ρ ^ 2)
    (hlocal : |2 * p - 1| ≤ 1 / (2 * ρ)) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (b : Bool) :
    fisherBitSlope ρ ε δ b ≤ ∑ k : Fin (m + 1), bernoulliCountMass m p k *
      (fisherBitProbability ρ ε δ b (fisherSignedCount m k + 1) -
        fisherBitProbability ρ ε δ b (fisherSignedCount m k - 1)) := by
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hv := fisherSignedCount_secondMoment_le m hρpos hm hlocal
  have hslope := fisherBitSlope_nonneg hρpos hε hδ b
  have hnormalize : 1 / 2 ≤ 1 -
      (∑ k : Fin (m + 1), fisherSignedCount m k ^ 2 * bernoulliCountMass m p k) / (9 * ρ ^ 2) := by
    have hratio := (div_le_iff₀ (show 0 < 9 * ρ ^ 2 by positivity)).2
      (show (∑ k : Fin (m + 1), fisherSignedCount m k ^ 2 * bernoulliCountMass m p k) ≤
        (1 / 2) * (9 * ρ ^ 2) by nlinarith [sq_nonneg ρ])
    linarith
  calc
    _ ≤ 2 * fisherBitSlope ρ ε δ b * (1 -
        (∑ k : Fin (m + 1), fisherSignedCount m k ^ 2 * bernoulliCountMass m p k) / (9 * ρ ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hnormalize (show 0 ≤ 2 * fisherBitSlope ρ ε δ b by positivity)
      linarith
    _ = ∑ k : Fin (m + 1), bernoulliCountMass m p k *
        (2 * fisherBitSlope ρ ε δ b * (1 - fisherSignedCount m k ^ 2 / (9 * ρ ^ 2))) := by
      have heq (k : Fin (m + 1)) : bernoulliCountMass m p k *
          (2 * fisherBitSlope ρ ε δ b * (1 - fisherSignedCount m k ^ 2 / (9 * ρ ^ 2))) =
          2 * fisherBitSlope ρ ε δ b * (bernoulliCountMass m p k -
            (fisherSignedCount m k ^ 2 * bernoulliCountMass m p k) / (9 * ρ ^ 2)) := by ring
      simp_rw [heq, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, bernoulliCountMass_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (fisherBitProbability_step_lower hρ hε hδ b _) (bernoulliCountMass_nonneg m hp hp' k)

private theorem fisherBitProbability_success_derivative_lower {n : ℕ} (hn : 0 < n) {p ε δ : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hlocal : |2 * p - 1| ≤ 1 / (2 * Real.sqrt (n : ℝ)))
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (b : Bool) :
    (n : ℝ) * fisherBitSlope (Real.sqrt (n : ℝ)) ε δ b / 2 ≤
      bernoulliCountOutputMassDerivative (bernoulliFisherAttainmentKernel hn hε hδ) p (b, true) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let ρ := Real.sqrt ((m + 1 : ℕ) : ℝ)
  have hN : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hρ : 1 ≤ ρ := Real.one_le_sqrt.mpr hN
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hm : (m : ℝ) ≤ ρ ^ 2 := by rw [Real.sq_sqrt (show 0 ≤ ((m + 1 : ℕ) : ℝ) by positivity)]; exact_mod_cast Nat.le_succ _
  have hstep := fisherBitProbability_average_step_lower m hp.le hp'.le hρ hm hlocal hε hδ b
  let a : ℕ → ℝ := fun k => fisherBitProbability ρ ε δ b (fisherSignedCount (m + 1) k)
  have hreal (k : Fin (m + 2)) :
      ((bernoulliFisherAttainmentKernel hn hε hδ) k).real {(b, true)} = a k / 2 :=
    fisherBitLaw_success_real hρpos hε hδ _ b
  unfold bernoulliCountOutputMassDerivative
  simp only [hreal, Nat.cast_succ]
  have hmul (k : Fin (m + 2)) : bernoulliCountMass (m + 1) p k *
      (((k.val : ℝ) - (m + 1) * p) / (p * (1 - p))) * (a k / 2) =
      (bernoulliCountMass (m + 1) p k *
        (((k.val : ℝ) - (m + 1) * p) / (p * (1 - p))) * a k) / 2 := by ring
  simp_rw [hmul, ← Finset.sum_div, bernoulliCountMass_weightedDerivative m hp hp' a]
  dsimp [a]
  simp_rw [fisherSignedCount_succ, fisherSignedCount_same_succ]
  gcongr
  simpa only [ρ, Nat.cast_add, Nat.cast_one] using hstep

private theorem fisherBitClip_mean_le (n : ℕ) {p ρ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hρ : 0 < ρ) (hn : (n : ℝ) ≤ ρ ^ 2) (hlocal : |2 * p - 1| ≤ 1 / (2 * ρ)) :
    (∑ k : Fin (n + 1), bernoulliCountMass n p k * fisherBitClip ρ (fisherSignedCount n k)) ≤
      6 * ρ := by
  have hv := fisherSignedCount_secondMoment_le n hρ hn hlocal
  have hpoint (s : ℝ) : fisherBitClip ρ s ≤ 5 * ρ + s ^ 2 / (2 * ρ) := by
    have hs : |s| ≤ (ρ / 2) + s ^ 2 / (2 * ρ) := by
      have hk := sq_nonneg (|s| - ρ)
      have hρ₂ : 0 < 2 * ρ := by positivity
      rw [show ρ / 2 + s ^ 2 / (2 * ρ) = (ρ ^ 2 + s ^ 2) / (2 * ρ) by field_simp]
      apply (le_div_iff₀ hρ₂).2
      nlinarith [sq_abs s]
    unfold fisherBitClip
    calc
      _ ≤ max (s + 4 * ρ) 0 := min_le_left _ _
      _ ≤ 5 * ρ + s ^ 2 / (2 * ρ) := max_le (by linarith [le_abs_self s]) (by positivity)
  calc
    _ ≤ ∑ k : Fin (n + 1), bernoulliCountMass n p k *
        (5 * ρ + fisherSignedCount n k ^ 2 / (2 * ρ)) := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hpoint _) (bernoulliCountMass_nonneg n hp hp' k)
    _ = 5 * ρ + (∑ k : Fin (n + 1), fisherSignedCount n k ^ 2 * bernoulliCountMass n p k) / (2 * ρ) := by
      have heq (k : Fin (n + 1)) : bernoulliCountMass n p k *
          (5 * ρ + fisherSignedCount n k ^ 2 / (2 * ρ)) =
          (5 * ρ) * bernoulliCountMass n p k +
            (fisherSignedCount n k ^ 2 * bernoulliCountMass n p k) / (2 * ρ) := by ring
      simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        bernoulliCountMass_sum, mul_one]
    _ ≤ _ := by
      have hratio := (div_le_iff₀ (show 0 < 2 * ρ by positivity)).2
        (show (∑ k : Fin (n + 1), fisherSignedCount n k ^ 2 * bernoulliCountMass n p k) ≤
          ρ * (2 * ρ) by nlinarith)
      linarith

private def fisherBitSuccessTerm {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (p : ℝ) (b : Bool) : ℝ :=
  (bernoulliCountOutputMassDerivative (bernoulliFisherAttainmentKernel hn hε hδ) p (b, true)) ^ 2 /
    bernoulliCountOutputMass (bernoulliFisherAttainmentKernel hn hε hδ) p (b, true)

private theorem fisherBitSuccessMass (n : ℕ) (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (p : ℝ) (b : Bool) :
    bernoulliCountOutputMass (bernoulliFisherAttainmentKernel hn hε hδ) p (b, true) =
      (∑ k : Fin (n + 1), bernoulliCountMass n p k *
        fisherBitProbability (Real.sqrt (n : ℝ)) ε δ b (fisherSignedCount n k)) / 2 := by
  unfold bernoulliCountOutputMass
  have hρ : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h (k : Fin (n + 1)) : ((bernoulliFisherAttainmentKernel hn hε hδ) k).real {(b, true)} =
      fisherBitProbability (Real.sqrt (n : ℝ)) ε δ b (fisherSignedCount n k) / 2 :=
    fisherBitLaw_success_real hρ hε hδ _ b
  rw [Finset.sum_div]
  simp only [h, mul_div_assoc]

private theorem fisherBitSuccessMass_pos {n : ℕ} (hn : 0 < n) {ε δ p : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1) (b : Bool)
    (hpos : b = true ∨ 0 < fisherBitSlope (Real.sqrt (n : ℝ)) ε δ b) :
    0 < bernoulliCountOutputMass (bernoulliFisherAttainmentKernel hn hε hδ) p (b, true) := by
  let ρ := Real.sqrt (n : ℝ)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [fisherBitSuccessMass]
  apply div_pos _ (by norm_num)
  refine Finset.sum_pos' (fun k _ => mul_nonneg (bernoulliCountMass_nonneg n hp.le hp'.le k)
    (fisherBitProbability_mem hρ hε hδ _ _).1) ⟨Fin.last n, Finset.mem_univ _, ?_⟩
  apply mul_pos (bernoulliCountMass_pos n hp hp' _ le_rfl)
  rcases hpos with rfl | hslope
  · exact (by norm_num : (0 : ℝ) < 1 / 4).trans_le (fisherBitProbability_pure_bounds hρ hε hδ _).1
  · have hclip : 0 < fisherBitClip ρ (fisherSignedCount n (Fin.last n)) := by
      unfold fisherBitClip fisherSignedCount
      simp only [Fin.val_last]
      exact lt_min ((by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) < 2 * n - n + 4 * ρ).trans_le
        (le_max_left _ _)) (by positivity)
    have hbase : 0 ≤ fisherBitBaseline b := by cases b <;> norm_num [fisherBitBaseline]
    exact add_pos_of_nonneg_of_pos hbase (mul_pos hslope hclip)

private theorem fisherBitSuccessTerm_nonneg {n : ℕ} (hn : 0 < n) {ε δ p : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) :
    0 ≤ fisherBitSuccessTerm hn hε hδ p b := by
  apply div_nonneg (sq_nonneg _)
  exact Finset.sum_nonneg fun k _ => mul_nonneg (bernoulliCountMass_nonneg n hp hp' k) ENNReal.toReal_nonneg

private theorem fisherBit_two_terms_le {n : ℕ} (hn : 0 < n) {ε δ p : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    fisherBitSuccessTerm hn hε hδ p false + fisherBitSuccessTerm hn hε hδ p true ≤
      bernoulliCountOutputFisher (bernoulliFisherAttainmentKernel hn hε hδ) p := by
  let K := bernoulliFisherAttainmentKernel hn hε hδ
  let term (y : Bool × Bool) : ℝ := (bernoulliCountOutputMassDerivative K p y) ^ 2 /
    bernoulliCountOutputMass K p y
  rw [bernoulliCountOutputFisher_eq_sum]
  change term (false, true) + term (true, true) ≤ ∑ y, term y
  have hnonneg (y : Bool × Bool) : 0 ≤ term y :=
    div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (bernoulliCountMass_nonneg n hp hp' k) ENNReal.toReal_nonneg)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  linarith [hnonneg (false, false), hnonneg (true, false)]

private theorem fisherBit_quotient_lower {a D μ c : ℝ}
    (ha : 0 ≤ a) (haD : a ≤ D) (hμ : 0 < μ) (hbound : μ ≤ c) : a ^ 2 / c ≤ D ^ 2 / μ := by
  have hsq : a ^ 2 ≤ D ^ 2 := (sq_le_sq₀ ha (ha.trans haD)).2 haD
  calc
    _ ≤ a ^ 2 / μ := div_le_div_of_nonneg_left (sq_nonneg _) hμ hbound
    _ ≤ _ := div_le_div_of_nonneg_right hsq hμ.le

private theorem fisherBit_pureTerm_lower {n : ℕ} (hn : 0 < n) {ε δ p : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1)
    (hlocal : |2 * p - 1| ≤ 1 / (2 * Real.sqrt (n : ℝ))) :
    ((n : ℝ) * fisherBitSlope (Real.sqrt (n : ℝ)) ε δ true / 2) ^ 2 ≤
      fisherBitSuccessTerm hn hε hδ p true := by
  let ρ := Real.sqrt (n : ℝ)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hbound : bernoulliCountOutputMass (bernoulliFisherAttainmentKernel hn hε hδ) p (true, true) ≤ 1 := by
    rw [fisherBitSuccessMass]
    have hsum : (∑ k : Fin (n + 1), bernoulliCountMass n p k *
        fisherBitProbability ρ ε δ true (fisherSignedCount n k)) ≤ 1 := by
      calc
        _ ≤ ∑ k : Fin (n + 1), bernoulliCountMass n p k := Finset.sum_le_sum fun k _ => by
          simpa using mul_le_mul_of_nonneg_left (fisherBitProbability_mem hρ hε hδ true _).2
            (bernoulliCountMass_nonneg n hp.le hp'.le k)
        _ = _ := bernoulliCountMass_sum _ _
    linarith
  simpa only [div_one, fisherBitSuccessTerm] using fisherBit_quotient_lower
    (show 0 ≤ (n : ℝ) * fisherBitSlope ρ ε δ true / 2 by
      exact div_nonneg (mul_nonneg (by positivity) (fisherBitSlope_nonneg hρ hε hδ true)) (by norm_num))
    (fisherBitProbability_success_derivative_lower hn hp hp' hlocal hε hδ true)
    (fisherBitSuccessMass_pos hn hε hδ hp hp' true (Or.inl rfl)) hbound

private theorem fisherBit_additiveTerm_lower {n : ℕ} (hn : 0 < n) {ε δ p : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1)
    (hlocal : |2 * p - 1| ≤ 1 / (2 * Real.sqrt (n : ℝ))) :
    (n : ℝ) ^ 2 * fisherBitSlope (Real.sqrt (n : ℝ)) ε δ false / (12 * Real.sqrt (n : ℝ)) ≤
      fisherBitSuccessTerm hn hε hδ p false := by
  let ρ := Real.sqrt (n : ℝ)
  let a := fisherBitSlope ρ ε δ false
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hρ : 0 < ρ := Real.sqrt_pos.2 hN
  have ha : 0 ≤ a := fisherBitSlope_nonneg hρ hε hδ false
  rcases ha.eq_or_lt with hz | ha'
  · change (n : ℝ) ^ 2 * a / (12 * ρ) ≤ _
    simpa [← hz] using fisherBitSuccessTerm_nonneg hn hε hδ hp.le hp'.le false
  · have hbound : bernoulliCountOutputMass (bernoulliFisherAttainmentKernel hn hε hδ) p (false, true) ≤ 3 * a * ρ := by
      rw [fisherBitSuccessMass]
      have hmean := fisherBitClip_mean_le n hp.le hp'.le hρ (by rw [Real.sq_sqrt hN.le]) hlocal
      have hsum : (∑ k : Fin (n + 1), bernoulliCountMass n p k *
          fisherBitProbability ρ ε δ false (fisherSignedCount n k)) = a *
          ∑ k : Fin (n + 1), bernoulliCountMass n p k * fisherBitClip ρ (fisherSignedCount n k) := by
        unfold fisherBitProbability fisherBitBaseline
        simp only [Bool.false_eq_true, if_false, zero_add, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        dsimp [a]
        ring
      rw [hsum]
      have := mul_le_mul_of_nonneg_left hmean ha
      linarith
    have hterm := fisherBit_quotient_lower
      (show 0 ≤ (n : ℝ) * a / 2 by positivity)
      (fisherBitProbability_success_derivative_lower hn hp hp' hlocal hε hδ false)
      (fisherBitSuccessMass_pos hn hε hδ hp hp' false (Or.inr ha')) hbound
    change (n : ℝ) ^ 2 * a / (12 * ρ) ≤ _
    unfold fisherBitSuccessTerm
    convert hterm using 1
    field_simp
    ring

private theorem fisherBit_exp_sub_one_le {ε ε₀ : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) :
    Real.exp ε - 1 ≤ Real.exp ε₀ * ε := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-ε)) (Real.exp_pos ε).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at h
  nlinarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε₀) hε]

private theorem fisherBit_pureSlope_lower {ρ ε ε₀ δ : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hε₀ : ε ≤ ε₀) :
    min 1 ((Real.exp ε - 1) * ρ) ≤ (16 * Real.exp ε₀) * (fisherBitSlope ρ ε δ true * ρ) := by
  have hC := Real.one_le_exp (hε.trans hε₀)
  unfold fisherBitSlope
  rw [ite_eq_left rfl]
  rcases le_total (ε / 8) (1 / (16 * ρ)) with h | h
  · rw [min_eq_left h]
    apply (min_le_right _ _).trans
    have := mul_le_mul_of_nonneg_right (fisherBit_exp_sub_one_le hε hε₀) hρ.le
    nlinarith [mul_nonneg (Real.exp_pos ε₀).le (mul_nonneg hε hρ.le)]
  · rw [min_eq_right h]
    apply (min_le_left _ _).trans
    have heq : (16 * Real.exp ε₀) * ((1 / (16 * ρ)) * ρ) = Real.exp ε₀ := by field_simp
    rwa [heq]

private theorem fisherBit_additiveSlope_lower {ρ ε δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) :
    min 1 (δ * ρ) ≤ 16 * (fisherBitSlope ρ ε δ false * ρ) := by
  unfold fisherBitSlope
  simp only [Bool.false_eq_true, if_false]
  rcases le_total (δ / 2) (1 / (16 * ρ)) with h | h
  · rw [min_eq_left h]
    apply (min_le_right _ _).trans
    nlinarith [mul_nonneg hδ hρ.le]
  · rw [min_eq_right h]
    apply (min_le_left _ _).trans
    have heq : 16 * ((1 / (16 * ρ)) * ρ) = 1 := by field_simp
    rw [heq]

private theorem fisherBit_min_square {x : ℝ} (hx : 0 ≤ x) : (min 1 x) ^ 2 = min 1 (x ^ 2) := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h, min_eq_right (by simpa using (sq_le_sq₀ hx zero_le_one).2 h)]
  · rw [min_eq_left h, one_pow, min_eq_left (by simpa using (sq_le_sq₀ zero_le_one hx).2 h)]

private theorem fisherBit_pureRate_lower {n : ℕ} (hn : 0 < n) {ε ε₀ δ p : ℝ}
    (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) (hδ : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1)
    (hlocal : |2 * p - 1| ≤ 1 / (2 * Real.sqrt (n : ℝ))) :
    (n : ℝ) * min 1 ((n : ℝ) * (Real.exp ε - 1) ^ 2) / (4096 * Real.exp ε₀ ^ 2) ≤
      fisherBitSuccessTerm hn hε hδ p true / 4 := by
  let ρ := Real.sqrt (n : ℝ)
  let C := Real.exp ε₀
  let a := fisherBitSlope ρ ε δ true
  let v := Real.exp ε - 1
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hρ : 0 < ρ := Real.sqrt_pos.2 hN
  have hρsq : ρ ^ 2 = (n : ℝ) := Real.sq_sqrt hN.le
  have hC : 0 < C := Real.exp_pos ε₀
  have ha := fisherBitSlope_nonneg hρ hε hδ true
  have hv : 0 ≤ v := sub_nonneg.mpr (Real.one_le_exp hε)
  have h1 : min 1 (v * ρ) ≤ (16 * C) * (a * ρ) := fisherBit_pureSlope_lower hρ hε hε₀
  have h2 := (sq_le_sq₀ (show 0 ≤ min 1 (v * ρ) by positivity)
    (show 0 ≤ (16 * C) * (a * ρ) by positivity)).2 h1
  rw [fisherBit_min_square (mul_nonneg hv hρ.le), show (v * ρ) ^ 2 = (n : ℝ) * v ^ 2 by
    rw [mul_pow, hρsq, mul_comm]] at h2
  have hscale : (n : ℝ) * min 1 ((n : ℝ) * v ^ 2) ≤ (16 * C) ^ 2 * ((n : ℝ) * a) ^ 2 := by
    calc
      _ ≤ (n : ℝ) * ((16 * C) * (a * ρ)) ^ 2 := mul_le_mul_of_nonneg_left h2 hN.le
      _ = _ := by simp only [mul_pow, hρsq]; ring
  have hpure : ((n : ℝ) * a / 2) ^ 2 ≤ fisherBitSuccessTerm hn hε hδ p true :=
    fisherBit_pureTerm_lower hn hε hδ hp hp' hlocal
  change (n : ℝ) * min 1 ((n : ℝ) * v ^ 2) / (4096 * C ^ 2) ≤ _
  apply (div_le_iff₀ (show 0 < 4096 * C ^ 2 by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hpure (show 0 ≤ 1024 * C ^ 2 by positivity)]

private theorem fisherBit_additiveRate_lower {n : ℕ} (hn : 0 < n) {ε ε₀ δ p : ℝ}
    (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) (hδ : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1)
    (hlocal : |2 * p - 1| ≤ 1 / (2 * Real.sqrt (n : ℝ))) :
    (n : ℝ) * min 1 (δ * Real.sqrt (n : ℝ)) / (4096 * Real.exp ε₀ ^ 2) ≤
      fisherBitSuccessTerm hn hε hδ p false / 4 := by
  let ρ := Real.sqrt (n : ℝ)
  let a := fisherBitSlope ρ ε δ false
  let C := Real.exp ε₀
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hρ : 0 < ρ := Real.sqrt_pos.2 hN
  have hρsq : ρ ^ 2 = (n : ℝ) := Real.sq_sqrt hN.le
  have hC : 1 ≤ C := Real.one_le_exp (hε.trans hε₀)
  have hC2 : 1 ≤ C ^ 2 := by nlinarith [sq_nonneg (C - 1)]
  have h1 : min 1 (δ * ρ) ≤ 16 * (a * ρ) := fisherBit_additiveSlope_lower hρ hδ
  have hterm : (n : ℝ) ^ 2 * a / (12 * ρ) ≤ fisherBitSuccessTerm hn hε hδ p false :=
    fisherBit_additiveTerm_lower hn hε hδ hp hp' hlocal
  change (n : ℝ) * min 1 (δ * ρ) / (4096 * C ^ 2) ≤ _
  calc
    _ ≤ (n : ℝ) * min 1 (δ * ρ) / 768 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    _ ≤ (n : ℝ) * (16 * (a * ρ)) / 768 := by gcongr
    _ = ((n : ℝ) ^ 2 * a / (12 * ρ)) / 4 := by
      rw [← hρsq]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hterm (by norm_num)

/-- The explicit two-bit channel attains the sharp Fisher order uniformly in
the root-`n` neighborhood of zero sign mean. The factor `1/4` converts the
information in Bernoulli success probability to that in the sign mean. -/
theorem bernoulliFisherAttainment_information_lower {n : ℕ} (hn : 0 < n)
    {ε ε₀ δ θ : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) (hδ : 0 ≤ δ)
    (hθ : |θ| ≤ 1 / (2 * Real.sqrt (n : ℝ))) :
    (n : ℝ) * min 1 ((n : ℝ) * (Real.exp ε - 1) ^ 2 + δ * Real.sqrt (n : ℝ)) /
        (4096 * Real.exp ε₀ ^ 2) ≤
      bernoulliCountOutputFisher (bernoulliFisherAttainmentKernel hn hε hδ) ((1 + θ) / 2) / 4 := by
  let p := (1 + θ) / 2
  let x := (n : ℝ) * (Real.exp ε - 1) ^ 2
  let y := δ * Real.sqrt (n : ℝ)
  let C := 4096 * Real.exp ε₀ ^ 2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt := Real.one_le_sqrt.mpr hnR
  have hθ' : |θ| ≤ 1 / 2 := hθ.trans (by apply div_le_div_of_nonneg_left <;> linarith)
  have hp : 0 < p := by dsimp [p]; linarith [(abs_le.mp hθ').1]
  have hp' : p < 1 := by dsimp [p]; linarith [(abs_le.mp hθ').2]
  have hlocal : |2 * p - 1| ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
    rw [show 2 * p - 1 = θ by dsimp [p]; ring]
    exact hθ
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have hmin : min 1 (x + y) ≤ min 1 x + min 1 y := by
    rcases le_total 1 x with hl | hl
    · rw [min_eq_left hl]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hy))
    rcases le_total 1 y with hr | hr
    · rw [min_eq_left hr]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one hx))
    rw [min_eq_right hl, min_eq_right hr]
    exact min_le_right _ _
  have hpure : (n : ℝ) * min 1 x / C ≤ fisherBitSuccessTerm hn hε hδ p true / 4 :=
    fisherBit_pureRate_lower hn hε hε₀ hδ hp hp' hlocal
  have hadd : (n : ℝ) * min 1 y / C ≤ fisherBitSuccessTerm hn hε hδ p false / 4 :=
    fisherBit_additiveRate_lower hn hε hε₀ hδ hp hp' hlocal
  change (n : ℝ) * min 1 (x + y) / C ≤ _
  calc
    _ ≤ (n : ℝ) * (min 1 x + min 1 y) / C := by gcongr
    _ ≤ (fisherBitSuccessTerm hn hε hδ p false + fisherBitSuccessTerm hn hε hδ p true) / 4 := by
      rw [mul_add, add_div, add_div, add_comm ((n : ℝ) * min 1 x / C)]
      exact add_le_add hadd hpure
    _ ≤ _ := div_le_div_of_nonneg_right (fisherBit_two_terms_le hn hε hδ hp.le hp'.le) (by norm_num)

/-- The reference density used in the lower bound is that of the actual
two-bit mechanism on independent Bernoulli observations. -/
theorem bernoulliFisherAttainmentRelease_outputLaw {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (p : Icc (0 : ℝ) 1) :
    (bernoulliSampleLaw n p).bind (bernoulliFisherAttainmentRelease hn hε hδ).kernel =
      (bernoulliCountOutputReference (bernoulliFisherAttainmentKernel hn hε hδ)).withDensity fun y =>
        ENNReal.ofReal (bernoulliCountMixtureDensity (bernoulliFisherAttainmentKernel hn hε hδ) p y) := by
  rw [← bernoulliCountOutputLaw_withDensity]
  let K := bernoulliFisherAttainmentKernel hn hε hδ
  have hc : Measurable (bernoulliPositiveCount (n := n)) := measurable_of_finite _
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA K.aemeasurable,
    lintegral_map (K.measurable_coe hA) hc]
  rfl

end FormalDP
