import FormalDP.Probability.Counts
import FormalDP.Statistics.Models.Categorical.Model
import FormalDP.Probability.IID
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Fin

/-!
# Statistics / Experiments / Counts

Counting samples with a marked record gives categorical mass ratios and boundary probabilities.
-/

section

/-! Exact zero-cell probabilities for the lattice boundary in
`lem:trans-count-shift-identity`. These are probabilities under the actual iid measure. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {n : ℕ}

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- A zero category count is exactly the product event in which every record avoids it. -/
theorem datasetCounts_zero_event (a : X) :
    {S : Dataset X n | datasetCounts S a = 0} = Set.univ.pi (fun _ => ({a} : Set X)ᶜ) := by
  classical
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_compl_iff,
    Set.mem_singleton_iff, forall_true_left]
  have h := datasetCounts_pos_iff S a
  constructor
  · intro hz i hi
    have hp := h.mpr ⟨i, hi⟩
    omega
  · intro he
    by_contra hn
    obtain ⟨i, hi⟩ := h.mp (Nat.pos_of_ne_zero hn)
    exact he i hi

/-- Exact boundary probability, including zero samples. -/
theorem iidLaw_count_zero (P : Measure X) [IsProbabilityMeasure P] (a : X) :
    iidLaw P n {S | datasetCounts S a = 0} = (1 - P {a}) ^ n := by
  rw [datasetCounts_zero_event, iidLaw, Measure.pi_pi]
  simp [measure_compl (measurableSet_singleton a) (measure_ne_top P {a})]

/-- For categorical input the missing-cell probability is precisely (1-q_a)^n. -/
theorem categoricalLaw_count_zero {d : ℕ} (q : CategoricalParameter d)
    (a : Option (Fin d)) :
    iidLaw (categoricalLaw q) n {S | datasetCounts S a = 0} =
      (1 - ENNReal.ofReal (categoricalWeight q.val a)) ^ n := by
  rw [iidLaw_count_zero, categoricalLaw_singleton]

/-- Each interior category weight is at most one, including the single-category case. -/
theorem categoricalWeight_le_one {d : ℕ} (q : CategoricalParameter d) (a : Option (Fin d)) :
    categoricalWeight q.val a ≤ 1 := by
  rw [← categoricalWeight_sum q.val]
  exact Finset.single_le_sum (fun b _ => (categoricalWeight_pos q b).le) (Finset.mem_univ a)

/-- The exact missing-cell probability as a real number. -/
theorem categoricalLaw_count_zero_real {d : ℕ} (q : CategoricalParameter d)
    (a : Option (Fin d)) :
    (iidLaw (categoricalLaw q) n {S | datasetCounts S a = 0}).toReal =
      (1 - categoricalWeight q.val a) ^ n := by
  rw [categoricalLaw_count_zero, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le]
  · simp [ENNReal.toReal_ofReal (categoricalWeight_pos q a).le]
  · exact ENNReal.ofReal_le_one.mpr (categoricalWeight_le_one q a)
  · exact ENNReal.one_ne_top

/-- A common interior margin gives a mechanism-independent geometric boundary bound. -/
theorem categoricalLaw_count_zero_le {d : ℕ} (q : CategoricalParameter d)
    (a : Option (Fin d)) {η : ℝ} (hη : η ≤ categoricalWeight q.val a) :
    (iidLaw (categoricalLaw q) n {S | datasetCounts S a = 0}).toReal ≤ (1 - η) ^ n := by
  rw [categoricalLaw_count_zero_real]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (categoricalWeight_le_one q a)) (by linarith) n

/-- The boundary envelope needed by the residual identity vanishes for any fixed interior margin.
The endpoint η=1 is included, and n=0 is left in the sequence without a special convention. -/
theorem countBoundary_envelope_tendsto {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * (1 - η) ^ n)
      Filter.atTop (nhds 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hη1)
    (show 1 - η < 1 by linarith)
  have hn := tendsto_self_mul_const_pow_of_lt_one (sub_nonneg.mpr hη1)
    (show 1 - η < 1 by linarith)
  convert (hn.const_mul 2).add hp using 1
  · funext n
    ring
  · norm_num

/-- Every compact set of interior parameters has one positive margin for all categories.
The empty compact set and the single-category model are included. -/
theorem categoricalCompact_margin {d : ℕ} (K : Set (CategoricalParameter d)) (hK : IsCompact K) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ q ∈ K, ∀ a : Option (Fin d), η ≤ categoricalWeight q.val a := by
  have hw (a : Option (Fin d)) : Continuous (fun q : CategoricalParameter d => categoricalWeight q.val a) := by
    cases a <;> simp only [categoricalWeight, Option.elim_none, Option.elim_some] <;> fun_prop
  have hm : ∀ a : Option (Fin d), ∃ η : ℝ, 0 < η ∧
      ∀ q ∈ K, η ≤ categoricalWeight q.val a := fun a =>
    hK.exists_forall_le' (hw a).continuousOn (fun q _ => categoricalWeight_pos q a)
  choose e he0 he using hm
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ e (by simp)
  refine ⟨min 1 (e a), lt_min zero_lt_one (he0 a), min_le_left _ _, ?_⟩
  intro q hq b
  exact (min_le_right _ _).trans ((ha b (Finset.mem_univ b)).trans (he b q hq))

/-- The zero-cell event has the same exact probability in the pushed-forward count experiment. -/
theorem iidCountLaw_zero (P : Measure X) [Fintype X] [IsProbabilityMeasure P] (a : X) :
    iidCountLaw P n {c | c.val a = 0} = (1 - P {a}) ^ n := by
  rw [iidCountLaw, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _ |>.measurableSet)]
  exact iidLaw_count_zero P a

/-- The zero-cell probability is the finite sum of the actual count masses. -/
theorem categoricalCount_zero_mass {d : ℕ} (q : CategoricalParameter d) (a : Option (Fin d)) :
    (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // c.val a = 0},
      (iidCountLaw (categoricalLaw q) n {c.val}).toReal) =
      (1 - categoricalWeight q.val a) ^ n := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun c : DatasetCountProfile (Option (Fin d)) n => c.val a = 0))
    (by simp) (fun c => (iidCountLaw (categoricalLaw q) n {c}).toReal)]
  simp only [← measureReal_def, sum_measureReal_singleton]
  have he : (↑(Finset.univ.filter (fun c : DatasetCountProfile (Option (Fin d)) n => c.val a = 0)) :
      Set (DatasetCountProfile (Option (Fin d)) n)) = {c | c.val a = 0} := by ext c; simp
  rw [measureReal_def, he, iidCountLaw_zero, categoricalLaw_singleton, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr (categoricalWeight_le_one q a)) ENNReal.one_ne_top]
  simp [ENNReal.toReal_ofReal (categoricalWeight_pos q a).le]

end FormalDP
end

end

section

/-! Counting ordered samples with one marked record gives the exact multiplicity ratio
for the count-lattice likelihood ratio in `eq:trans-count-shift-likelihood-ratios`. -/
noncomputable section
open scoped BigOperators
namespace FormalDP
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

omit [Fintype X] in
/-- Every replacement of a source-category record realizes the same count shift. -/
theorem countShift_update (c : DatasetCountProfile X n) (a b : X) (hab : a ≠ b)
    (ha : 0 < c.val a) (S : Dataset X n) (hc : datasetCountProfile S = c)
    (i : Fin n) (hi : S i = a) :
    datasetCountProfile (Function.update S i b) = countShift c a b hab ha := by
  apply Subtype.ext
  funext x
  have h₁ := datasetCounts_update S i b x
  have h₂ := countShift_balance c a b hab ha x
  have hS : datasetCounts S = c.val := congrArg Subtype.val hc
  simp only [hi, hS] at h₁
  simp only [eq_comm (a := x) (b := a), eq_comm (a := x) (b := b)] at h₂
  change datasetCounts (Function.update S i b) x = _
  omega

/-- An ordered sample of profile c with a marked occurrence of a category. -/
abbrev MarkedCountSample (c : DatasetCountProfile X n) (a : X) :=
  {z : Dataset X n × Fin n // datasetCountProfile z.1 = c ∧ z.1 z.2 = a}

/-- Changing the marked record is a bijection between the two marked count fibers. -/
def markedCountShiftEquiv (c : DatasetCountProfile X n) (a b : X) (hab : a ≠ b)
    (ha : 0 < c.val a) :
    MarkedCountSample c a ≃ MarkedCountSample (countShift c a b hab ha) b where
  toFun z := ⟨(Function.update z.val.1 z.val.2 b, z.val.2),
    countShift_update c a b hab ha _ z.property.1 _ z.property.2, by simp⟩
  invFun z := ⟨(Function.update z.val.1 z.val.2 a, z.val.2), by
    constructor
    · rw [countShift_update _ b a hab.symm (countShift_target_pos c a b hab ha)
        _ z.property.1 _ z.property.2, countShift_reverse]
    · simp⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change Function.update (Function.update z.val.1 z.val.2 b) z.val.2 a = z.val.1
      rw [Function.update_idem]
      exact Function.update_eq_self_iff.mpr z.property.2.symm
    · rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change Function.update (Function.update z.val.1 z.val.2 a) z.val.2 b = z.val.1
      rw [Function.update_idem]
      exact Function.update_eq_self_iff.mpr z.property.2.symm
    · rfl

/-- Counting marks within each count fiber multiplies its multiplicity by the cell count. -/
theorem markedCountSample_card (c : DatasetCountProfile X n) (a : X) :
    Fintype.card (MarkedCountSample c a) = countMultiplicity c * c.val a := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun (S : Dataset X n) (i : Fin n) => datasetCountProfile S = c ∧ S i = a)),
    Fintype.card_sigma]
  have h : ∀ S : Dataset X n,
      Fintype.card {i : Fin n // datasetCountProfile S = c ∧ S i = a} =
        if datasetCountProfile S = c then c.val a else 0 := by
    intro S
    by_cases hc : datasetCountProfile S = c
    · have hs : datasetCounts S = c.val := congrArg Subtype.val hc
      simpa [hc, datasetCounts, Fintype.card_subtype] using congrFun hs a
    · simp [hc]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp [countMultiplicity, Fintype.card_subtype ]

/-- Exact adjacent-fiber multiplicity identity, with no division or boundary loss. -/
theorem countMultiplicity_shift (c : DatasetCountProfile X n) (a b : X) (hab : a ≠ b)
    (ha : 0 < c.val a) :
    countMultiplicity (countShift c a b hab ha) * (c.val b + 1) =
      countMultiplicity c * c.val a := by
  have h := Fintype.card_congr (markedCountShiftEquiv c a b hab ha)
  rw [markedCountSample_card, markedCountSample_card] at h
  have hb := countShift_balance c a b hab ha b
  simp only [hab.symm, ↓reduceIte, Nat.add_zero] at hb
  rw [hb] at h
  exact h.symm

/-- The sample weight product depends only on its count profile. -/
theorem dataset_weight_product (w : X → ℝ) (S : Dataset X n) :
    (∏ i, w (S i)) = ∏ a, w a ^ datasetCounts S a := by
  rw [← Fintype.prod_fiberwise S (fun i => w (S i))]
  apply Finset.prod_congr rfl
  intro a _
  calc
    _ = ∏ _ : {i // S i = a}, w a := Finset.prod_congr rfl (fun i _ => by rw [i.property])
    _ = _ := by simp [datasetCounts, Fintype.card_subtype]

/-- Exact monomial change under a count shift, without dividing by a probability. -/
theorem countMonomial_shift (w : X → ℝ) (c : DatasetCountProfile X n)
    (a b : X) (hab : a ≠ b) (ha : 0 < c.val a) :
    w a * (∏ x, w x ^ (countShift c a b hab ha).val x) =
      w b * (∏ x, w x ^ c.val x) := by
  let S := countRepresentative c
  have hc : datasetCountProfile S = c := Subtype.ext (countRepresentative_counts c)
  obtain ⟨i, hi⟩ := (datasetCounts_pos_iff S a).mp (by
    simpa only [S, countRepresentative_counts] using ha)
  have ht := countShift_update c a b hab ha S hc i hi
  have hS := dataset_weight_product w S
  have hT := dataset_weight_product w (Function.update S i b)
  have hc' := congrArg Subtype.val hc
  have ht' := congrArg Subtype.val ht
  change datasetCounts S = c.val at hc'
  change datasetCounts (Function.update S i b) = _ at ht'
  rw [hc'] at hS
  rw [ht'] at hT
  rw [← hS, ← hT]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => w (S j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => w (Function.update S i b j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, w (Function.update S i b j)) =
      ∏ j ∈ Finset.univ.erase i, w (S j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, Function.update_self, hi]
  ring

/-- Real mass of each attainable categorical count profile under the actual iid law. -/
theorem categoricalCount_mass {d : ℕ} (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    (iidCountLaw (categoricalLaw q) n {c}).toReal =
      (countMultiplicity c : ℝ) * ∏ a, categoricalWeight q.val a ^ c.val a := by
  rw [iidCountLaw_singleton, ENNReal.toReal_mul]
  simp [ENNReal.toReal_prod, ENNReal.toReal_pow, categoricalLaw_singleton,
    ENNReal.toReal_ofReal (categoricalWeight_pos q _).le]

/-- Every attainable categorical count has strictly positive actual mass. -/
theorem categoricalCount_mass_pos {d : ℕ} (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    0 < (iidCountLaw (categoricalLaw q) n {c}).toReal := by
  rw [categoricalCount_mass]
  exact mul_pos (by exact_mod_cast countMultiplicity_pos c)
    (Finset.prod_pos (fun a _ => pow_pos (categoricalWeight_pos q a) _))

/-- Balanced actual mass identity for a single count shift, preserving all lattice endpoints. -/
theorem categoricalCount_mass_shift {d : ℕ} (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a b : Option (Fin d))
    (hab : a ≠ b) (ha : 0 < c.val a) :
    (iidCountLaw (categoricalLaw q) n {countShift c a b hab ha}).toReal *
        categoricalWeight q.val a * ((c.val b : ℝ) + 1) =
      (iidCountLaw (categoricalLaw q) n {c}).toReal * categoricalWeight q.val b * (c.val a : ℝ) := by
  rw [categoricalCount_mass, categoricalCount_mass]
  have hm : (countMultiplicity (countShift c a b hab ha) : ℝ) * ((c.val b : ℝ) + 1) =
      (countMultiplicity c : ℝ) * (c.val a : ℝ) := by
    exact_mod_cast countMultiplicity_shift c a b hab ha
  have hw := countMonomial_shift (categoricalWeight q.val) c a b hab ha
  linear_combination
    (categoricalWeight q.val a * ∏ x, categoricalWeight q.val x ^ (countShift c a b hab ha).val x) * hm +
    ((countMultiplicity c : ℝ) * (c.val a : ℝ)) * hw

/-- The manuscript count likelihood ratio, derived from the actual count law.
Taking a=none and b=some j gives q_j m_k/(q_k(m_j+1)). -/
theorem categoricalCount_mass_ratio {d : ℕ} (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a b : Option (Fin d))
    (hab : a ≠ b) (ha : 0 < c.val a) :
    (iidCountLaw (categoricalLaw q) n {countShift c a b hab ha}).toReal /
        (iidCountLaw (categoricalLaw q) n {c}).toReal =
      (categoricalWeight q.val b * (c.val a : ℝ)) /
        (categoricalWeight q.val a * ((c.val b : ℝ) + 1)) := by
  apply (div_eq_div_iff (categoricalCount_mass_pos q c).ne'
    (mul_pos (categoricalWeight_pos q a) (by positivity)).ne').mpr
  nlinarith [categoricalCount_mass_shift q c a b hab ha]

/-- Exact probability-weighted count-lattice change of variables using the actual mass ratio. -/
theorem categoricalCount_shift_sum {d : ℕ} (q : CategoricalParameter d)
    (a b : Option (Fin d)) (hab : a ≠ b)
    (f : DatasetCountProfile (Option (Fin d)) n → ℝ) :
    (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val a},
      (iidCountLaw (categoricalLaw q) n {c.val}).toReal *
        ((categoricalWeight q.val b * (c.val.val a : ℝ)) /
          (categoricalWeight q.val a * ((c.val.val b : ℝ) + 1))) *
        f (countShift c.val a b hab c.property)) =
      ∑ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val b},
        (iidCountLaw (categoricalLaw q) n {c.val}).toReal * f c.val := by
  rw [← countShift_sum a b hab (fun c => (iidCountLaw (categoricalLaw q) n {c}).toReal * f c)]
  apply Finset.sum_congr rfl
  intro c _
  rw [← categoricalCount_mass_ratio q c.val a b hab c.property]
  have hp := (categoricalCount_mass_pos q c.val).ne'
  field_simp

end FormalDP
end

end

section

/-! Adding one actual record to a count profile, for the star families in the privacy Gram proof. -/
noncomputable section
open scoped BigOperators
namespace FormalDP
variable {X : Type*} {n : ℕ}

/-- The attainable profile obtained by adjoining category a to an n-record profile. -/
def countExtend (c : DatasetCountProfile X n) (a : X) : DatasetCountProfile X (n + 1) :=
  datasetCountProfile (Fin.cons a (countRepresentative c))

/-- Adjoining a record increments exactly its own category, including all zero cells. -/
theorem countExtend_coordinate [DecidableEq X] (c : DatasetCountProfile X n) (a x : X) :
    (countExtend c a).val x = c.val x + if a = x then 1 else 0 := by
  classical
  change datasetCounts (Fin.cons a (countRepresentative c)) x = _
  rw [datasetCounts_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← datasetCounts_eq_sum, countRepresentative_counts]
  omega

/-- Different extensions of one profile are realized by a single record replacement. -/
theorem countExtend_adjacent (c : DatasetCountProfile X n) {a b : X} (hab : a ≠ b) :
    CountAdjacent (countExtend c a) (countExtend c b) := by
  refine ⟨Fin.cons a (countRepresentative c), Fin.cons b (countRepresentative c), ?_, rfl, rfl⟩
  refine ⟨0, by simpa, ?_⟩
  intro i hi
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  simp

/-- The source category in its extension is nonempty. -/
theorem countExtend_pos (c : DatasetCountProfile X n) (a : X) : 0 < (countExtend c a).val a := by
  classical
  rw [countExtend_coordinate]
  simp

/-- The previous count-shift and the new star-family extension are the same actual profile. -/
theorem countExtend_shift [DecidableEq X] (c : DatasetCountProfile X n) {a b : X} (hab : a ≠ b) :
    countShift (countExtend c a) a b hab (countExtend_pos c a) = countExtend c b := by
  apply Subtype.ext
  funext x
  have h := countShift_balance (countExtend c a) a b hab (countExtend_pos c a) x
  rw [countExtend_coordinate] at h
  rw [countExtend_coordinate]
  simp only [eq_comm] at h
  omega


/-- Inserting a record at any position has the same exact effect on category counts. -/
theorem datasetCounts_insertNth [DecidableEq X] (S : Dataset X n) (a x : X) (i : Fin (n + 1)) :
    datasetCounts (Fin.insertNth i a S) x = datasetCounts S x + if a = x then 1 else 0 := by
  classical
  simp only [datasetCounts_eq_sum]
  have he : (fun j => if Fin.insertNth (α := fun _ => X) i a S j = x then (1 : ℕ) else 0) =
      Fin.insertNth i (if a = x then 1 else 0) (fun j => if S j = x then 1 else 0) := by
    apply Fin.eq_insertNth_iff.mpr
    constructor
    · simp
    · funext j; simp [Fin.removeNth]
  rw [he, Fin.sum_insertNth]
  omega

/-- Count extension is injective, by cancellation of the added indicator. -/
theorem countExtend_injective (a : X) : Function.Injective (fun c : DatasetCountProfile X n => countExtend c a) := by
  classical
  intro c c' h
  apply Subtype.ext
  funext x
  have he := congrArg (fun m => m.val x) h
  simp only [countExtend_coordinate] at he
  omega

/-- Deleting a marked record from an extended profile recovers the background profile. -/
theorem countExtend_remove [DecidableEq X] (c : DatasetCountProfile X n) (a : X)
    (S : Dataset X (n + 1)) (i : Fin (n + 1))
    (hc : datasetCountProfile S = countExtend c a) (hi : S i = a) :
    datasetCountProfile (Fin.removeNth i S) = c := by
  apply Subtype.ext
  funext x
  have h := datasetCounts_insertNth (Fin.removeNth i S) (S i) x i
  rw [Fin.insertNth_self_removeNth, hi] at h
  have he := congrArg (fun m => m.val x) hc
  change datasetCounts S x = _ at he
  rw [countExtend_coordinate] at he
  change datasetCounts (Fin.removeNth i S) x = _
  omega

/-- Marking an insertion position is equivalent to marking the added category in a full sample. -/
def markedCountExtendEquiv [Fintype X] [DecidableEq X] (c : DatasetCountProfile X n) (a : X) :
    ({S : Dataset X n // datasetCountProfile S = c} × Fin (n + 1)) ≃
      MarkedCountSample (countExtend c a) a where
  toFun z := ⟨(Fin.insertNth z.2 a z.1.val, z.2), by
    constructor
    · apply Subtype.ext
      funext x
      change datasetCounts (Fin.insertNth z.2 a z.1.val) x = _
      rw [datasetCounts_insertNth, countExtend_coordinate]
      have h := congrArg (fun m => m.val x) z.1.property
      exact congrArg (fun k => k + if a = x then 1 else 0) h
    · simp⟩
  invFun z := (⟨Fin.removeNth z.val.2 z.val.1,
    countExtend_remove c a z.val.1 z.val.2 z.property.1 z.property.2⟩, z.val.2)
  left_inv z := by
    apply Prod.ext
    · apply Subtype.ext; simp
    · rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change Fin.insertNth z.val.2 a (Fin.removeNth z.val.2 z.val.1) = z.val.1
      simpa only [z.property.2] using Fin.insertNth_self_removeNth z.val.2 z.val.1
    · rfl

/-- Exact multiplicity relation between successive sample sizes. -/
theorem countMultiplicity_extend [Fintype X] [DecidableEq X] (c : DatasetCountProfile X n) (a : X) :
    countMultiplicity (countExtend c a) * (c.val a + 1) = (n + 1) * countMultiplicity c := by
  have h := Fintype.card_congr (markedCountExtendEquiv c a)
  rw [Fintype.card_prod, Fintype.card_fin, markedCountSample_card, countExtend_coordinate] at h
  simpa [countMultiplicity, mul_comm] using h.symm


/-- Every positive-cell profile has a unique background obtained by removing that category. -/
theorem countExtend_surjective (a : X) :
    Function.Surjective (fun c : DatasetCountProfile X n =>
      (⟨countExtend c a, countExtend_pos c a⟩ : {m : DatasetCountProfile X (n + 1) // 0 < m.val a})) := by
  classical
  intro m
  let S := countRepresentative m.val
  obtain ⟨i, hi⟩ := (datasetCounts_pos_iff S a).mp (by
    simpa only [S, countRepresentative_counts] using m.property)
  refine ⟨datasetCountProfile (Fin.removeNth i S), ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have h := datasetCounts_insertNth (Fin.removeNth i S) (S i) x i
  rw [Fin.insertNth_self_removeNth, hi] at h
  rw [countExtend_coordinate]
  change datasetCounts (Fin.removeNth i S) x + (if a = x then 1 else 0) = _
  rw [← h]
  exact congrFun (countRepresentative_counts m.val) x

/-- Extension parametrizes exactly the nonempty-category region of the next count lattice. -/
def countExtendEquiv (a : X) : DatasetCountProfile X n ≃
    {m : DatasetCountProfile X (n + 1) // 0 < m.val a} :=
  Equiv.ofBijective (fun c => ⟨countExtend c a, countExtend_pos c a⟩)
    ⟨fun _ _ h => countExtend_injective a (congrArg Subtype.val h), countExtend_surjective a⟩

/-- The count monomial gains exactly the added category's weight. -/
theorem countMonomial_extend [Fintype X] [DecidableEq X]
    (w : X → ℝ) (c : DatasetCountProfile X n) (a : X) :
    (∏ x, w x ^ (countExtend c a).val x) = w a * ∏ x, w x ^ c.val x := by
  change (∏ x, w x ^ datasetCounts (Fin.cons a (countRepresentative c)) x) = _
  rw [← dataset_weight_product, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [dataset_weight_product, countRepresentative_counts]

/-- Balanced actual-mass identity between successive categorical count experiments. -/
theorem categoricalCount_mass_extend {d : ℕ} (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Option (Fin d)) :
    (iidCountLaw (categoricalLaw q) (n + 1) {countExtend c a}).toReal * ((c.val a : ℝ) + 1) =
      (n + 1 : ℝ) * categoricalWeight q.val a * (iidCountLaw (categoricalLaw q) n {c}).toReal := by
  classical
  have hm : (countMultiplicity (countExtend c a) : ℝ) * ((c.val a : ℝ) + 1) =
      (n + 1 : ℝ) * (countMultiplicity c : ℝ) := by
    exact_mod_cast countMultiplicity_extend c a
  rw [categoricalCount_mass, categoricalCount_mass, countMonomial_extend]
  calc
    _ = ((countMultiplicity (countExtend c a) : ℝ) * ((c.val a : ℝ) + 1)) *
        categoricalWeight q.val a * ∏ x, categoricalWeight q.val x ^ c.val x := by ring
    _ = _ := by rw [hm]; ring

/-- The actual extension probability ratio, retaining the positive denominator at a zero cell. -/
theorem categoricalCount_mass_extend_ratio {d : ℕ} (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Option (Fin d)) :
    (iidCountLaw (categoricalLaw q) (n + 1) {countExtend c a}).toReal =
      ((n + 1 : ℝ) * categoricalWeight q.val a / ((c.val a : ℝ) + 1)) *
        (iidCountLaw (categoricalLaw q) n {c}).toReal := by
  have hd : (c.val a : ℝ) + 1 ≠ 0 := by positivity
  apply (mul_right_cancel₀ hd)
  have he := categoricalCount_mass_extend q c a
  calc
    _ = _ := he
    _ = _ := by field_simp

/-- Exact weighted change of variables from the positive-cell region to the background law. -/
theorem categoricalCount_extend_sum {d : ℕ} (q : CategoricalParameter d) (a : Option (Fin d))
    (f : DatasetCountProfile (Option (Fin d)) (n + 1) → ℝ) :
    (∑ m : {m : DatasetCountProfile (Option (Fin d)) (n + 1) // 0 < m.val a},
      (iidCountLaw (categoricalLaw q) (n + 1) {m.val}).toReal * f m.val) =
    ∑ c : DatasetCountProfile (Option (Fin d)) n,
      (iidCountLaw (categoricalLaw q) n {c}).toReal *
        ((n + 1 : ℝ) * categoricalWeight q.val a / ((c.val a : ℝ) + 1)) * f (countExtend c a) := by
  classical
  rw [← (countExtendEquiv (n := n) a).sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  change (iidCountLaw (categoricalLaw q) (n + 1) {countExtend c a}).toReal * f (countExtend c a) = _
  rw [categoricalCount_mass_extend_ratio]
  ring

end FormalDP
end

end
