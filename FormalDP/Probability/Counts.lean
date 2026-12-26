import FormalDP.Probability.Datasets
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import FormalDP.Probability.IID
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Probability / Counts

Count profiles describe permutation orbits and the effect of replacing one record.
-/

section

/-! Exact count profiles and permutation orbits for `lem:trans-symmetrization`. -/
noncomputable section
open scoped BigOperators
namespace FormalDP
variable {X : Type*} {n : ℕ}

/-- Counts of all categories, including the baseline category. -/
def datasetCounts (S : Dataset X n) (x : X) : ℕ := by
  classical
  exact Fintype.card {i // S i = x}

/-- Category counts are the sum of their record indicators. -/
theorem datasetCounts_eq_sum [DecidableEq X] (S : Dataset X n) (x : X) :
    datasetCounts S x = ∑ i, if S i = x then 1 else 0 := by
  classical
  rw [datasetCounts, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The full count vector has total mass equal to the sample size. -/
theorem datasetCounts_sum [Fintype X] (S : Dataset X n) :
    ∑ x, datasetCounts S x = n := by
  classical
  simp_rw [datasetCounts_eq_sum]
  rw [Finset.sum_comm]
  simp

/-- A record replacement removes its old indicator and adds the new one.
The balanced natural-number identity also covers zero cell counts exactly. -/
theorem datasetCounts_update [DecidableEq X] (S : Dataset X n) (i : Fin n) (y x : X) :
    datasetCounts (Function.update S i y) x + (if S i = x then 1 else 0) =
      datasetCounts S x + (if y = x then 1 else 0) := by
  classical
  simp only [datasetCounts_eq_sum]
  have he : (fun j => if Function.update S i y j = x then (1 : ℕ) else 0) =
      Function.update (fun j => if S j = x then 1 else 0) i (if y = x then 1 else 0) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

/-- Reindexing preserves exact replacement adjacency. -/
theorem Adjacent.permute {S T : Dataset X n} (h : Adjacent S T)
    (σ : Equiv.Perm (Fin n)) : Adjacent (S ∘ σ) (T ∘ σ) := by
  obtain ⟨i, hi, hrest⟩ := h
  refine ⟨σ.symm i, by simpa using hi, ?_⟩
  intro j hj
  apply hrest
  intro he
  exact hj (σ.injective (by simpa using he))

/-- Permuting records leaves every category count unchanged. -/
theorem datasetCounts_permute (S : Dataset X n) (σ : Equiv.Perm (Fin n)) :
    datasetCounts (S ∘ σ) = datasetCounts S := by
  classical
  funext x
  exact Fintype.card_congr (σ.subtypeEquiv (fun i => by rfl))

/-- Equality of count vectors is exactly membership in the same permutation orbit. -/
theorem datasetCounts_eq_iff (S T : Dataset X n) :
    datasetCounts S = datasetCounts T ↔ ∃ σ : Equiv.Perm (Fin n), T ∘ σ = S := by
  classical
  constructor
  · intro h
    let e (x : X) : {i // S i = x} ≃ {i // T i = x} :=
      Fintype.equivOfCardEq (congrFun h x)
    exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩
  · rintro ⟨σ, rfl⟩
    exact datasetCounts_permute T σ

/-- Only attainable profiles are needed as inputs to the count channel. -/
abbrev DatasetCountProfile (X : Type*) (n : ℕ) :=
  {c : X → ℕ // c ∈ Set.range (datasetCounts (X := X) (n := n))}

/-- The actual full count profile of an ordered dataset. -/
def datasetCountProfile (S : Dataset X n) : DatasetCountProfile X n :=
  ⟨datasetCounts S, S, rfl⟩

/-- Select one representative of an attainable count profile, independently of any parameter. -/
def countRepresentative (c : DatasetCountProfile X n) : Dataset X n :=
  Classical.choose c.property

/-- Representatives have exactly the specified full count vector. -/
theorem countRepresentative_counts (c : DatasetCountProfile X n) :
    datasetCounts (countRepresentative c) = c.val := Classical.choose_spec c.property

/-- Two count profiles are neighbors when a single replacement realizes their difference. -/
def CountAdjacent (c c' : DatasetCountProfile X n) : Prop :=
  ∃ S T : Dataset X n, Adjacent S T ∧ datasetCountProfile S = c ∧ datasetCountProfile T = c'

/-- Attainable profiles form a finite space whenever the observation alphabet is finite. -/
instance datasetCountProfile_finite [Finite X] : Finite (DatasetCountProfile X n) := by
  letI : Fintype X := Fintype.ofFinite X
  exact Finite.of_surjective datasetCountProfile (fun c =>
    ⟨countRepresentative c, Subtype.ext (countRepresentative_counts c)⟩)

noncomputable instance datasetCountProfile_fintype [Fintype X] :
    Fintype (DatasetCountProfile X n) := Fintype.ofFinite _

/-- A cell count never exceeds the total number of records. -/
theorem datasetCounts_le (S : Dataset X n) (a : X) : datasetCounts S a ≤ n := by
  classical
  simpa [datasetCounts] using Fintype.card_subtype_le (fun i : Fin n => S i = a)

/-- Reversing the witnessing record replacement reverses count adjacency. -/
theorem CountAdjacent.symm {c c' : DatasetCountProfile X n} (h : CountAdjacent c c') :
    CountAdjacent c' c := by
  obtain ⟨S, T, hST, hS, hT⟩ := h
  exact ⟨T, S, hST.symm, hT, hS⟩

end FormalDP
end

end

section

/-! The count-vector distance of one replacement.  This is the finite
alphabet identity used by the DP lower-bound proof: a single replacement
changes one cell mass by `-1` and another by `+1`, so the half-L1 distance of
the full count vectors is exactly one. -/
noncomputable section
open scoped BigOperators
namespace FormalDP

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- Half the L1 distance between two attainable full count profiles. -/
def countProfileHalfL1 (c c' : DatasetCountProfile X n) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |(c.val x : ℝ) - (c'.val x : ℝ)|

omit [Fintype X] in
private theorem countProfileHalfL1_update_point (a b x : X) (hab : a ≠ b) :
    |(if b = x then (1 : ℝ) else 0) - (if a = x then 1 else 0)| =
      (if x = b then (1 : ℝ) else if x = a then 1 else 0) := by
  by_cases hbx : b = x
  · have hax : ¬ a = x := by
      intro hax
      exact hab (hax.trans hbx.symm)
    simp [hbx, hax]
  · by_cases hax : a = x
    · simp [hbx, hax]
    · have hxb : ¬ x = b := fun h => hbx h.symm
      have hxa : ¬ x = a := fun h => hax h.symm
      simp [hbx, hax, hxb, hxa]

private theorem countProfileHalfL1_update_sum (a b : X) (hab : a ≠ b) :
    (∑ x : X, |(if b = x then (1 : ℝ) else 0) -
      (if a = x then 1 else 0)|) = 2 := by
  calc
    _ = ∑ x : X, (if x = b then (1 : ℝ) else if x = a then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact countProfileHalfL1_update_point a b x hab
    _ = ∑ x : X, ((if x = b then (1 : ℝ) else 0) +
        (if x = a then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hba : b ≠ a := hab.symm
      by_cases hxb : x = b <;> by_cases hxa : x = a <;>
        simp [hxb, hxa, hab, hba]
    _ = 2 := by
      rw [Finset.sum_add_distrib]
      simp [eq_comm]
      norm_num

/-- A single record replacement has full count-profile half-L1 distance one. -/
theorem countProfileHalfL1_dataset_eq_one_of_adjacent
    (S T : Dataset X n) (hST : Adjacent S T) :
    countProfileHalfL1 (datasetCountProfile S) (datasetCountProfile T) = 1 := by
  obtain ⟨i, y, hy, rfl⟩ := (adjacent_iff_update S T).mp hST
  unfold countProfileHalfL1
  change (1 / 2 : ℝ) * ∑ x, |(datasetCounts S x : ℝ) -
    (datasetCounts (Function.update S i y) x : ℝ)| = 1
  have hcoord (x : X) :
      ((datasetCounts (Function.update S i y) x : ℕ) : ℝ) -
          (datasetCounts S x : ℝ) =
        (if y = x then (1 : ℝ) else 0) - (if S i = x then 1 else 0) := by
    have h := datasetCounts_update S i y x
    have h' := congrArg (fun k : ℕ => (k : ℝ)) h
    norm_num [Nat.cast_add] at h'
    linarith
  have hsum :
      (∑ x : X, |(datasetCounts (Function.update S i y) x : ℝ) -
        (datasetCounts S x : ℝ)|) = 2 := by
    calc
      _ = ∑ x : X, |(if y = x then (1 : ℝ) else 0) -
          (if S i = x then 1 else 0)| := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hcoord]
      _ = 2 := countProfileHalfL1_update_sum (S i) y hy.symm
  have hsum' :
      (∑ x : X, |(datasetCounts S x : ℝ) -
        (datasetCounts (Function.update S i y) x : ℝ)|) = 2 := by
    simpa only [abs_sub_comm] using hsum
  rw [hsum']
  norm_num

/-- The preceding identity descends to the attainable count-profile space. -/
theorem countProfileHalfL1_eq_one_of_adjacent
    {c c' : DatasetCountProfile X n} (hcc : CountAdjacent c c') :
    countProfileHalfL1 c c' = 1 := by
  obtain ⟨S, T, hST, rfl, rfl⟩ := hcc
  exact countProfileHalfL1_dataset_eq_one_of_adjacent S T hST

end FormalDP
end

end

section

/-! The actual finite-alphabet count experiment. Its probability law is independent
of privacy; count channels use this module without defining model objects themselves. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X] {n : ℕ}

/-- The actual count distribution is the pushforward of the iid sample law. -/
def iidCountLaw (P : Measure X) (n : ℕ) : Measure (DatasetCountProfile X n) :=
  (iidLaw P n).map datasetCountProfile

instance iidCountLaw_isProbability (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (iidCountLaw P n) := by
  unfold iidCountLaw
  infer_instance

/-- Number of ordered datasets with a specified attainable count profile. -/
def countMultiplicity (c : DatasetCountProfile X n) : ℕ :=
  Fintype.card {S : Dataset X n // datasetCountProfile S = c}

omit [MeasurableSingletonClass X] in
/-- Grouping the iid singleton product by categories gives the count monomial. -/
theorem iidLaw_singleton_counts (P : Measure X) [IsProbabilityMeasure P] (S : Dataset X n) :
    iidLaw P n {S} = ∏ a, (P {a}) ^ datasetCounts S a := by
  classical
  rw [iidLaw, Measure.pi_singleton]
  rw [← Fintype.prod_fiberwise S (fun i => P {S i})]
  apply Finset.prod_congr rfl
  intro a _
  calc
    _ = ∏ _ : {i // S i = a}, P {a} := Finset.prod_congr rfl (fun i _ => by rw [i.property])
    _ = _ := by simp [datasetCounts]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- Every attainable count profile has at least one ordered realization. -/
theorem countMultiplicity_pos (c : DatasetCountProfile X n) : 0 < countMultiplicity c := by
  classical
  apply Fintype.card_pos_iff.mpr
  exact ⟨countRepresentative c, Subtype.ext (countRepresentative_counts c)⟩

/-- Exact count mass under the actual iid law: multiplicity times its probability monomial. -/
theorem iidCountLaw_singleton (P : Measure X) [IsProbabilityMeasure P]
    (c : DatasetCountProfile X n) :
    iidCountLaw P n {c} = (countMultiplicity c : ENNReal) * ∏ a, (P {a}) ^ c.val a := by
  classical
  rw [iidCountLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton c)]
  have he : datasetCountProfile ⁻¹' {c} =
      (↑(Finset.univ.filter (fun S : Dataset X n => datasetCountProfile S = c)) : Set (Dataset X n)) := by
    ext S
    simp
  rw [he, ← sum_measure_singleton]
  have hs : ∀ S ∈ Finset.univ.filter (fun S : Dataset X n => datasetCountProfile S = c),
      iidLaw P n {S} = ∏ a, (P {a}) ^ c.val a := by
    intro S hS
    have hc := congrArg Subtype.val (Finset.mem_filter.mp hS).2
    rw [iidLaw_singleton_counts]
    simpa only [datasetCountProfile] using congrArg (fun t : X → ℕ => ∏ a, (P {a}) ^ t a) hc
  rw [Finset.sum_congr rfl hs]
  simp [countMultiplicity, Fintype.card_subtype, nsmul_eq_mul]

end FormalDP
end

end

section

/-! Exact lattice shifts on attainable counts for `lem:trans-count-shift-identity`.
A shift is defined only when its source cell is nonempty. The inverse shifts the destination
cell back; no extension to negative or unattainable counts is used. -/
noncomputable section
namespace FormalDP
variable {X : Type*} [DecidableEq X] {n : ℕ}

omit [DecidableEq X] in
/-- A positive category count provides an actual record of that category. -/
theorem datasetCounts_pos_iff (S : Dataset X n) (a : X) :
    0 < datasetCounts S a ↔ ∃ i, S i = a := by
  classical
  simp [datasetCounts, Fintype.card_pos_iff]

/-- Transferring one record constructs an attainable adjacent count profile.
The balanced equation retains every zero-count endpoint without truncated subtraction. -/
theorem exists_countShift (c : DatasetCountProfile X n) (a b : X)
    (hab : a ≠ b) (ha : 0 < c.val a) :
    ∃ c' : DatasetCountProfile X n, CountAdjacent c c' ∧
      ∀ x, c'.val x + (if x = a then 1 else 0) =
        c.val x + (if x = b then 1 else 0) := by
  classical
  let S := countRepresentative c
  have hc : datasetCounts S = c.val := countRepresentative_counts c
  obtain ⟨i, hi⟩ := (datasetCounts_pos_iff S a).mp (by simpa [hc] using ha)
  let T := Function.update S i b
  refine ⟨datasetCountProfile T, ?_, ?_⟩
  · refine ⟨S, T, (adjacent_iff_update S T).mpr ⟨i, b, ?_, rfl⟩, ?_, rfl⟩
    · simpa [hi] using hab.symm
    · exact Subtype.ext hc
  · intro x
    simpa [datasetCountProfile, T, hi, hc, eq_comm] using datasetCounts_update S i b x

/-- The count shift, selected from an actual single-record replacement. -/
def countShift (c : DatasetCountProfile X n) (a b : X) (hab : a ≠ b)
    (ha : 0 < c.val a) : DatasetCountProfile X n :=
  (exists_countShift c a b hab ha).choose

theorem countShift_adjacent (c : DatasetCountProfile X n) (a b : X) (hab : a ≠ b)
    (ha : 0 < c.val a) : CountAdjacent c (countShift c a b hab ha) :=
  (exists_countShift c a b hab ha).choose_spec.1

theorem countShift_balance (c : DatasetCountProfile X n) (a b : X) (hab : a ≠ b)
    (ha : 0 < c.val a) (x : X) :
    (countShift c a b hab ha).val x + (if x = a then 1 else 0) =
      c.val x + (if x = b then 1 else 0) :=
  (exists_countShift c a b hab ha).choose_spec.2 x

/-- The destination is positive after the transfer, so the reverse shift always exists. -/
theorem countShift_target_pos (c : DatasetCountProfile X n) (a b : X) (hab : a ≠ b)
    (ha : 0 < c.val a) : 0 < (countShift c a b hab ha).val b := by
  have h := countShift_balance c a b hab ha b
  simp only [hab.symm, ↓reduceIte, Nat.add_zero] at h
  omega

/-- Reversing the transfer recovers the exact original attainable profile. -/
theorem countShift_reverse (c : DatasetCountProfile X n) (a b : X) (hab : a ≠ b)
    (ha : 0 < c.val a) :
    countShift (countShift c a b hab ha) b a hab.symm
      (countShift_target_pos c a b hab ha) = c := by
  apply Subtype.ext
  funext x
  have h₁ := countShift_balance c a b hab ha x
  have h₂ := countShift_balance (countShift c a b hab ha) b a hab.symm
    (countShift_target_pos c a b hab ha) x
  omega

/-- Exact change of variables between the two nonempty-cell regions of the count lattice. -/
def countShiftEquiv (a b : X) (hab : a ≠ b) :
    {c : DatasetCountProfile X n // 0 < c.val a} ≃
      {c : DatasetCountProfile X n // 0 < c.val b} where
  toFun c := ⟨countShift c.val a b hab c.property,
    countShift_target_pos c.val a b hab c.property⟩
  invFun c := ⟨countShift c.val b a hab.symm c.property,
    countShift_target_pos c.val b a hab.symm c.property⟩
  left_inv c := Subtype.ext (countShift_reverse c.val a b hab c.property)
  right_inv c := Subtype.ext (countShift_reverse c.val b a hab.symm c.property)

/-- Real coordinates change by exactly the two category indicators. -/
theorem countShift_real_coordinates (c : DatasetCountProfile X n) (a b : X) (hab : a ≠ b)
    (ha : 0 < c.val a) (x : X) :
    ((countShift c a b hab ha).val x : ℝ) =
      (c.val x : ℝ) + (if x = b then 1 else 0) - (if x = a then 1 else 0) := by
  have h := countShift_balance c a b hab ha x
  have hr : ((countShift c a b hab ha).val x : ℝ) + (if x = a then 1 else 0) =
      (c.val x : ℝ) + (if x = b then 1 else 0) := by exact_mod_cast h
  linarith

/-- Lattice change of variables for finite sums, with both boundary regions explicit. -/
theorem countShift_sum [Fintype (DatasetCountProfile X n)]
    (a b : X) (hab : a ≠ b) (f : DatasetCountProfile X n → ℝ) :
    (∑ c : {c : DatasetCountProfile X n // 0 < c.val a},
      f (countShift c.val a b hab c.property)) =
    ∑ c : {c : DatasetCountProfile X n // 0 < c.val b}, f c.val :=
  Equiv.sum_comp (countShiftEquiv a b hab) (fun c => f c.val)

end FormalDP
end

end

section

/-! Concentration for the actual iid count law, obtained from independent bounded indicators. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]

/-- Every centered category count is sub-Gaussian with variance proxy n/4. -/
theorem iidCountLaw_subgaussian (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) (a : X) :
    HasSubgaussianMGF
      (fun c : DatasetCountProfile X n => (c.val a : ℝ) - (n : ℝ) * P.real {a})
      ((n : ℝ≥0) / 4) (iidCountLaw P n) := by
  classical
  let f : X → ℝ := fun x => if x = a then 1 else 0
  have hm : Measurable f := measurable_of_countable _
  have hf : (∫ x, f x ∂P) = P.real {a} := by
    have he : f = Set.indicator {a} (fun _ => (1 : ℝ)) := by
      funext x; simp [f, Set.indicator]
    rw [he, integral_indicator (measurableSet_singleton a)]
    simp [measureReal_def]
  have hb := hasSubgaussianMGF_of_mem_Icc (μ := P) hm.aemeasurable
    (a := 0) (b := 1) (ae_of_all _ (fun x => by dsimp [f]; split <;> norm_num))
  rw [hf] at hb
  have hb' : HasSubgaussianMGF (fun x => f x - P.real {a}) (1 / 4) P := by
    convert hb using 1; norm_num
  have hi : iIndepFun (fun i : Fin n => fun S : Dataset X n => f (S i) - P.real {a})
      (iidLaw P n) :=
    iIndepFun_pi (fun _ => (hm.sub_const _).aemeasurable)
  have hlocal (i : Fin n) : HasSubgaussianMGF
      (fun S : Dataset X n => f (S i) - P.real {a}) (1 / 4) (iidLaw P n) := by
    have hh : HasSubgaussianMGF (fun x => f x - P.real {a}) (1 / 4)
        ((iidLaw P n).map (fun S => S i)) := by rw [iidLaw_coordinate]; exact hb'
    exact HasSubgaussianMGF.of_map (μ := iidLaw P n) (Y := fun S => S i) (X := fun x => f x - P.real {a})
      (measurable_pi_apply i).aemeasurable hh
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hi
    (s := Finset.univ) (c := fun _ => 1 / 4) (fun i _ => hlocal i)
  have he (S : Dataset X n) :
      (∑ i : Fin n, (f (S i) - P.real {a})) =
        (datasetCounts S a : ℝ) - (n : ℝ) * P.real {a} := by
    simp [Finset.sum_sub_distrib, f, datasetCounts, Fintype.card_subtype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hs' : HasSubgaussianMGF
      (fun S : Dataset X n => (datasetCounts S a : ℝ) - (n : ℝ) * P.real {a})
      ((n : ℝ≥0) / 4) (iidLaw P n) := by
    convert hs.congr (ae_of_all _ he) using 1; ring
  refine ⟨?_, ?_⟩
  · intro t
    exact (integrable_map_measure
      (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable datasetCountProfile).aemeasurable).mpr (hs'.integrable_exp_mul t)
  · intro t
    change (∫ c, Real.exp (t * ((c.val a : ℝ) - (n : ℝ) * P.real {a})) ∂(iidLaw P n).map datasetCountProfile) ≤ _
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    exact hs'.mgf_le t

/-- Two-sided Hoeffding bound for one category in the actual count experiment.
The statement includes empty samples and zero-probability categories. -/
theorem iidCountLaw_abs_tail (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) (a : X)
    {t : ℝ} (ht : 0 ≤ t) :
    (iidCountLaw P n).real {c | t ≤ |(c.val a : ℝ) - (n : ℝ) * P.real {a}|} ≤
      2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  let f : DatasetCountProfile X n → ℝ := fun c => (c.val a : ℝ) - (n : ℝ) * P.real {a}
  have h := iidCountLaw_subgaussian P n a
  have hp := h.measure_ge_le ht
  have hm := h.neg.measure_ge_le ht
  have he : {c | t ≤ |f c|} = {c | t ≤ f c} ∪ {c | t ≤ -f c} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  change (iidCountLaw P n).real {c | t ≤ |f c|} ≤ _
  rw [he]
  calc
    _ ≤ (iidCountLaw P n).real {c | t ≤ f c} +
        (iidCountLaw P n).real {c | t ≤ -f c} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (((n : ℝ≥0) / 4 : ℝ≥0) : ℝ))) +
        Real.exp (-t ^ 2 / (2 * (((n : ℝ≥0) / 4 : ℝ≥0) : ℝ))) := add_le_add hp hm
    _ = _ := by
      push_cast
      have he : -t ^ 2 / (2 * ((n : ℝ) / 4)) = -2 * t ^ 2 / (n : ℝ) := by ring
      rw [he]
      ring

/-- A simultaneous count-deviation bound, uniform in the underlying category probabilities. -/
theorem iidCountLaw_max_tail (P : Measure X) [IsProbabilityMeasure P] (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (iidCountLaw P n).real {c | ∃ a, t ≤ |(c.val a : ℝ) - (n : ℝ) * P.real {a}|} ≤
      2 * (Fintype.card X : ℝ) * Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  have he : {c : DatasetCountProfile X n | ∃ a, t ≤ |(c.val a : ℝ) - (n : ℝ) * P.real {a}|} =
      ⋃ a, {c | t ≤ |(c.val a : ℝ) - (n : ℝ) * P.real {a}|} := by ext c; simp
  rw [he]
  calc
    _ ≤ ∑ a, (iidCountLaw P n).real {c | t ≤ |(c.val a : ℝ) - (n : ℝ) * P.real {a}|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : X, 2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) :=
      Finset.sum_le_sum (fun a _ => iidCountLaw_abs_tail P n a ht)
    _ = _ := by simp; ring

/-- Bounded observables have exponentially small integrals on the count tail. -/
theorem iidCountLaw_tail_integral_le (P : Measure X) [IsProbabilityMeasure P] (n : ℕ)
    (f : DatasetCountProfile X n → ℝ) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hf : ∀ c, |f c| ≤ C) :
    |∫ c in {c | ∃ a, t ≤ |(c.val a : ℝ) - (n : ℝ) * P.real {a}|}, f c ∂iidCountLaw P n| ≤
      C * (2 * (Fintype.card X : ℝ) * Real.exp (-2 * t ^ 2 / (n : ℝ))) := by
  have h := norm_integral_le_of_norm_le_const
    (μ := (iidCountLaw P n).restrict {c | ∃ a, t ≤ |(c.val a : ℝ) - (n : ℝ) * P.real {a}|})
    (f := f) (ae_of_all _ (fun c => by simpa only [Real.norm_eq_abs] using hf c))
  rw [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_left (iidCountLaw_max_tail P n ht) hC)

end FormalDP
end

end

section

/-! Finite input kernels: sectionwise integrability and exact joint integral expansion. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace FormalDP
variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] (P : Measure X) [IsFiniteMeasure P]
  (K : Kernel X Y) [IsMarkovKernel K]

/-- On a finite input space, measurable integrable sections yield an integrable joint function. -/
theorem finiteKernel_integrable (f : X × Y → ℝ)
    (hm : ∀ x, Measurable (fun y => f (x, y)))
    (hi : ∀ x, Integrable (fun y => f (x, y)) (K x)) : Integrable f (P ⊗ₘ K) := by
  apply (Measure.integrable_compProd_iff
    (measurable_from_prod_countable_right hm).aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall hi, ?_⟩
  exact ((SimpleFunc.ofFinite (fun x => ∫ y, ‖f (x, y)‖ ∂(K x))).memLp_of_isFiniteMeasure 1 P).integrable le_rfl

/-- Exact finite expansion of a genuine joint integral; all integrability is derived sectionwise. -/
theorem finiteKernel_integral (f : X × Y → ℝ)
    (hm : ∀ x, Measurable (fun y => f (x, y)))
    (hi : ∀ x, Integrable (fun y => f (x, y)) (K x)) :
    (∫ z, f z ∂(P ⊗ₘ K)) = ∑ x, (P {x}).toReal * ∫ y, f (x, y) ∂(K x) := by
  rw [Measure.integral_compProd (finiteKernel_integrable P K f hm hi)]
  have hf : Integrable (fun x => ∫ y, f (x, y) ∂(K x)) P :=
    ((SimpleFunc.ofFinite (fun x => ∫ y, f (x, y) ∂(K x))).memLp_of_isFiniteMeasure 1 P).integrable le_rfl
  simpa only [smul_eq_mul, measureReal_def] using integral_fintype hf

end FormalDP
end

end
