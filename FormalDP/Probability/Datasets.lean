import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Card

/-!
# Probability / Datasets

Replacement paths connect datasets through adjacent pairs, one changed record at a time.
-/

section

namespace FormalDP
abbrev Dataset (X : Type*) (n : ℕ) := Fin n → X

end FormalDP

namespace FormalDP
variable {X : Type*} {n : ℕ}

/-- Number of differing records in two ordered datasets. -/
noncomputable def datasetChangeCount (S T : Dataset X n) : ℕ := by
  classical
  exact Fintype.card {i // S i ≠ T i}

theorem datasetChangeCount_symm (S T : Dataset X n) :
    datasetChangeCount S T = datasetChangeCount T S := by
  classical
  unfold datasetChangeCount
  simp only [ne_comm]

@[simp] theorem datasetChangeCount_self (S : Dataset X n) :
    datasetChangeCount S S = 0 := by
  simp [datasetChangeCount]

theorem datasetChangeCount_le (S T : Dataset X n) : datasetChangeCount S T ≤ n := by
  classical
  simpa [datasetChangeCount] using Fintype.card_subtype_le (fun i => S i ≠ T i)
end FormalDP

end

section

/-! Record-replacement adjacency from `def:zcdp`.
Datasets have a fixed size; adjacency means exactly one differing record. -/
namespace FormalDP
variable {X : Type*} {n : ℕ}

def Adjacent (S T : Dataset X n) : Prop :=
  ∃ i, S i ≠ T i ∧ ∀ j, j ≠ i → S j = T j

def AtMostOneChange (S T : Dataset X n) : Prop :=
  ∀ i j, S i ≠ T i → S j ≠ T j → i = j

theorem Adjacent.symm {S T : Dataset X n} (h : Adjacent S T) : Adjacent T S := by
  obtain ⟨i, hi, hrest⟩ := h
  exact ⟨i, hi.symm, fun j hj => (hrest j hj).symm⟩

theorem not_adjacent_self (S : Dataset X n) : ¬ Adjacent S S := by
  rintro ⟨i, hi, _⟩
  exact hi rfl

theorem adjacent_ne {S T : Dataset X n} (h : Adjacent S T) : S ≠ T := by
  intro he
  subst T
  exact not_adjacent_self S h

/-- A replacement in a concatenated dataset changes exactly one of the two
blocks. The other block, including an empty block, is unchanged. -/
theorem adjacent_split_blocks {n₁ n₂ : ℕ} {S T : Dataset X (n₁ + n₂)}
    (h : Adjacent S T) :
    (Adjacent (fun i : Fin n₁ => S (i.castAdd n₂))
        (fun i : Fin n₁ => T (i.castAdd n₂)) ∧
      (fun i : Fin n₂ => S (i.natAdd n₁)) = (fun i : Fin n₂ => T (i.natAdd n₁))) ∨
    ((fun i : Fin n₁ => S (i.castAdd n₂)) = (fun i : Fin n₁ => T (i.castAdd n₂)) ∧
      Adjacent (fun i : Fin n₂ => S (i.natAdd n₁))
        (fun i : Fin n₂ => T (i.natAdd n₁))) := by
  obtain ⟨i, hi, hrest⟩ := h
  have hi' : (∃ j : Fin n₁, i = j.castAdd n₂) ∨
      (∃ j : Fin n₂, i = j.natAdd n₁) :=
    Fin.addCases (fun j => Or.inl ⟨j, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) i
  rcases hi' with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · refine Or.inl ⟨⟨j, hi, fun k hk => hrest _ ?_⟩, ?_⟩
    · intro he
      apply hk
      exact Fin.ext (congrArg (fun x : Fin (n₁ + n₂) => x.val) he)
    · funext k
      apply hrest
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
  · refine Or.inr ⟨?_, ⟨j, hi, fun k hk => hrest _ ?_⟩⟩
    · funext k
      apply hrest
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · intro he
      apply hk
      apply Fin.ext
      have := congrArg Fin.val he
      simp only [Fin.val_natAdd] at this
      omega

theorem not_adjacent_zero (S T : Dataset X 0) : ¬ Adjacent S T := by
  rintro ⟨i, _, _⟩
  exact Fin.elim0 i

theorem atMostOneChange_iff (S T : Dataset X n) :
    AtMostOneChange S T ↔ S = T ∨ Adjacent S T := by
  classical
  constructor
  · intro h
    by_cases he : S = T
    · exact Or.inl he
    · obtain ⟨i, hi⟩ := not_forall.mp (fun hp => he (funext hp))
      refine Or.inr ⟨i, hi, fun j hj => ?_⟩
      by_contra hne
      exact hj (h j i hne hi)
  · rintro (rfl | ⟨i, hi, hrest⟩)
    · intro i j hi
      exact (hi rfl).elim
    · intro j k hj hk
      have hji : j = i := by by_contra hne; exact hj (hrest j hne)
      have hki : k = i := by by_contra hne; exact hk (hrest k hne)
      exact hji.trans hki.symm

/-- Replacement representation, keeping the changed-value condition explicit. -/
theorem adjacent_iff_update (S T : Dataset X n) :
    Adjacent S T ↔ ∃ (i : Fin n) (x : X), x ≠ S i ∧ T = Function.update S i x := by
  classical
  constructor
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, T i, hi.symm, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj, (hrest j hj).symm]
  · rintro ⟨i, x, hx, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · simpa using hx.symm
    · intro j hj
      simp [Function.update_of_ne hj]

/-- Exact and at-most-one conventions agree for any reflexive comparison of output laws.
The reflexive hypothesis must later be proved for the chosen privacy divergence bound. -/
theorem adjacent_forall_iff_atMostOneChange (R : Dataset X n → Dataset X n → Prop)
    (hrefl : ∀ S, R S S) :
    (∀ S T, Adjacent S T → R S T) ↔ (∀ S T, AtMostOneChange S T → R S T) := by
  constructor
  · intro h S T hST
    rcases (atMostOneChange_iff S T).mp hST with rfl | ha
    · exact hrefl S
    · exact h S T ha
  · intro h S T hST
    exact h S T ((atMostOneChange_iff S T).mpr (Or.inr hST))
end FormalDP

end

namespace FormalDP
variable {X : Type*} {n : ℕ}

/-- Replace the first k records, retaining the original dataset size. -/
def replacementPath (S T : Dataset X n) (k : ℕ) : Dataset X n :=
  fun i => if i.val < k then T i else S i

@[simp] theorem replacementPath_zero (S T : Dataset X n) : replacementPath S T 0 = S := by
  funext i
  simp [replacementPath]

@[simp] theorem replacementPath_length (S T : Dataset X n) : replacementPath S T n = T := by
  funext i
  simp [replacementPath, i.isLt]

/-- Each path step changes at most one record, including repeated values and
steps beyond the dataset length. -/
theorem replacementPath_step (S T : Dataset X n) (k : ℕ) :
    AtMostOneChange (replacementPath S T k) (replacementPath S T (k + 1)) := by
  intro i j hi hj
  have changed (i : Fin n)
      (h : replacementPath S T k i ≠ replacementPath S T (k + 1) i) : i.val = k := by
    unfold replacementPath at h
    by_cases hlt : i.val < k
    · simp [hlt, Nat.lt_succ_of_lt hlt] at h
    · by_cases he : i.val < k + 1
      · omega
      · simp [hlt, he] at h
  exact Fin.ext ((changed i hi).trans (changed j hj).symm)

/-- Any reflexive transitive comparison valid for adjacent datasets extends to
all datasets of the same finite size. No nonempty record-space assumption is needed. -/
theorem relation_of_adjacent (R : Dataset X n → Dataset X n → Prop)
    (hrefl : ∀ S, R S S) (htrans : ∀ S T V, R S T → R T V → R S V)
    (hadj : ∀ S T, Adjacent S T → R S T) (S T : Dataset X n) : R S T := by
  have hstep := (adjacent_forall_iff_atMostOneChange R hrefl).mp hadj
  have hpath (k : ℕ) : R S (replacementPath S T k) := by
    induction k with
    | zero => simpa using hrefl S
    | succ k ih => exact htrans _ _ _ ih (hstep _ _ (replacementPath_step S T k))
  simpa using hpath n
end FormalDP
