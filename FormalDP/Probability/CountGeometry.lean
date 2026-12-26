import FormalDP.Probability.Counts

noncomputable section
open scoped BigOperators
namespace FormalDP
variable {X : Type*} [Fintype X] {n : ℕ}

/-- The total mass of a reachable finite count profile is its sample size. -/
theorem countProfile_sum (c : DatasetCountProfile X n) :
    ∑ x, c.val x = n := by
  rcases c.property with ⟨S, hS⟩
  simpa [hS] using datasetCounts_sum S

/-- The half-L1 distance on finite count profiles satisfies the triangle inequality. -/
theorem countProfileHalfL1_triangle (c c' c'' : DatasetCountProfile X n) :
    countProfileHalfL1 c c'' ≤
      countProfileHalfL1 c c' + countProfileHalfL1 c' c'' := by
  unfold countProfileHalfL1
  have hterm (x : X) :
      |(c.val x : ℝ) - c''.val x| ≤
        |(c.val x : ℝ) - c'.val x| +
          |(c'.val x : ℝ) - c''.val x| := by
    rw [show (c.val x : ℝ) - c''.val x =
      ((c.val x : ℝ) - c'.val x) + (c'.val x - c''.val x) by ring]
    exact abs_add_le _ _
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hterm x)
  rw [Finset.sum_add_distrib] at hsum
  nlinarith

/-- The half-L1 distance between two sample-size-`n` profiles is at most `n`. -/
theorem countProfileHalfL1_le_sampleSize (c c' : DatasetCountProfile X n) :
    countProfileHalfL1 c c' ≤ (n : ℝ) := by
  unfold countProfileHalfL1
  have hterm (x : X) :
      |(c.val x : ℝ) - c'.val x| ≤ (c.val x : ℝ) + c'.val x := by
    have hc : 0 ≤ (c.val x : ℝ) := by positivity
    have hc' : 0 ≤ (c'.val x : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hterm x)
  rw [Finset.sum_add_distrib] at hsum
  have hc := congrArg (fun z : ℕ => (z : ℝ)) (countProfile_sum c)
  have hc' := congrArg (fun z : ℕ => (z : ℝ)) (countProfile_sum c')
  norm_num [Nat.cast_sum] at hc hc'
  nlinarith

/-- A path of single replacements between attainable count profiles. -/
inductive CountProfileReach {X : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} : DatasetCountProfile X n → DatasetCountProfile X n → ℕ → Prop
  | refl (c : DatasetCountProfile X n) : CountProfileReach c c 0
  | step {c c' c'' : DatasetCountProfile X n} {r : ℕ} :
      CountAdjacent c c' → CountProfileReach c' c'' r →
        CountProfileReach c c'' (r + 1)

/-- Binary profiles can be joined in exactly their success-count difference
number of replacements. -/
theorem countProfileReach_bool_shortest
    {n : ℕ} (c c' : DatasetCountProfile Bool n) :
    CountProfileReach c c'
      (Int.natAbs ((c.val true : ℤ) - c'.val true)) := by
  have hprofile_eq : ∀ (u v : DatasetCountProfile Bool n),
      u.val true = v.val true → u = v := by
    intro u v huv
    apply Subtype.ext
    funext x
    cases x with
    | false =>
        have hu := countProfile_sum u
        have hv := countProfile_sum v
        simp at hu hv
        omega
    | true => exact huv
  have hnatAbs_sub_of_le : ∀ (a b : ℕ), a ≤ b →
      Int.natAbs ((a : ℤ) - b) = b - a := by
    intro a b hab
    have hnon : (0 : ℤ) ≤ (b : ℤ) - a := by omega
    have habs : ((Int.natAbs ((b : ℤ) - a) : ℕ) : ℤ) =
        (b : ℤ) - a := Int.natAbs_of_nonneg hnon
    have hcast : ((b - a : ℕ) : ℤ) = (b : ℤ) - a := by
      exact_mod_cast (Nat.cast_sub (R := ℤ) hab)
    have heq : (Int.natAbs ((b : ℤ) - a) : ℤ) = ((b - a : ℕ) : ℤ) :=
      habs.trans hcast.symm
    have habs' : Int.natAbs ((b : ℤ) - a) = b - a := by
      exact_mod_cast heq
    rw [show (a : ℤ) - b = -((b : ℤ) - a) by ring,
      Int.natAbs_neg, habs']
  have hnatAbs_sub_of_ge : ∀ (a b : ℕ), b ≤ a →
      Int.natAbs ((a : ℤ) - b) = a - b := by
    intro a b hba
    rw [show (a : ℤ) - b = -((b : ℤ) - a) by ring,
      Int.natAbs_neg, hnatAbs_sub_of_le b a hba]
  have go : ∀ (m : ℕ) (u v : DatasetCountProfile Bool n),
      Int.natAbs ((u.val true : ℤ) - v.val true) = m →
        CountProfileReach u v m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro u v huv
        by_cases hlt : u.val true < v.val true
        · have hle : u.val true ≤ v.val true := le_of_lt hlt
          have hfalse : 0 < u.val false := by
            have hu := countProfile_sum u
            have hv := countProfile_sum v
            simp at hu hv
            omega
          let w := countShift u false true (by decide) hfalse
          have hadj : CountAdjacent u w :=
            countShift_adjacent u false true (by decide) hfalse
          have hwtrue : w.val true = u.val true + 1 := by
            have hh := countShift_balance u false true (by decide) hfalse true
            simpa [w] using hh
          have hsub : Int.natAbs ((w.val true : ℤ) - v.val true) = m - 1 := by
            rw [hwtrue]
            have hle' : u.val true + 1 ≤ v.val true := by omega
            calc
              Int.natAbs (((u.val true + 1 : ℕ) : ℤ) - v.val true) =
                  v.val true - (u.val true + 1) :=
                hnatAbs_sub_of_le _ _ hle'
              _ = m - 1 := by
                rw [hnatAbs_sub_of_le _ _ hle] at huv
                omega
          have hltm : m - 1 < m := Nat.sub_lt (by omega) (by omega)
          convert CountProfileReach.step hadj (ih (m - 1) hltm w v hsub) using 1 <;>
            omega
        · by_cases hgt : v.val true < u.val true
          · have hle : v.val true ≤ u.val true := le_of_lt hgt
            have htrue : 0 < u.val true := by omega
            let w := countShift u true false (by decide) htrue
            have hadj : CountAdjacent u w :=
              countShift_adjacent u true false (by decide) htrue
            have hwtrue : w.val true + 1 = u.val true := by
              have hh := countShift_balance u true false (by decide) htrue true
              simpa [w] using hh
            have hsub : Int.natAbs ((w.val true : ℤ) - v.val true) = m - 1 := by
              have hw : w.val true = u.val true - 1 := by omega
              rw [hw]
              have hle' : v.val true ≤ u.val true - 1 := by omega
              calc
                Int.natAbs (((u.val true - 1 : ℕ) : ℤ) - v.val true) =
                    (u.val true - 1) - v.val true :=
                  hnatAbs_sub_of_ge _ _ hle'
                _ = m - 1 := by
                  rw [hnatAbs_sub_of_ge _ _ hle] at huv
                  omega
            have hltm : m - 1 < m := Nat.sub_lt (by omega) (by omega)
            convert CountProfileReach.step hadj (ih (m - 1) hltm w v hsub) using 1 <;>
              omega
          · have heq : u.val true = v.val true := by omega
            have huv0 : m = 0 := by
              rw [← huv, heq]
              simp
            have huv' : u = v := hprofile_eq u v heq
            subst v
            simpa [huv0] using (CountProfileReach.refl u)
  exact go _ c c' rfl

end FormalDP
