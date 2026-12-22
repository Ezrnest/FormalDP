import FormalDP.Probability.CountGeometry
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace FormalDP

/-- A probability vector on `m+1` categories, with the baseline category included. -/
def FiniteProbabilitySimplex (m : ℕ) :=
  {p : Fin (m + 1) → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The first `m` count coordinates are rounded down; the last one absorbs the
remaining integer mass. This is the canonical count lattice point used below. -/
def countLatticeCounts (m n : ℕ) (p : Fin (m + 1) → ℝ) : Fin (m + 1) → ℕ :=
  Fin.snoc (fun i : Fin m => ⌊(n : ℝ) * p i.castSucc⌋₊)
    (n - ∑ i : Fin m, ⌊(n : ℝ) * p i.castSucc⌋₊)

private theorem countLattice_floor_error_nonneg
    {m n : ℕ} {p : Fin (m + 1) → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Fin m) :
    0 ≤ (n : ℝ) * p i.castSucc -
      (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ) := by
  have hfloor : (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ) ≤
      (n : ℝ) * p i.castSucc :=
    Nat.floor_le (mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity) (hp _))
  linarith

private theorem countLattice_floor_error_lt_one
    {m n : ℕ} {p : Fin (m + 1) → ℝ} (i : Fin m) :
    (n : ℝ) * p i.castSucc -
      (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ) < 1 := by
  linarith [Nat.lt_floor_add_one ((n : ℝ) * p i.castSucc)]

private theorem countLattice_floor_sum_le
    {m n : ℕ} {p : Fin (m + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    (∑ i : Fin m, ⌊(n : ℝ) * p i.castSucc⌋₊) ≤ n := by
  have hfloor (i : Fin m) :
      (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ) ≤ (n : ℝ) * p i.castSucc :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp _))
  have hfirst : ∑ i : Fin m, p i.castSucc ≤ 1 := by
    rw [← hsum, Fin.sum_univ_castSucc]
    linarith [hp (Fin.last m)]
  have hreal :
      (∑ i : Fin m, (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ)) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ i : Fin m, (n : ℝ) * p i.castSucc :=
        Finset.sum_le_sum (fun i _ => hfloor i)
      _ = (n : ℝ) * ∑ i : Fin m, p i.castSucc := by
        rw [Finset.mul_sum]
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg _)
      _ = (n : ℝ) := by ring
  exact_mod_cast hreal

/-- The rounded counts have exactly the requested sample size. -/
theorem countLatticeCounts_sum
    {m n : ℕ} {p : Fin (m + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    ∑ i, countLatticeCounts m n p i = n := by
  rw [countLatticeCounts, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hfloor := countLattice_floor_sum_le (m := m) (n := n) hp hsum
  omega

private theorem countLattice_last_error
    {m n : ℕ} {p : Fin (m + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    ((countLatticeCounts m n p (Fin.last m) : ℝ) - (n : ℝ) * p (Fin.last m)) =
      ∑ i : Fin m, ((n : ℝ) * p i.castSucc -
        (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ)) := by
  have hfloor := countLattice_floor_sum_le (m := m) (n := n) hp hsum
  rw [countLatticeCounts, Fin.snoc_last, Nat.cast_sub hfloor]
  simp only [Nat.cast_sum]
  calc
    (n : ℝ) - (∑ i : Fin m, (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ)) -
        (n : ℝ) * p (Fin.last m) =
        (n : ℝ) * 1 -
          (∑ i : Fin m, (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ)) -
          (n : ℝ) * p (Fin.last m) := by ring
    _ = (n : ℝ) * ∑ i : Fin (m + 1), p i -
          (∑ i : Fin m, (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ)) -
          (n : ℝ) * p (Fin.last m) := by rw [hsum]
    _ = ∑ i : Fin m, ((n : ℝ) * p i.castSucc -
          (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ)) := by
      rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      simp only [Finset.sum_sub_distrib]
      ring


private theorem countLattice_floor_error_sum_le
    {m n : ℕ} {p : Fin (m + 1) → ℝ} :
    ∑ i : Fin m, ((n : ℝ) * p i.castSucc -
      (⌊(n : ℝ) * p i.castSucc⌋₊ : ℝ)) ≤ (m : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => (countLattice_floor_error_lt_one i).le)
    _ = (m : ℝ) := by simp

/-- For positive sample size, the rounded count frequencies form a probability
vector and approximate every target coordinate at scale `m/n`. -/
theorem countLatticeApproximation
    {m n : ℕ} (hn : 0 < n) (p : FiniteProbabilitySimplex m) :
    (∑ i, (countLatticeCounts m n p.val i : ℝ) / n) = 1 ∧
      (∀ i, 0 ≤ (countLatticeCounts m n p.val i : ℝ) / n) ∧
      ∀ i, |p.val i - (countLatticeCounts m n p.val i : ℝ) / n| ≤
        (m : ℝ) / n := by
  have hp := p.property.1
  have hsum := p.property.2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsumN := countLatticeCounts_sum (m := m) (n := n) hp hsum
  have hcoord (i : Fin m) :
      p.val i.castSucc - (countLatticeCounts m n p.val i.castSucc : ℝ) / n =
        ((n : ℝ) * p.val i.castSucc -
          (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ)) / n := by
    rw [countLatticeCounts, Fin.snoc_castSucc]
    field_simp
  have hlast :
      p.val (Fin.last m) -
          (countLatticeCounts m n p.val (Fin.last m) : ℝ) / n =
        - (∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
          (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ))) / n := by
    field_simp
    have he := countLattice_last_error (m := m) (n := n) (p := p.val) hp hsum
    nlinarith [he]
  constructor
  · rw [← Finset.sum_div, ← Nat.cast_sum, hsumN]
    exact div_self hn'.ne'
  constructor
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) hn'.le
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hlast]
      have hnonneg : 0 ≤ ∑ j : Fin m, ((n : ℝ) * p.val j.castSucc -
          (⌊(n : ℝ) * p.val j.castSucc⌋₊ : ℝ)) :=
        Finset.sum_nonneg (fun j _ => countLattice_floor_error_nonneg hp j)
      have hlt := countLattice_floor_error_sum_le (m := m) (n := n) (p := p.val)
      have habs :
          |(- (∑ j : Fin m, ((n : ℝ) * p.val j.castSucc -
            (⌊(n : ℝ) * p.val j.castSucc⌋₊ : ℝ))) / n)| =
            (∑ j : Fin m, ((n : ℝ) * p.val j.castSucc -
            (⌊(n : ℝ) * p.val j.castSucc⌋₊ : ℝ))) / n := by
        rw [show (- (∑ j : Fin m, ((n : ℝ) * p.val j.castSucc -
            (⌊(n : ℝ) * p.val j.castSucc⌋₊ : ℝ))) / n) =
            - ((∑ j : Fin m, ((n : ℝ) * p.val j.castSucc -
              (⌊(n : ℝ) * p.val j.castSucc⌋₊ : ℝ))) / n) by ring]
        rw [abs_neg, abs_of_nonneg (div_nonneg hnonneg hn'.le)]
      rw [habs]
      apply (div_le_div_of_nonneg_right hlt hn'.le).trans_eq
      ring
    · rw [hcoord]
      rw [abs_of_nonneg (div_nonneg
        (countLattice_floor_error_nonneg hp j) hn'.le)]
      apply (div_le_div_of_nonneg_right
        (countLattice_floor_error_lt_one j).le hn'.le).trans
      have hj : j.val < m := j.isLt
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show 1 ≤ m by omega)
      exact div_le_div_of_nonneg_right hmR hn'.le

/-- The rounded probability vector has total absolute error at most `2m/n`,
and hence half-L1 error at most `m/n`.  The sharper bound uses the last
coordinate as the mass-balancing coordinate rather than summing the uniform
coordinatewise estimate over all `m+1` cells. -/
theorem countLatticeHalfL1Approximation
    {m n : ℕ} (hn : 0 < n) (p : FiniteProbabilitySimplex m) :
    (1 / 2 : ℝ) * ∑ i : Fin (m + 1),
        |p.val i - (countLatticeCounts m n p.val i : ℝ) / n| ≤
      (m : ℝ) / n := by
  have hp := p.property.1
  have hsum := p.property.2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoord (i : Fin m) :
      p.val i.castSucc - (countLatticeCounts m n p.val i.castSucc : ℝ) / n =
        ((n : ℝ) * p.val i.castSucc -
          (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ)) / n := by
    rw [countLatticeCounts, Fin.snoc_castSucc]
    field_simp
  have hlast :
      p.val (Fin.last m) -
          (countLatticeCounts m n p.val (Fin.last m) : ℝ) / n =
        - (∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
          (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ))) / n := by
    field_simp
    have he := countLattice_last_error (m := m) (n := n) (p := p.val) hp hsum
    nlinarith [he]
  have herror_nonneg (i : Fin m) :
      0 ≤ (n : ℝ) * p.val i.castSucc -
        (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ) :=
    countLattice_floor_error_nonneg hp i
  have herror_sum_nonneg :
      0 ≤ ∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
        (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ)) :=
    Finset.sum_nonneg (fun i _ => herror_nonneg i)
  have herror_sum_le :
      ∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
        (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ)) ≤ (m : ℝ) :=
    countLattice_floor_error_sum_le (m := m) (n := n) (p := p.val)
  have hsum_abs :
      (∑ i : Fin (m + 1),
          |p.val i - (countLatticeCounts m n p.val i : ℝ) / n|) =
        2 * (∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
          (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ))) / n := by
    rw [Fin.sum_univ_castSucc]
    have hfirst :
        (∑ i : Fin m,
            |p.val i.castSucc -
              (countLatticeCounts m n p.val i.castSucc : ℝ) / n|) =
          (∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
            (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ))) / n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcoord, abs_of_nonneg (div_nonneg (herror_nonneg i) hn'.le)]
    rw [hfirst, hlast]
    have hlast_abs :
        |(- (∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
          (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ))) / n)| =
          (∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
            (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ))) / n := by
      rw [abs_div, abs_neg, abs_of_nonneg herror_sum_nonneg, abs_of_pos hn']
    rw [hlast_abs]
    ring
  rw [hsum_abs]
  have hbound :
      2 * (∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
        (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ))) / n ≤
        2 * (m : ℝ) / n := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left herror_sum_le (by norm_num)) hn'.le
  calc
    (1 / 2 : ℝ) *
        (2 * (∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
          (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ))) / n) =
        2 * (∑ i : Fin m, ((n : ℝ) * p.val i.castSucc -
          (⌊(n : ℝ) * p.val i.castSucc⌋₊ : ℝ))) / n / 2 := by ring
    _ ≤ 2 * (m : ℝ) / n / 2 := div_le_div_of_nonneg_right hbound (by norm_num)
    _ = (m : ℝ) / n := by ring



private def countLatticeDataset
    {m n : ℕ} (c : Fin (m + 1) → ℕ) (hsum : ∑ i, c i = n) :
    Dataset (Fin (m + 1)) n := by
  let e : Fin n ≃ Σ a : Fin (m + 1), Fin (c a) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_fin]
      exact hsum.symm)
  exact fun i => (e i).1

private theorem cast_fin_family_val {α : Type*} {β : α → ℕ} {a b : α}
    (h : a = b) (x : Fin (β a)) :
    (cast (congrArg (fun t => Fin (β t)) h) x).val = x.val := by
  cases h
  rfl

private theorem countLatticeDataset_fiber_card
    {m n : ℕ} (c : Fin (m + 1) → ℕ) (hsum : ∑ i, c i = n)
    (a : Fin (m + 1)) :
    Nat.card {i : Fin n // countLatticeDataset c hsum i = a} = c a := by
  let e : Fin n ≃ Σ a : Fin (m + 1), Fin (c a) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_fin]
      exact hsum.symm)
  let ea : {i : Fin n // countLatticeDataset c hsum i = a} ≃ Fin (c a) := {
    toFun := fun i => ⟨(e i.1).2.val, by
      have hi : (e i.1).1 = a := by
        change countLatticeDataset c hsum i.1 = a
        exact i.2
      exact (congrArg (fun b => (e i.1).2.val < c b) hi).mp (e i.1).2.isLt⟩
    invFun := fun j => ⟨e.symm ⟨a, j⟩, by
      change (e (e.symm ⟨a, j⟩)).1 = a
      simp⟩
    left_inv := by
      intro i
      apply Subtype.ext
      apply e.injective
      simp only [e.apply_symm_apply]
      have hi : (e i.1).1 = a := by
        change countLatticeDataset c hsum i.1 = a
        exact i.2
      apply Sigma.ext hi.symm
      convert cast_heq (congrArg (fun b => Fin (c b)) hi) (e i.1).2 using 1
      apply Fin.ext
      exact (cast_fin_family_val hi (e i.1).2).symm
    right_inv := by
      intro j
      apply Fin.ext
      change (e (e.symm ⟨a, j⟩)).2.val = j.val
      rw [e.apply_symm_apply] }
  simpa only [Nat.card_fin] using Nat.card_congr ea

/-- Every nonnegative integer count vector of total mass `n` is an attainable
count profile on `Fin (m+1)`. -/
theorem exists_datasetCountProfile_of_sum
    {m n : ℕ} (c : Fin (m + 1) → ℕ) (hsum : ∑ i, c i = n) :
    ∃ cp : DatasetCountProfile (Fin (m + 1)) n, cp.val = c := by
  let S : Dataset (Fin (m + 1)) n := countLatticeDataset c hsum
  have hcounts : datasetCounts S = c := by
    funext a
    simpa only [datasetCounts, ← Nat.card_eq_fintype_card] using
      countLatticeDataset_fiber_card c hsum a
  exact ⟨⟨datasetCounts S, S, rfl⟩, hcounts⟩


end FormalDP
