import FormalDP.Privacy.ApproximateDPGroup
import Mathlib.Algebra.Ring.GeomSum

/-!
# Record replacement and finite contraction algebra

This is the division-free algebra underlying DP manuscript
`lem:record-tv-contraction`, together with the actual mechanism bound at the
number of differing records. The affine iteration theorem explicitly assumes
the one-step comparison; it does not assert the still separate TV comparison
between mixed product experiments.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace FormalDP

variable {X Z : Type*} {n : ℕ}

/-- Replacing any specified finite set takes at most its cardinality steps. -/
theorem approxDPReach_replace_finset (S T : Dataset X n) (s : Finset (Fin n)) :
    ApproxDPReach (fun i => if i ∈ s then T i else S i) S s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ApproxDPReach.refl S
  | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi]
      apply ApproxDPReach.step _ ih
      intro j k hj hk
      have hji : j = i := by
        by_contra hne
        simp [Finset.mem_insert, hne] at hj
      have hki : k = i := by
        by_contra hne
        simp [Finset.mem_insert, hne] at hk
      exact hji.trans hki.symm

/-- The chain length is the actual number of differing records, including
zero for equal datasets, rather than the full sample size. -/
theorem approxDPReach_changeCount (S T : Dataset X n) :
    ApproxDPReach S T (datasetChangeCount S T) := by
  classical
  let s := Finset.univ.filter (fun i => S i ≠ T i)
  have he : (fun i => if i ∈ s then S i else T i) = S := by
    funext i
    by_cases h : S i = T i <;> simp [s, h]
  have hc : s.card = datasetChangeCount S T := by
    simp [s, datasetChangeCount, Fintype.card_subtype]
  simpa only [he, hc] using approxDPReach_replace_finset T S s

/- The exact replacement chain can be padded by reflexive steps, so a
   bound stated for a permitted group radius also covers equal datasets and
   all smaller numbers of changed records. -/
theorem approxDPReach_changeCount_le (S T : Dataset X n) {r : ℕ}
    (hcount : datasetChangeCount S T ≤ r) :
    ApproxDPReach S T r := by
  have hrefl (U : Dataset X n) : AtMostOneChange U U := by
    intro i j hi
    exact (hi rfl).elim
  have hpad : ∀ k : ℕ,
      ApproxDPReach S T (datasetChangeCount S T + k) := by
    intro k
    induction k with
    | zero => exact approxDPReach_changeCount S T
    | succ k ih =>
        have hs := ApproxDPReach.step (S := S) (T := S) (U := T)
          (r := datasetChangeCount S T + k) (hrefl S) ih
        simpa [Nat.add_assoc] using hs
  simpa [Nat.add_sub_of_le hcount] using hpad (r - datasetChangeCount S T)

/-- Affine one-step inequalities iterate without division, even when the
multiplier or defect is zero or infinite. -/
theorem affine_iteration_bound (u : ℕ → ℝ≥0∞) (c d : ℝ≥0∞) (r : ℕ)
    (hstep : ∀ i < r, u (i + 1) ≤ c * u i + d) :
    u r ≤ c ^ r * u 0 + d * (∑ j ∈ Finset.range r, c ^ j) := by
  suffices h : u r ≤ c ^ r * u 0 + d * approxDPGeom c r by
    simpa only [approxDPGeom_eq_sum] using h
  induction r with
  | zero => simp
  | succ r ih =>
      have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      calc
        u (r + 1) ≤ c * u r + d := hstep r (Nat.lt_succ_self r)
        _ ≤ c * (c ^ r * u 0 + d * approxDPGeom c r) + d :=
          add_le_add (mul_le_mul_right hprev c) le_rfl
        _ = c ^ (r + 1) * u 0 + d * approxDPGeom c (r + 1) := by
          simp only [approxDPGeom_succ, pow_succ, mul_add]
          ring

/-- The manuscript factor, retaining the exact `a = exp ε - 1`. -/
def recordContractionFactor (ε t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + (Real.exp ε - 1) * t)

/-- The finite defect, with no quotient and hence no zero-budget convention. -/
def recordContractionDefect (ε δ t : ℝ) (r : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (δ * t) * (∑ j ∈ Finset.range r, recordContractionFactor ε t ^ j)

theorem recordContractionFactor_one (ε : ℝ) :
    recordContractionFactor ε 1 = approxDPFactor ε := by
  simp [recordContractionFactor, approxDPFactor]

theorem recordContractionFactor_ge_one {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    1 ≤ recordContractionFactor ε t := by
  have ha : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  simpa [recordContractionFactor] using
    ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1 + (Real.exp ε - 1) * t by
      linarith [mul_nonneg ha ht])

/-- Nonnegative real arithmetic agrees with the native extended-probability
representation; no subtraction in `ENNReal` is used. -/
theorem recordContractionDefect_eq_ofReal {ε δ t : ℝ} (r : ℕ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    recordContractionDefect ε δ t r =
      ENNReal.ofReal (δ * t * (∑ j ∈ Finset.range r, (1 + (Real.exp ε - 1) * t) ^ j)) := by
  have ha : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hc : 0 ≤ 1 + (Real.exp ε - 1) * t := by positivity
  rw [recordContractionDefect, ENNReal.ofReal_mul (mul_nonneg hδ ht),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => pow_nonneg hc j)]
  simp only [recordContractionFactor, ENNReal.ofReal_pow hc]

/-- The geometric identity cancels only `a`, never `t`; consequently `t = 0`
is included in the positive-`a` quotient formula. -/
theorem recordContraction_sum_eq_quotient (a t : ℝ) (r : ℕ) (ha : a ≠ 0) :
    t * (∑ j ∈ Finset.range r, (1 + a * t) ^ j) = ((1 + a * t) ^ r - 1) / a := by
  apply (eq_div_iff ha).mpr
  have hg := geom_sum_mul (1 + a * t) r
  calc
    t * (∑ j ∈ Finset.range r, (1 + a * t) ^ j) * a =
        (∑ j ∈ Finset.range r, (1 + a * t) ^ j) * ((1 + a * t) - 1) := by ring
    _ = _ := hg

/-- The source quotient formula for positive ε, including zero TV and zero
sample size; ε = 0 is covered separately without dividing by zero. -/
theorem recordContractionDefect_eq_quotient {ε δ t : ℝ} (r : ℕ)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    recordContractionDefect ε δ t r = ENNReal.ofReal
      (δ / (Real.exp ε - 1) * ((1 + (Real.exp ε - 1) * t) ^ r - 1)) := by
  rw [recordContractionDefect_eq_ofReal r hε.le hδ ht]
  have ha : Real.exp ε - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  congr 1
  calc
    δ * t * (∑ j ∈ Finset.range r, (1 + (Real.exp ε - 1) * t) ^ j) =
        δ * (t * (∑ j ∈ Finset.range r, (1 + (Real.exp ε - 1) * t) ^ j)) := by ring
    _ = δ * (((1 + (Real.exp ε - 1) * t) ^ r - 1) / (Real.exp ε - 1)) := by
      rw [recordContraction_sum_eq_quotient _ _ _ ha]
    _ = _ := by ring

@[simp] theorem recordContractionFactor_zero_budget (t : ℝ) :
    recordContractionFactor 0 t = 1 := by
  simp [recordContractionFactor]

@[simp] theorem recordContractionDefect_zero_tv (ε δ : ℝ) (r : ℕ) :
    recordContractionDefect ε δ 0 r = 0 := by
  simp [recordContractionDefect]

/-- At pure additive privacy the defect is exactly `r δ t`. -/
theorem recordContractionDefect_zero_budget (δ t : ℝ) (r : ℕ)
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    recordContractionDefect 0 δ t r = ENNReal.ofReal ((r : ℝ) * δ * t) := by
  simp only [recordContractionDefect, recordContractionFactor_zero_budget, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [show (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) by simp]
  rw [← ENNReal.ofReal_mul (mul_nonneg hδ ht)]
  congr 1
  ring

/-- Conditional algebraic form of the manuscript's product-experiment bound.
Its hypothesis isolates the single-coordinate averaging obligation. -/
theorem recordContraction_bound_of_step (u : ℕ → ℝ≥0∞) (ε δ t : ℝ) (r : ℕ)
    (hstep : ∀ i < r, u (i + 1) ≤
      recordContractionFactor ε t * u i + ENNReal.ofReal (δ * t)) :
    u r ≤ recordContractionFactor ε t ^ r * u 0 +
      recordContractionDefect ε δ t r :=
  affine_iteration_bound u _ _ r hstep

variable [MeasurableSpace X] [MeasurableSpace Z]

/-- Arbitrary replacement chains use the same finite contraction formula
with one full replacement per step. -/
theorem IsApproxDP.chain_bound_recordContraction (M : Mechanism X Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {S T : Dataset X n} {r : ℕ} (hpath : ApproxDPReach S T r)
    (A : Set Z) (hA : MeasurableSet A) :
    M.kernel S A ≤ recordContractionFactor ε 1 ^ r * M.kernel T A +
      recordContractionDefect ε δ 1 r := by
  simpa only [recordContractionFactor_one, recordContractionDefect, mul_one,
    approxDPDefect] using hM.chain_bound_sum M hε hδ hpath A hA

/-- The additive-only endpoint pays exactly `r δ`, including `r = 0`. -/
theorem IsApproxDP.chain_bound_zero_budget (M : Mechanism X Z n) {δ : ℝ}
    (hM : IsApproxDP M 0 δ) (hδ : 0 ≤ δ)
    {S T : Dataset X n} {r : ℕ} (hpath : ApproxDPReach S T r)
    (A : Set Z) (hA : MeasurableSet A) :
    M.kernel S A ≤ M.kernel T A + ENNReal.ofReal ((r : ℝ) * δ) := by
  simpa only [recordContractionFactor_zero_budget, one_pow, one_mul,
    recordContractionDefect_zero_budget δ 1 r hδ zero_le_one, mul_one] using
    hM.chain_bound_recordContraction M le_rfl hδ hpath A hA

/-- Actual record-level mechanism event comparison at the number of changed
coordinates. This does not replace product-law TV by a dataset distance. -/
theorem IsApproxDP.changeCount_bound (M : Mechanism X Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (S T : Dataset X n) (A : Set Z) (hA : MeasurableSet A) :
    M.kernel S A ≤ recordContractionFactor ε 1 ^ datasetChangeCount S T *
      M.kernel T A + recordContractionDefect ε δ 1 (datasetChangeCount S T) := by
  exact hM.chain_bound_recordContraction M hε hδ (approxDPReach_changeCount S T) A hA

/- Group privacy at an arbitrary finite record radius.  The radius is an
   upper bound on the number of changed records, so the same affine chain
   formula remains valid without exposing a particular replacement path. -/
theorem IsApproxDP.changeCount_bound_of_le (M : Mechanism X Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (S T : Dataset X n) {r : ℕ}
    (hcount : datasetChangeCount S T ≤ r) (A : Set Z) (hA : MeasurableSet A) :
    M.kernel S A ≤ recordContractionFactor ε 1 ^ r * M.kernel T A +
      recordContractionDefect ε δ 1 r := by
  exact hM.chain_bound_recordContraction M hε hδ
    (approxDPReach_changeCount_le S T hcount) A hA

/- Additive group privacy at ε=0, stated directly with the permitted radius. -/
theorem IsApproxDP.changeCount_bound_of_le_zero_budget
    (M : Mechanism X Z n) {δ : ℝ}
    (hM : IsApproxDP M 0 δ) (hδ : 0 ≤ δ)
    (S T : Dataset X n) {r : ℕ}
    (hcount : datasetChangeCount S T ≤ r) (A : Set Z) (hA : MeasurableSet A) :
    M.kernel S A ≤ M.kernel T A + ENNReal.ofReal ((r : ℝ) * δ) := by
  simpa only [recordContractionFactor_zero_budget, one_pow, one_mul,
    recordContractionDefect_zero_budget δ 1 r hδ zero_le_one, mul_one] using
    IsApproxDP.changeCount_bound_of_le M (ε := 0) (δ := δ) hM
      (by norm_num) hδ S T hcount A hA

end FormalDP
end
