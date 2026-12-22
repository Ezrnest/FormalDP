import FormalDP.Statistics.Models.BinomialThree
import FormalDP.Probability.BoundedStatistics

/-!
# Calibrated queries for Binomial(3, p)

The four-category query class, its actual binomial moments, and global
oscillation bounds. The zero extension preserves the attaining query's
oscillation and gives a release defined on every natural-number record.
Source: `eq:binomial-query-optimum` and the moment identities in Section S8.4
of the DP manuscript. Privacy and optimization remain in the paper layer.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

/-- A four-category query extended by zero to the natural-number realization
of the actual Binomial law. -/
def binomialThreeQueryExtension (q : Fin 4 → ℝ) (x : ℕ) : ℝ :=
  if hx : x < 4 then q ⟨x, hx⟩ else 0

/-- The odd calibrated family in the manuscript's category order. -/
def binomialThreeQueryValues (a : ℝ) : Fin 4 → ℝ := ![-a, a - 2/3, 2/3 - a, a]

def binomialThreeQuery (a : ℝ) : ℕ → ℝ :=
  binomialThreeQueryExtension (binomialThreeQueryValues a)

theorem binomialThreeQueryExtension_integral (q : Fin 4 → ℝ) :
    (∫ x, binomialThreeQueryExtension q x ∂binomialThreeCenterLaw) =
      (q 0 + 3*q 1 + 3*q 2 + q 3) / 8 := by
  rw [binomialThreeCenter_integral]
  norm_num [binomialThreeQueryExtension]
  ring_nf
  rfl

theorem binomialThreeQueryExtension_secondMoment (q : Fin 4 → ℝ) :
    (∫ x, (binomialThreeQueryExtension q x)^2 ∂binomialThreeCenterLaw) =
      ((q 0)^2 + 3*(q 1)^2 + 3*(q 2)^2 + (q 3)^2) / 8 := by
  rw [binomialThreeCenter_integral]
  norm_num [binomialThreeQueryExtension]
  ring_nf
  rfl

theorem binomialThreeQueryExtension_response (q : Fin 4 → ℝ) :
    (∫ x, binomialThreeScoreValue x * binomialThreeQueryExtension q x
      ∂binomialThreeCenterLaw) = (3/4 : ℝ) * (-q 0 - q 1 + q 2 + q 3) := by
  rw [binomialThreeCenter_integral]
  norm_num [binomialThreeQueryExtension, binomialThreeScoreValue]
  ring_nf
  rfl

theorem binomialThreeQuery_centered (a : ℝ) :
    (∫ x, binomialThreeQuery a x ∂binomialThreeCenterLaw) = 0 := by
  rw [binomialThreeQuery, binomialThreeQueryExtension_integral]
  simp [binomialThreeQueryValues]
  ring

theorem binomialThreeQuery_response (a : ℝ) :
    (∫ x, binomialThreeScoreValue x * binomialThreeQuery a x
      ∂binomialThreeCenterLaw) = 1 := by
  rw [binomialThreeQuery, binomialThreeQueryExtension_response]
  simp [binomialThreeQueryValues]
  ring

theorem binomialThreeQuery_secondMoment (a : ℝ) :
    (∫ x, (binomialThreeQuery a x)^2 ∂binomialThreeCenterLaw) = a^2 - a + 1/3 := by
  rw [binomialThreeQuery, binomialThreeQueryExtension_secondMoment]
  simp [binomialThreeQueryValues]
  ring

/-- The four-term expectation identity includes the two degenerate endpoint laws. -/
theorem binomialThreeClosed_integral (p : Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ) :
    (∫ x, f x ∂binomial 3 p) =
      (1-p.val)^3 * f 0 + (3*p.val*(1-p.val)^2) * f 1 +
      (3*p.val^2*(1-p.val)) * f 2 + p.val^3 * f 3 := by
  rw [integral_binomial]
  norm_num [← Nat.range_succ_eq_Iic, Finset.sum_range_succ]

theorem binomialThreeQuery_mean (a : ℝ) (p : Set.Icc (0 : ℝ) 1) :
    (∫ x, binomialThreeQuery a x ∂binomial 3 p) =
      (p.val - 1/2) + (8*a-4)*(p.val - 1/2)^3 := by
  rw [binomialThreeClosed_integral]
  norm_num [binomialThreeQuery, binomialThreeQueryExtension, binomialThreeQueryValues]
  ring

theorem binomialThreeQueryValues_abs_le {a : ℝ} (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (i : Fin 4) : |binomialThreeQueryValues a i| ≤ a := by
  fin_cases i
  · change |-a| ≤ a
    rw [abs_le]; constructor <;> linarith [ha.1]
  · change |a-2/3| ≤ a
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
  · change |2/3-a| ≤ a
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
  · change |a| ≤ a
    exact le_of_eq (abs_of_nonneg (by linarith [ha.1]))

theorem binomialThreeQuery_abs_le {a : ℝ} (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (x : ℕ) : |binomialThreeQuery a x| ≤ a := by
  unfold binomialThreeQuery binomialThreeQueryExtension
  split_ifs with hx
  · exact binomialThreeQueryValues_abs_le ha ⟨x, hx⟩
  · simp only [abs_zero]
    linarith [ha.1]

theorem binomialThreeQueryValues_oscillation {a : ℝ} (ha : a ∈ Icc (1/3 : ℝ) (1/2)) :
    scalarOscillation (binomialThreeQueryValues a) = 2*a := by
  apply le_antisymm
  · apply scalarOscillation_le_of_diameterLE
    intro i j
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [binomialThreeQueryValues_abs_le ha i,
      binomialThreeQueryValues_abs_le ha j])
  · have hh := diameterLE_scalarOscillation (binomialThreeQueryValues a)
      (Set.finite_range _).bddAbove (Set.finite_range _).bddBelow 3 0
    change |a - -a| ≤ scalarOscillation (binomialThreeQueryValues a) at hh
    linarith [le_abs_self (a - -a)]

/-- Antisymmetrizing a calibrated four-category query lowers its second
moment; no assertion about the complete private-kernel class is made here. -/
theorem binomialThreeQueryExtension_secondMoment_lower (q : Fin 4 → ℝ)
    (hr : (∫ x, binomialThreeScoreValue x * binomialThreeQueryExtension q x
      ∂binomialThreeCenterLaw) = 1) :
    let a := (q 3 - q 0) / 2
    a^2-a+1/3 ≤ ∫ x, (binomialThreeQueryExtension q x)^2 ∂binomialThreeCenterLaw := by
  rw [binomialThreeQueryExtension_response] at hr
  rw [binomialThreeQueryExtension_secondMoment]
  dsimp
  have hb : (q 2 - q 1) = 4/3 - (q 3 - q 0) := by linarith
  nlinarith [sq_nonneg (q 0 + q 3), sq_nonneg (q 1 + q 2)]

/-- All second moments below are moments of the actual finite-support law. -/
theorem binomialThreeQuery_memLp (a : ℝ) (p : Set.Icc (0 : ℝ) 1) :
    MemLp (binomialThreeQuery a) 2 (binomial 3 p) := by
  apply (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
  exact integrable_binomial _

theorem binomialThreeQuery_secondMoment_at (a : ℝ) (p : Set.Icc (0 : ℝ) 1) :
    (∫ x, (binomialThreeQuery a x)^2 ∂binomial 3 p) =
      a^2 + (4/3-4*a)*p.val*(1-p.val) := by
  rw [binomialThreeClosed_integral]
  norm_num [binomialThreeQuery, binomialThreeQueryExtension, binomialThreeQueryValues]
  ring

theorem binomialThreeQuery_variance (a : ℝ) (p : Set.Icc (0 : ℝ) 1) :
    variance (binomialThreeQuery a) (binomial 3 p) =
      a^2 + (4/3-4*a)*p.val*(1-p.val) -
        ((p.val-1/2)+(8*a-4)*(p.val-1/2)^3)^2 := by
  rw [variance_eq_sub (binomialThreeQuery_memLp a p)]
  simp only [Pi.pow_apply]
  rw [binomialThreeQuery_secondMoment_at, binomialThreeQuery_mean]

theorem binomialThreeQuery_variance_center (a : ℝ) :
    variance (binomialThreeQuery a) binomialThreeCenterLaw = a^2-a+1/3 := by
  have hi : MemLp (binomialThreeQuery a) 2 binomialThreeCenterLaw := by
    apply (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    exact integrable_binomial _
  rw [variance_eq_sub hi]
  simp only [Pi.pow_apply]
  rw [binomialThreeQuery_secondMoment, binomialThreeQuery_centered]
  simp

/-- The zero extension has the same sharp diameter as the four actual categories. -/
theorem binomialThreeQuery_oscillation {a : ℝ} (ha : a ∈ Icc (1/3 : ℝ) (1/2)) :
    scalarOscillation (binomialThreeQuery a) = 2*a := by
  have hu : BddAbove (range (binomialThreeQuery a)) :=
    ⟨a, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (binomialThreeQuery_abs_le ha x)).2⟩
  have hl : BddBelow (range (binomialThreeQuery a)) :=
    ⟨-a, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (binomialThreeQuery_abs_le ha x)).1⟩
  apply le_antisymm
  · apply scalarOscillation_le_of_diameterLE
    intro x y
    rw [Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    have hx := binomialThreeQuery_abs_le ha x
    have hy := binomialThreeQuery_abs_le ha y
    linarith
  · have hh := diameterLE_scalarOscillation (binomialThreeQuery a) hu hl 3 0
    change |a - -a| ≤ scalarOscillation (binomialThreeQuery a) at hh
    linarith [le_abs_self (a - -a)]

end FormalDP
