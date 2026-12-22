import FormalDP.Papers.PreciseEfficiency.Setup.DPScales

/-!
# Papers / PreciseEfficiency / Setup / DPBudgetScales

This file packages the nonnegative `(ε, δ)` budget assumptions used by the
DP paper.  The underlying coordinates remain the definitions in
`DPScales`: this module only supplies a small typed interface for their
endpoints and elementary implications.  In particular, the ratio coordinate
is totalized at a zero budget, while positive-budget identities expose the
nonzero denominator explicitly.
-/

noncomputable section

open Filter
open scoped Topology

namespace FormalDP

/-- A finite approximate-DP budget in the regime used by the manuscript. -/
structure DPBudget where
  epsilon : ℝ
  delta : ℝ
  epsilon_nonneg : 0 ≤ epsilon
  delta_nonneg : 0 ≤ delta
  delta_lt_one : delta < 1

namespace DPBudget

/-- The one-record DP scale attached to a typed budget. -/
def gamma (b : DPBudget) : ℝ := dpGamma b.epsilon b.delta

/-- The accumulated privacy scale attached to a typed budget. -/
def tau (b : DPBudget) (n : ℕ) : ℝ := dpTau n b.epsilon b.delta

/-- The privacy share attached to a typed budget. -/
def kappa (b : DPBudget) : ℝ := dpKappa b.epsilon b.delta

/-- The transition scale attached to a typed budget. -/
def lambda (b : DPBudget) (n : ℕ) : ℝ := dpLambda n b.epsilon b.delta

@[simp] theorem gamma_eq (b : DPBudget) :
    b.gamma = Real.exp b.epsilon - 1 + b.delta := rfl

@[simp] theorem tau_eq (b : DPBudget) (n : ℕ) :
    b.tau n = (n : ℝ) * b.gamma := by
  rfl

@[simp] theorem kappa_eq (b : DPBudget) :
    b.kappa = if b.gamma = 0 then 0 else
      (Real.exp b.epsilon - 1) / b.gamma := by
  rfl

@[simp] theorem lambda_eq (b : DPBudget) (n : ℕ) :
    b.lambda n = (n : ℝ) * b.gamma ^ 2 := by
  rfl

theorem gamma_nonneg (b : DPBudget) : 0 ≤ b.gamma := by
  exact dpGamma_nonneg b.epsilon_nonneg b.delta_nonneg

theorem gamma_zero_iff (b : DPBudget) :
    b.gamma = 0 ↔ b.epsilon = 0 ∧ b.delta = 0 := by
  exact dpGamma_zero_iff b.epsilon_nonneg b.delta_nonneg

theorem gamma_pos_of_ne_zero (b : DPBudget) (hγ : b.gamma ≠ 0) :
    0 < b.gamma :=
  lt_of_le_of_ne b.gamma_nonneg (Ne.symm hγ)

theorem gamma_pos_iff (b : DPBudget) :
    0 < b.gamma ↔ 0 < b.epsilon ∨ 0 < b.delta := by
  constructor
  · intro hγ
    rcases lt_or_eq_of_le b.epsilon_nonneg with hε | hε
    · exact Or.inl hε
    · right
      have hδne : b.delta ≠ 0 := by
        intro hδ
        exact (not_lt_of_ge (le_of_eq ((b.gamma_zero_iff).mpr ⟨hε.symm, hδ⟩))) hγ
      exact lt_of_le_of_ne b.delta_nonneg (Ne.symm hδne)
  · rintro (hε | hδ)
    · have h : 1 < Real.exp b.epsilon := by
        simpa using Real.exp_lt_exp.mpr hε
      rw [b.gamma_eq]
      linarith [b.delta_nonneg]
    · rw [b.gamma_eq]
      have h : 1 ≤ Real.exp b.epsilon := by
        simpa only [Real.exp_zero] using
          (Real.exp_le_exp.mpr b.epsilon_nonneg)
      linarith

theorem tau_nonneg (b : DPBudget) (n : ℕ) : 0 ≤ b.tau n := by
  exact dpTau_nonneg n b.epsilon_nonneg b.delta_nonneg

theorem lambda_nonneg (b : DPBudget) (n : ℕ) : 0 ≤ b.lambda n := by
  exact dpLambda_nonneg n b.epsilon b.delta

theorem tau_zero_iff (b : DPBudget) (n : ℕ) :
    b.tau n = 0 ↔ n = 0 ∨ b.gamma = 0 := by
  change (n : ℝ) * dpGamma b.epsilon b.delta = 0 ↔
    n = 0 ∨ dpGamma b.epsilon b.delta = 0
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hn | hγ
    · left
      exact_mod_cast hn
    · right
      exact hγ
  · rintro (rfl | hγ)
    · simp
    · simpa [hγ]

theorem lambda_zero_iff (b : DPBudget) (n : ℕ) :
    b.lambda n = 0 ↔ n = 0 ∨ b.gamma = 0 := by
  change (n : ℝ) * (dpGamma b.epsilon b.delta) ^ 2 = 0 ↔
    n = 0 ∨ dpGamma b.epsilon b.delta = 0
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hn | hγ
    · left
      exact_mod_cast hn
    · right
      exact (sq_eq_zero_iff.mp hγ)
  · rintro (rfl | hγ)
    · simp
    · simpa [hγ]

theorem tau_pos_iff (b : DPBudget) (n : ℕ) :
    0 < b.tau n ↔ 0 < n ∧ 0 < b.gamma := by
  rw [b.tau_eq]
  constructor
  · intro h
    have hn : 0 < (n : ℝ) := by
      by_contra hn
      have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg n)
      rw [hn0, zero_mul] at h
      exact (lt_irrefl 0) h
    exact ⟨by exact_mod_cast hn, pos_of_mul_pos_right h (Nat.cast_nonneg n)⟩
  · rintro ⟨hn, hγ⟩
    exact mul_pos (by exact_mod_cast hn) hγ

theorem lambda_pos_iff (b : DPBudget) (n : ℕ) :
    0 < b.lambda n ↔ 0 < n ∧ 0 < b.gamma := by
  rw [b.lambda_eq]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hγ : 0 ≤ b.gamma := b.gamma_nonneg
  constructor
  · intro h
    have hn' : 0 < (n : ℝ) := by
      by_contra hn'
      have : (n : ℝ) = 0 := le_antisymm (not_lt.mp hn') hn
      simp [this] at h
    have hs' : 0 < b.gamma ^ 2 :=
      pos_of_mul_pos_right h (le_of_lt hn')
    have hγne : b.gamma ≠ 0 := sq_pos_iff.mp hs'
    exact ⟨by exact_mod_cast hn', lt_of_le_of_ne hγ (Ne.symm hγne)⟩
  · rintro ⟨hn', hγ'⟩
    exact mul_pos (by exact_mod_cast hn') (sq_pos_of_pos hγ')

theorem kappa_nonneg (b : DPBudget) : 0 ≤ b.kappa := by
  by_cases hγ : b.gamma = 0
  · have hγ' : dpGamma b.epsilon b.delta = 0 := by
      simpa [DPBudget.gamma] using hγ
    simp [DPBudget.kappa, dpKappa, hγ']
  · exact dpKappa_nonneg_of_ne_zero b.epsilon_nonneg b.delta_nonneg hγ

theorem kappa_le_one (b : DPBudget) : b.kappa ≤ 1 := by
  by_cases hγ : b.gamma = 0
  · have hγ' : dpGamma b.epsilon b.delta = 0 := by
      simpa [DPBudget.gamma] using hγ
    simp [DPBudget.kappa, dpKappa, hγ']
  · exact dpKappa_le_one_of_ne_zero b.epsilon_nonneg b.delta_nonneg hγ

theorem kappa_mul_gamma (b : DPBudget) :
    b.kappa * b.gamma = Real.exp b.epsilon - 1 := by
  by_cases hγ : b.gamma = 0
  · have hε : b.epsilon = 0 := (b.gamma_zero_iff.mp hγ).1
    simp [DPBudget.kappa, dpKappa, hε]
  · exact dpKappa_mul_gamma_of_ne_zero hγ

theorem kappa_eq_zero_iff (b : DPBudget) :
    b.kappa = 0 ↔ b.epsilon = 0 := by
  by_cases hγ : b.gamma = 0
  · have hε : b.epsilon = 0 := (b.gamma_zero_iff.mp hγ).1
    constructor
    · intro _
      exact hε
    · intro _
      have hγ' : dpGamma b.epsilon b.delta = 0 := by
        simpa [DPBudget.gamma] using hγ
      simp [DPBudget.kappa, dpKappa, hγ']
  · simpa [DPBudget.kappa] using
      (dpKappa_eq_zero_iff_epsilon_eq_zero
        b.epsilon_nonneg b.delta_nonneg hγ)

theorem kappa_eq_one_iff_delta_eq_zero_of_epsilon_pos
    (b : DPBudget) (hε : 0 < b.epsilon) :
    b.kappa = 1 ↔ b.delta = 0 := by
  have hγ : b.gamma ≠ 0 := by
    intro hγ
    have hzero := b.gamma_zero_iff.mp hγ
    linarith [hε, hzero.1]
  simpa [DPBudget.kappa] using
    (dpKappa_eq_one_iff_delta_eq_zero b.epsilon_nonneg b.delta_nonneg hγ)

/-- All privacy and transition coordinates vanish at the zero budget.

The variance coordinate is intentionally absent: with positive sample size its
sampling contribution remains `1/n`, so only the coordinates that represent
the privacy budget are asserted here. -/
theorem zero_budget_coordinates (b : DPBudget)
    (hε : b.epsilon = 0) (hδ : b.delta = 0) (n : ℕ) :
    b.gamma = 0 ∧ b.tau n = 0 ∧ b.kappa = 0 ∧ b.lambda n = 0 := by
  have hγ : b.gamma = 0 := (b.gamma_zero_iff).mpr ⟨hε, hδ⟩
  have hγ' : dpGamma b.epsilon b.delta = 0 := by
    simpa [DPBudget.gamma] using hγ
  refine ⟨hγ, ?_, ?_, ?_⟩
  · change dpTau n b.epsilon b.delta = 0
    simp [dpTau, hγ']
  · change dpKappa b.epsilon b.delta = 0
    simp [dpKappa, hγ']
  · change dpLambda n b.epsilon b.delta = 0
    simp [dpLambda, hγ']

/-- A sequence of nonnegative finite DP budgets, retaining the manuscript's
`δ < 1` restriction pointwise. -/
structure Sequence where
  epsilon : ℕ → ℝ
  delta : ℕ → ℝ
  epsilon_nonneg : ∀ n, 0 ≤ epsilon n
  delta_nonneg : ∀ n, 0 ≤ delta n
  delta_lt_one : ∀ n, delta n < 1

def Sequence.budget (B : Sequence) (n : ℕ) : DPBudget :=
  ⟨B.epsilon n, B.delta n, B.epsilon_nonneg n, B.delta_nonneg n,
    B.delta_lt_one n⟩

theorem Sequence.gamma_tendsto_zero_iff (B : Sequence) :
    Tendsto (fun n => (B.budget n).gamma) atTop (𝓝 0) ↔
      Tendsto B.epsilon atTop (𝓝 0) ∧ Tendsto B.delta atTop (𝓝 0) := by
  exact dpGamma_tendsto_zero_iff_of_nonneg B.epsilon B.delta
    B.epsilon_nonneg B.delta_nonneg

theorem Sequence.eventually_zero_coordinates (B : Sequence)
    (hε : ∀ᶠ n in atTop, B.epsilon n = 0)
    (hδ : ∀ᶠ n in atTop, B.delta n = 0) :
    ∀ᶠ n in atTop,
      (B.budget n).gamma = 0 ∧ (B.budget n).tau n = 0 ∧
        (B.budget n).kappa = 0 ∧ (B.budget n).lambda n = 0 := by
  filter_upwards [hε, hδ] with n hεn hδn
  exact zero_budget_coordinates (B.budget n) hεn hδn n

/- The typed budget sequence exposes the opposite finite-sampling endpoint in
   the same interface as the pointwise coordinates. -/
theorem Sequence.sigmaSq_mul_nat_tendsto_atTop_of_lambda_zero
    (B : Sequence)
    (hγ : ∀ᶠ n in atTop, 0 < (B.budget n).gamma)
    (hlim : Tendsto (fun n => (B.budget n).lambda n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ => (n : ℝ) * dpSigmaSq n (B.epsilon n) (B.delta n)) atTop atTop := by
  apply dpSigmaSq_mul_nat_tendsto_atTop_of_lambda_zero B.epsilon B.delta
  · simpa [Sequence.budget, DPBudget.gamma] using hγ
  · simpa [Sequence.budget, DPBudget.lambda] using hlim

end DPBudget

end FormalDP
