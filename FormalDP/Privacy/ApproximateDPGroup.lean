import FormalDP.Privacy.ApproximateDP

/-!
# Finite-chain composition for approximate DP

The inductive path relation makes the record distance explicit and avoids
silently replacing the ordered replacement convention by an unproved metric.
The resulting geometric defect is the recursive form of
`δ(1 + e^ε + ··· + e^{(r-1)ε})`; `approxDPGeom_eq_sum` exposes the corresponding
finite sum for distance and endpoint arguments.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace FormalDP

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}

/-- A chain of record replacements, with its number of steps tracked in the
index.  The zero-step constructor is reflexive; each step is allowed to be
`AtMostOneChange`, which also covers repeated replacement values. -/
inductive ApproxDPReach : Dataset X n → Dataset X n → ℕ → Prop
  | refl (S : Dataset X n) : ApproxDPReach S S 0
  | step {S T U : Dataset X n} {r : ℕ} :
      AtMostOneChange S T → ApproxDPReach T U r → ApproxDPReach S U (r + 1)

/-- Recursive geometric sum used for the finite-chain defect. -/
def approxDPGeom (f : ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 0
  | r + 1 => f * approxDPGeom f r + 1

@[simp] theorem approxDPGeom_zero (f : ℝ≥0∞) : approxDPGeom f 0 = 0 := rfl

@[simp] theorem approxDPGeom_succ (f : ℝ≥0∞) (r : ℕ) :
    approxDPGeom f (r + 1) = f * approxDPGeom f r + 1 := rfl

/-- The recursive chain defect is the explicit finite geometric sum. -/
theorem approxDPGeom_eq_sum (f : ℝ≥0∞) (r : ℕ) :
    approxDPGeom f r = ∑ j ∈ Finset.range r, f ^ j := by
  induction r with
  | zero => simp [approxDPGeom]
  | succ r ih =>
      rw [approxDPGeom_succ, ih, Finset.sum_range_succ']
      simp only [pow_zero]
      calc
        f * (∑ j ∈ Finset.range r, f ^ j) + 1 =
            (∑ j ∈ Finset.range r, f * f ^ j) + 1 := by
              rw [Finset.mul_sum]
        _ = (∑ j ∈ Finset.range r, f ^ (j + 1)) + 1 := by
              congr 1
              apply Finset.sum_congr rfl
              intro j hj
              rw [pow_succ]
              exact mul_comm _ _

omit [MeasurableSpace X] in
/- Any two datasets are connected by at most one replacement per record. -/
theorem approxDPReach_of_datasets (S T : Dataset X n) :
    ApproxDPReach S T n := by
  let motive : ∀ k : ℕ, k ≤ n → Prop := fun k _ =>
    ApproxDPReach (replacementPath S T k) T (n - k)
  have htop : motive n (le_refl n) := by
    dsimp [motive]
    rw [replacementPath_length]
    simpa only [Nat.sub_self] using (ApproxDPReach.refl T)
  have hstep (k : ℕ) (hk : k < n) (hk_le : k ≤ n) :
      motive (k + 1) (Nat.succ_le_of_lt hk) → motive k hk_le := by
    intro hnext
    dsimp [motive] at hnext ⊢
    convert ApproxDPReach.step (replacementPath_step S T k) hnext using 1; omega
  have hzero : motive 0 (by omega) := by
    apply Nat.decreasingInduction (motive := motive) (n := n) (m := 0)
    · intro k hk hnext
      exact hstep k hk (Nat.le_of_lt hk) hnext
    · exact htop
    · omega
  simpa [motive] using hzero

theorem IsApproxDP.chain_bound (M : Mechanism X Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {S T : Dataset X n} {r : ℕ} (hpath : ApproxDPReach S T r)
    (A : Set Z) (hA : MeasurableSet A) :
    M.kernel S A ≤ approxDPFactor ε ^ r * M.kernel T A +
      approxDPDefect δ * approxDPGeom (approxDPFactor ε) r := by
  have hAtMost : ∀ U V, AtMostOneChange U V → ∀ B : Set Z, MeasurableSet B →
      M.kernel U B ≤ approxDPFactor ε * M.kernel V B + approxDPDefect δ :=
    (isApproxDP_iff_atMostOneChange M hε hδ).mp hM
  induction hpath with
  | refl U => simp
  | @step U V W r hUV hVW ih =>
      have hfirst := hAtMost U V hUV A hA
      have htail := ih
      calc
        M.kernel U A ≤ approxDPFactor ε * M.kernel V A + approxDPDefect δ := hfirst
        _ ≤ approxDPFactor ε *
              (approxDPFactor ε ^ r * M.kernel W A +
                approxDPDefect δ * approxDPGeom (approxDPFactor ε) r) +
              approxDPDefect δ := by
          exact add_le_add (mul_le_mul_right htail _) le_rfl
        _ = approxDPFactor ε ^ (r + 1) * M.kernel W A +
              approxDPDefect δ * approxDPGeom (approxDPFactor ε) (r + 1) := by
          simp only [pow_succ, approxDPGeom_succ, mul_add]
          ring

/-- The same finite-chain bound with the defect written as an explicit sum. -/
theorem IsApproxDP.chain_bound_sum (M : Mechanism X Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {S T : Dataset X n} {r : ℕ} (hpath : ApproxDPReach S T r)
    (A : Set Z) (hA : MeasurableSet A) :
    M.kernel S A ≤ approxDPFactor ε ^ r * M.kernel T A +
      approxDPDefect δ * (∑ j ∈ Finset.range r, approxDPFactor ε ^ j) := by
  simpa only [approxDPGeom_eq_sum] using
    IsApproxDP.chain_bound M hM hε hδ hpath A hA

/- The zero-epsilon endpoint has a purely additive defect. -/
theorem IsApproxDP.chain_bound_zero_epsilon (M : Mechanism X Z n) {δ : ℝ}
    (hM : IsApproxDP M 0 δ) (hδ : 0 ≤ δ)
    {S T : Dataset X n} {r : ℕ} (hpath : ApproxDPReach S T r)
    (A : Set Z) (hA : MeasurableSet A) :
    M.kernel S A ≤ M.kernel T A + approxDPDefect δ * (r : ℝ≥0∞) := by
  have h := IsApproxDP.chain_bound_sum M hM (by norm_num) hδ hpath A hA
  simpa [approxDPFactor, approxDPDefect, Finset.sum_const, nsmul_eq_mul] using h

/- A record-level version obtained by replacing each coordinate once. -/
theorem IsApproxDP.dataset_chain_bound (M : Mechanism X Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (S T : Dataset X n) (A : Set Z) (hA : MeasurableSet A) :
    M.kernel S A ≤ approxDPFactor ε ^ n * M.kernel T A +
      approxDPDefect δ * (∑ j ∈ Finset.range n, approxDPFactor ε ^ j) := by
  exact IsApproxDP.chain_bound_sum M hM hε hδ
    (approxDPReach_of_datasets S T) A hA

theorem IsApproxDP.dataset_chain_bound_zero_epsilon (M : Mechanism X Z n) {δ : ℝ}
    (hM : IsApproxDP M 0 δ) (hδ : 0 ≤ δ)
    (S T : Dataset X n) (A : Set Z) (hA : MeasurableSet A) :
    M.kernel S A ≤ M.kernel T A + approxDPDefect δ * (n : ℝ≥0∞) := by
  exact IsApproxDP.chain_bound_zero_epsilon M hM hδ
    (approxDPReach_of_datasets S T) A hA

end FormalDP
end
