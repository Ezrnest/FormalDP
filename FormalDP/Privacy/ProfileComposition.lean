import FormalDP.Privacy.Profile
import FormalDP.Privacy.RecordContraction

/-!
# Finite profile composition and chaining

Finite lists of possibly different profile displacements have exactly the
factor and defect of their sum. The same file records the deterministic
finite-prefix form of the profile constraint. It
is useful when a record replacement path or a finite partition path is known
to have one-step metric displacement at most `d`.  The statement keeps the
pathwise assumption explicit; it does not identify a product-experiment TV
distance with a record metric.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace FormalDP

/-- Exact affine budget of any finite list of profile displacements.
This is an algebraic identity even for signed increments; nonnegative
distances and a valid share are imposed when it is used for privacy. -/
theorem approxDPBudgetFin_profile (κ : ℝ) (m : ℕ) (d : Fin m → ℝ) :
    approxDPBudgetFin m (fun i => κ*d i) (fun i => dpProfileDelta κ (d i)) =
      (κ * ∑ i, d i, dpProfileDelta κ (∑ i, d i)) := by
  induction m with
  | zero => simp [approxDPBudgetFin, dpProfileDelta, dpProfilePhi_zero]
  | succ m ih =>
    rw [approxDPBudgetFin, ih, approxDPBudgetStep, Fin.sum_univ_castSucc]
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      rw [add_comm (∑ i : Fin m, d i.castSucc) (d (Fin.last m))]
      simp only [dpProfileDelta, dpProfilePhi_add]
      ring

variable {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
  [PseudoMetricSpace E]

theorem ProfileKernel.chain_event_le
    {κ : ℝ} (K : ProfileKernel κ E Z) (x : ℕ → E) (d : ℝ) (r : ℕ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : 0 ≤ d)
    (hstep : ∀ i : ℕ, dist (x i) (x (i + 1)) ≤ d)
    (A : Set Z) (hA : MeasurableSet A) :
    K.kernel (x 0) A ≤ profileFactor κ d ^ r * K.kernel (x r) A +
      profileDefect κ d * (∑ j ∈ Finset.range r, profileFactor κ d ^ j) := by
  let c : ℝ≥0∞ := profileFactor κ d
  let e : ℝ≥0∞ := profileDefect κ d
  have hc : ∀ i : ℕ, profileFactor κ (dist (x i) (x (i + 1))) ≤ c := by
    intro i
    exact profileFactor_mono_of_le hκ (hstep i)
  have he : ∀ i : ℕ, profileDefect κ (dist (x i) (x (i + 1))) ≤ e := by
    intro i
    exact profileDefect_mono_of_le hκ hκ1 dist_nonneg (hstep i)
  have hgeom : ∀ q : ℕ,
      c * (∑ j ∈ Finset.range q, c ^ j) + 1 =
        ∑ j ∈ Finset.range (q + 1), c ^ j := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      calc
        c * (∑ j ∈ Finset.range (q + 1), c ^ j) + 1 =
            (c * (∑ j ∈ Finset.range q, c ^ j) + 1) + c * c ^ q := by
              rw [Finset.sum_range_succ, mul_add]
              ac_rfl
        _ = (∑ j ∈ Finset.range (q + 1), c ^ j) + c * c ^ q := by rw [ih]
        _ = (∑ j ∈ Finset.range (q + 1), c ^ j) + c ^ (q + 1) := by
              congr 1
              rw [pow_succ, mul_comm]
        _ = ∑ j ∈ Finset.range (q + 1 + 1), c ^ j := by
              symm
              rw [Finset.sum_range_succ]
  have aux : ∀ s q : ℕ,
      K.kernel (x s) A ≤ c ^ q * K.kernel (x (s + q)) A +
        e * (∑ j ∈ Finset.range q, c ^ j) := by
    intro s q
    induction q generalizing s with
    | zero => simp
    | succ q ih =>
      have hp := K.profile (x s) (x (s + 1)) A hA
      have hp' : K.kernel (x s) A ≤ c * K.kernel (x (s + 1)) A + e := by
        exact hp.trans <| add_le_add
          (mul_le_mul_of_nonneg_right (hc s) (by exact bot_le)) (he s)
      calc
        K.kernel (x s) A ≤ c * K.kernel (x (s + 1)) A + e := hp'
        _ ≤ c * (c ^ q * K.kernel (x (s + 1 + q)) A +
            e * (∑ j ∈ Finset.range q, c ^ j)) + e := by
          exact add_le_add (mul_le_mul_right (ih (s + 1)) c) le_rfl
        _ = c * (c ^ q * K.kernel (x (s + (q + 1))) A) +
            e * (c * (∑ j ∈ Finset.range q, c ^ j) + 1) := by
          have hs : s + 1 + q = s + (q + 1) := by omega
          rw [hs]
          simp only [mul_add]
          ac_rfl
        _ = c ^ (q + 1) * K.kernel (x (s + (q + 1))) A +
            e * (∑ j ∈ Finset.range (q + 1), c ^ j) := by
          rw [hgeom q, pow_succ]
          ac_rfl
  simpa [c, e] using aux 0 r

end FormalDP
