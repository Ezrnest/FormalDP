import FormalDP.Papers.FederatedVanTrees.Protocol.AdaptiveSchedule
import FormalDP.PrivateStatistics.PrefixPrivacy

/-!
# Roundwise and sequential privacy on a countable path

As in the examples of Section II, there is no hidden state in these
sufficient conditions. The mechanisms may reuse the same data and
depend on every previous message and public record.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [DecidableEq ι] {G : Type*} [MeasurableSpace G]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Unique (H i)]
    {n : ι → ℕ}
local notation "Data" => Family (fun i => Dataset (X i) (n i))

namespace RoundProtocol
variable [Nonempty ι] {M A : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Hist" => History G (Batch ι M A)
local notation "Path" => PublicPath G (Batch ι M A)

/-- A common bound on all partial charges suffices even for an
infinite public path. There is no assumption on impossible histories. -/
theorem path_roundwise_zcdp (b : ℕ → ι → ℝ) (ρ : ι → ℝ)
    (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t, FormalDP.IsZCDP (P.message t i g) (b t i))
    (hcap : ∀ i T, ∑ t ∈ Finset.range T, b t i ≤ ρ i) :
    P.IsPathZCDP ρ := by
  apply (P.path_zcdp_iff_prefixes ρ).mpr
  intro T i x y hi hxy a
  refine (P.roundwise_zcdp T b (fun t _ => h t) i x y hi hxy a).trans ?_
  exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (hcap i T)
    (zero_le_one.trans a.property.le))

/-- The sum in Example II.2 for nonnegative summable budgets. -/
theorem summable_roundwise_zcdp (b : ℕ → ι → ℝ) (hb : ∀ t i, 0 ≤ b t i)
    (hs : ∀ i, Summable (fun t => b t i))
    (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t, FormalDP.IsZCDP (P.message t i g) (b t i)) :
    P.IsPathZCDP (fun i => ∑' t, b t i) :=
  P.path_roundwise_zcdp b _ h fun i T => (hs i).sum_le_tsum (Finset.range T) (fun t _ => hb t i)

/-- The ordered protocol charges only actual speakers, including
clients that speak infinitely often or never. -/
theorem summable_ordered_zcdp (who : ℕ → ι) (cost : ℕ → ℝ)
    (hc : ∀ t, 0 ≤ cost t) (hs : ∀ i, Summable (fun t => if who t = i then cost t else 0))
    (h : ∀ t (x : Data), ∀ᵐ g ∂P.publicAt x t,
      FormalDP.IsZCDP (P.message t (who t) g) (cost t) ∧
        ∀ j, j ≠ who t → ∀ d, (P.message t j g).kernel d = Measure.dirac P.null) :
    P.IsPathZCDP (fun i => ∑' t, if who t = i then cost t else 0) := by
  refine P.summable_roundwise_zcdp (fun t i => if who t = i then cost t else 0)
    (fun t _ => by split <;> first | exact hc t | exact le_rfl) hs ?_
  intro t i x
  filter_upwards [h t x] with g hg
  split
  next hi => subst i; exact hg.1
  next hi =>
    intro d e _ a
    rw [hg.2 i (Ne.symm hi) d, hg.2 i (Ne.symm hi) e, renyiDivergence_self]
    simp

variable [StandardBorelSpace G]

theorem path_adaptive_zcdp (cost : (t : ℕ) → ι → Hist t → ℝ) (ρ : ι → ℝ)
    (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t,
      FormalDP.IsZCDP (P.message t i g) (cost t i g))
    (hcap : ∀ i T (x : Data), ∀ᵐ g ∂P.publicAt x T, spent cost i T g ≤ ρ i) :
    P.IsPathZCDP ρ :=
  (P.path_zcdp_iff_prefixes ρ).mpr fun T =>
    P.adaptive_zcdp T cost ρ (fun t _ => h t) (fun i => hcap i T)

/-- Example II.3 with publicly selected costs and speakers. -/
theorem path_adaptive_ordered_zcdp (who : (t : ℕ) → Hist t → ι)
    (cost : (t : ℕ) → Hist t → ℝ) (ρ : ι → ℝ)
    (h : ∀ t (x : Data), ∀ᵐ g ∂P.publicAt x t,
      FormalDP.IsZCDP (P.message t (who t g) g) (cost t g) ∧
        ∀ j, j ≠ who t g → ∀ d, (P.message t j g).kernel d = Measure.dirac P.null)
    (hcap : ∀ i T (x : Data), ∀ᵐ g ∂P.publicAt x T,
      spent (fun t j z => if who t z = j then cost t z else 0) i T g ≤ ρ i) :
    P.IsPathZCDP ρ :=
  (P.path_zcdp_iff_prefixes ρ).mpr fun T =>
    P.adaptive_ordered_zcdp T who cost ρ (fun t _ => h t) (fun i => hcap i T)

end RoundProtocol
end FormalDP
end
