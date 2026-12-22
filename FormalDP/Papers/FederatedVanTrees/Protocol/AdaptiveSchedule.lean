import FormalDP.Papers.FederatedVanTrees.Protocol.ProtocolExamples
import FormalDP.Privacy.PathwiseComposition

/-!
# Publicly selected senders and adaptive spending

The privacy budget in the definition is a number fixed before the
experiment. A history-dependent speaking order is valid when the sum
of actual charges is bounded by that number almost surely.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol
variable {ι : Type*} [Fintype ι] {G M A : Type*}
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    {n : ι → ℕ}

namespace RoundProtocol
variable (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Data" => Family (fun i => Dataset (X i) (n i))
local notation "Hist" => History G (Batch ι M A)

local notation "Stage" => Configuration G (Batch ι M A) H

/-- Add the cost chosen before the last round to the preceding total. -/
def spent (cost : (t : ℕ) → ι → Hist t → ℝ) (i : ι) : (t : ℕ) → Hist t → ℝ
  | 0, _ => 0
  | t+1, g => spent cost i t (previous g) + cost t i (previous g)

theorem step_previous (x : Data) (t : ℕ) (s : Stage t) :
    (P.step x t s).map (fun z => previous z.1) = Measure.dirac s.1 := by
  have hk : Measurable (fun r => (P.response s r).map (finish s r)) :=
    (P.finishKernel t).measurable.comp measurable_prodMk_left
  have hm : Measurable (fun z : Stage (t+1) => previous z.1) :=
    measurable_previous.comp measurable_fst
  rw [P.step_apply, map_bind_output _ _ hk _ hm]
  have he (r : Draws M H) :
      ((P.response s r).map (finish s r)).map (fun z => previous z.1) = Measure.dirac s.1 := by
    have hf : Measurable (finish s r) := measurable_finish.comp
      (show Measurable (Prod.mk (s,r) : A → _) from measurable_prodMk_left)
    rw [Measure.map_map hm hf]
    simp [Function.comp_def, finish, previous_extend]
  simp_rw [he]
  simp

variable [∀ i, Unique (H i)]

theorem step_divergence_le (t : ℕ) (i : ι) (x y : Data) (s : Stage t) (b : ℝ)
    (hi : Adjacent (x i) (y i)) (hxy : ∀ j, j ≠ i → x j = y j)
    (h : FormalDP.IsZCDP (P.message t i s.1) b) (a : RenyiOrder) :
    renyiDivergence a (P.step x t s) (P.step y t s) ≤ ((a : ℝ) * b : ℝ) := by
  rw [step, step, Kernel.comp_apply, Kernel.comp_apply, Kernel.prod_apply,
    Kernel.prod_apply, Kernel.id_apply]
  refine (renyiDivergence_kernel_le a _ _ _).trans ?_
  rw [Measure.dirac_prod, Measure.dirac_prod]
  exact (renyiDivergence_map_le a _ _ _ measurable_prodMk_left).trans
    (P.draw_divergence_le t i x y s b hi hxy h a)

variable [∀ t, MeasurableSingletonClass (History G (Batch ι M A) t)]

/-- Adaptive round costs. The total is capped for each fixed input,
almost surely under the actual protocol law at that input. -/
theorem adaptive_zcdp (T : ℕ)
    (cost : (t : ℕ) → ι → Hist t → ℝ) (ρ : ι → ℝ)
    (h : ∀ t, t < T → ∀ i (x : Data), ∀ᵐ g ∂P.publicAt x t,
      FormalDP.IsZCDP (P.message t i g) (cost t i g))
    (hcap : ∀ i (x : Data), ∀ᵐ g ∂P.publicAt x T, spent cost i T g ≤ ρ i) :
    P.IsZCDP T ρ := by
  intro i x y hi hxy a
  have hz : P.LocalBudgets 0 (fun _ _ => 0) := fun _ h => (Nat.not_lt_zero _ h).elim
  have hbase : renyiDivergence a (P.stateLaw x 0) (P.stateLaw y 0) ≤ (0 : ℝ) := by
    simpa using P.stateLaw_budget 0 _ hz i x y hi hxy a
  have hrev : P.stateLaw y 0 ≪ P.stateLaw x 0 :=
    ((renyiDivergence_le_iff_ac_integral a _ _ _).mp
      (P.stateLaw_budget 0 _ hz i y x hi.symm (fun j hj => (hxy j hj).symm) a)).1
  refine (renyiDivergence_map_le a (P.stateLaw x T) (P.stateLaw y T) _ measurable_fst).trans ?_
  have hb := renyiDivergence_pathwise_le a T (P.stateLaw x) (P.stateLaw y)
    (P.step x) (P.step y) (fun t _ => by rw [stateLaw]) (fun t _ => by rw [stateLaw])
    0 ((a : ℝ) * ρ i) hbase hrev (fun t s => (a : ℝ) * spent cost i t s.1)
    (fun t s => (a : ℝ) * cost t i s.1) (fun s => by simp [spent])
  rw [zero_add] at hb
  refine hb ?_ ?_
  · intro t ht
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (h t ht i x)] with s hs
    have hback := P.step_divergence_le t i y x s _ hi.symm (fun j hj => (hxy j hj).symm) hs a
    refine ⟨((renyiDivergence_le_iff_ac_integral a _ _ _).mp hback).1,
      P.step_divergence_le t i x y s _ hi hxy hs a, ?_⟩
    have hh : ∀ᵐ g ∂(P.step x t s).map (fun z => previous z.1), g = s.1 := by
      rw [P.step_previous]
      simp
    filter_upwards [ae_of_ae_map (show Measurable (fun z : Stage (t+1) => previous z.1)
      from measurable_previous.comp measurable_fst).aemeasurable hh] with z hz'
    rw [spent, hz', mul_add]
  · filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hcap i x)] with s hs
    exact mul_le_mul_of_nonneg_left hs (zero_le_one.trans a.property.le)

/-- `ex:ordered-sequential-protocol` with public, history-dependent
senders. Only the active sender pays. The total must fit a fixed cap
for each client on almost every realized path at every input. -/
theorem adaptive_ordered_zcdp [DecidableEq ι] (T : ℕ)
    (who : (t : ℕ) → Hist t → ι) (cost : (t : ℕ) → Hist t → ℝ) (ρ : ι → ℝ)
    (h : ∀ t, t < T → ∀ x : Data, ∀ᵐ g ∂P.publicAt x t,
      FormalDP.IsZCDP (P.message t (who t g) g) (cost t g) ∧
      ∀ j, j ≠ who t g → ∀ d, (P.message t j g).kernel d = Measure.dirac P.null)
    (hcap : ∀ i (x : Data), ∀ᵐ g ∂P.publicAt x T,
      spent (fun t j z => if who t z = j then cost t z else 0) i T g ≤ ρ i) :
    P.IsZCDP T ρ := by
  refine P.adaptive_zcdp T _ ρ ?_ hcap
  intro t ht i x
  filter_upwards [h t ht x] with g hg
  split
  next hi => subst i; exact hg.1
  next hi =>
    intro d e _ a
    rw [hg.2 i (Ne.symm hi) d, hg.2 i (Ne.symm hi) e, renyiDivergence_self]
    simp


end RoundProtocol
end FormalDP
end
