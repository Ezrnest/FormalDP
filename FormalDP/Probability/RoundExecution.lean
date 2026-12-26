import FormalDP.Probability.RoundSerial

/-!
# Equality of the serial and simultaneous experiments

Condition on the entire state before a round, pre-draw the independent
local updates and use one at a time. Resampling the next site's entry
integrates its kernel without changing the product law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

/-- Integrating one site again, with all other draws fixed, leaves the
full product law unchanged after any measurable readout. -/
theorem pi_bind_replace {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ i, MeasurableSpace (R i)] {V : Type*} [MeasurableSpace V]
    (ν : ∀ i, Measure (R i)) [∀ i, IsProbabilityMeasure (ν i)] (i : ι)
    (f : Family R → V) (hf : Measurable f) :
    (Measure.pi ν).bind (fun r => (ν i).map (fun y => f (Function.update r i y))) =
      (Measure.pi ν).map f := by
  let g := fun z : R i × Family R => f (Function.update z.2 i z.1)
  have hg : Measurable g := hf.comp (measurable_dependent_update i)
  have hk : Measurable (fun r => (ν i).map (fun y => f (Function.update r i y))) :=
    (kernelWithInput (Kernel.const _ (ν i)) (fun r y => f (Function.update r i y))
      (hg.comp measurable_swap)).measurable
  have he : ((ν i).prod (Measure.pi ν)).map g = (Measure.pi ν).map f := by
    have h := pi_dependent_update_replace ν i (ν i)
    rw [Function.update_eq_self] at h
    have h' := congrArg (Measure.map f) h
    rw [Measure.map_map hf (measurable_dependent_update i)] at h'
    exact h'
  rw [← he]
  ext B hB
  rw [Measure.bind_apply hB hk.aemeasurable, Measure.map_apply hg hB,
    Measure.prod_apply_symm (hg hB)]
  exact lintegral_congr fun r => Measure.map_apply (hg.comp measurable_prodMk_right) hB

variable {ι : Type*} {G M A : Type*}
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    {D H : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (H i)]

namespace RoundProtocol
variable (P : RoundProtocol G D H M A)
local notation "Data" => Family D
local notation "States" => Family H
local notation "Pick" => Draws M H
local notation "Msg" => Batch ι M A
local notation "Hist" => History G (Batch ι M A)
local notation "Stage" => Configuration G (Batch ι M A) H
variable (L : RoundLayout ι M A)
local notation "Flat" => History G (M × A)
local notation "Serial" => Configuration G (M × A) H

variable [Fintype ι]

/-- Distribution of the prefix within a round, taken from independent
local draws with the original pre-round inputs. -/
def withinBlock (x : Data) (t k : ℕ) : Kernel (Stage t) (Serial (L.offset t + k)) :=
  kernelWithInput (P.drawKernel x t) (fun s => during L s k) (measurable_during L t k)

instance (x : Data) (t k : ℕ) : IsMarkovKernel (P.withinBlock L x t k) := by
  exact ⟨fun s => inferInstanceAs (IsProbabilityMeasure ((P.drawKernel x t s).map (during L s k)))⟩

theorem withinBlock_apply (x : Data) (t k : ℕ) (s : Stage t) :
    P.withinBlock L x t k s = (P.drawKernel x t s).map (during L s k) := rfl

theorem withinBlock_zero (x : Data) (t : ℕ) (s : Stage t) :
    P.withinBlock L x t 0 s = Measure.dirac (pack L s) := by
  rw [P.withinBlock_apply, show during L s 0 = fun _ => pack L s from
    funext (during_zero L s)]
  simp

variable [DecidableEq ι] [MeasurableSpace ι]

theorem withinBlock_local (x : Data) (t : ℕ) (s : Stage t) (i : ι) :
    (P.withinBlock L x t (L.index i).val s).bind
      ((P.serial L).nextLaw x (L.offset t + (L.index i).val)) =
    P.withinBlock L x t ((L.index i).val+1) s := by
  have hm (k : ℕ) : Measurable (during L s k) :=
    (measurable_during L t k).comp (measurable_const.prodMk measurable_id)
  rw [P.withinBlock_apply, bind_map_input _ _ (hm _) _ (P.measurable_nextLaw L x _),
    P.withinBlock_apply]
  simp_rw [P.local_law]
  exact pi_bind_replace (fun j => P.localStep t j (s.1,x j,s.2 j)) i _ (hm _)

theorem withinBlock_public (x : Data) (t : ℕ) (s : Stage t) :
    (P.withinBlock L x t L.size s).bind
      ((P.serial L).nextLaw x (L.offset t + L.size)) =
    (P.step x t s).map (pack L) := by
  have hm : Measurable (during L s L.size) :=
    (measurable_during L t L.size).comp (measurable_const.prodMk measurable_id)
  have hk : Measurable (fun r => (P.response s r).map (finish s r)) :=
    (P.finishKernel t).measurable.comp measurable_prodMk_left
  rw [P.withinBlock_apply, bind_map_input _ _ hm _ (P.measurable_nextLaw L x _),
    P.step_apply, map_bind_output _ _ hk _ (measurable_pack L _)]
  refine congrArg (Measure.bind (P.drawKernel x t s)) (funext fun r => ?_)
  have hf : Measurable (finish s r) := measurable_finish.comp
    (show Measurable (Prod.mk (s,r) : A → _) from measurable_prodMk_left)
  rw [P.public_law, Measure.map_map (measurable_pack L _) hf]
  rfl

/-- All private states and the entire public transcript have the same
joint law at every block boundary, including the initial state. -/
theorem serial_stateLaw (x : Data) (t : ℕ) :
    (P.serial L).stateLaw x (L.offset t) = (P.stateLaw x t).map (pack L) := by
  induction t with
  | zero =>
    change (P.publicLaw : Measure G).bind ((P.serial L).startLaw x) = _
    rw [stateLaw, map_bind_output _ _ (Kernel.measurable _) _ (measurable_pack L 0)]
    refine congrArg (Measure.bind (P.publicLaw : Measure G)) (funext fun g => ?_)
    let μ := Measure.pi fun i => P.initial i (g,x i)
    have hm : Measurable (start (H := H) (Y := Msg) g) := measurable_const.prodMk measurable_id
    change μ.map (start g) = (μ.map (start g)).map (pack L)
    rw [Measure.map_map (measurable_pack L 0) hm]
    refine congrArg (Measure.map · μ) (funext fun h => Prod.ext ?_ rfl)
    exact Prod.ext rfl (funext fun j => Fin.elim0 j)
  | succ t ih =>
    have hp : ∀ k, k ≤ L.size →
        (P.serial L).stateLaw x (L.offset t + k) =
        (P.stateLaw x t).bind (P.withinBlock L x t k) := by
      intro k hk
      induction k with
      | zero =>
        change (P.serial L).stateLaw x (L.offset t) = _
        rw [ih, show ⇑(P.withinBlock L x t 0) = fun s => Measure.dirac (pack L s)
          from funext (P.withinBlock_zero L x t), Measure.bind_dirac_eq_map _ (measurable_pack L _)]
      | succ k ihk =>
        let i := L.index.symm ⟨k,hk⟩
        have hi : (L.index i).val = k := by simp [i]
        change (P.serial L).stateLaw x (L.offset t + k + 1) = _
        rw [HiddenProtocol.stateLaw, ihk (Nat.le_of_succ_le hk),
          Measure.bind_bind (Kernel.aemeasurable _) (P.measurable_nextLaw L x _).aemeasurable]
        refine congrArg (Measure.bind _) (funext fun s => ?_)
        have h := P.withinBlock_local L x t s i
        rw [hi] at h
        exact h
    change (P.serial L).stateLaw x (L.offset t + L.size + 1) = _
    rw [HiddenProtocol.stateLaw, hp _ le_rfl, stateLaw,
      Measure.bind_bind (Kernel.aemeasurable _) (P.measurable_nextLaw L x _).aemeasurable,
      map_bind_output _ _ (Kernel.measurable _) _ (measurable_pack L _)]
    exact congrArg (Measure.bind _) (funext (P.withinBlock_public L x t))

/-- The extra positions reveal exactly the deterministic encoding of
the original public history. -/
theorem serial_publicAt (x : Data) (t : ℕ) :
    (P.serial L).publicAt x (L.offset t) = (P.publicAt x t).map L.encode := by
  rw [HiddenProtocol.publicAt, P.serial_stateLaw, publicAt,
    Measure.map_map measurable_fst (measurable_pack L _),
    Measure.map_map (L.measurable_encode _) measurable_fst]
  rfl

theorem decode_publicAt (x : Data) (t : ℕ) :
    ((P.serial L).publicAt x (L.offset t)).map (L.decode t) = P.publicAt x t := by
  rw [P.serial_publicAt, Measure.map_map (L.measurable_decode t _) (L.measurable_encode t),
    show L.decode t ∘ L.encode = (id : Hist t → Hist t) from funext (L.decode_encode (t := t)),
    Measure.map_id]


end RoundProtocol
end FormalDP
end
