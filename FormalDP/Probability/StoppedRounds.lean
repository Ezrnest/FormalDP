import FormalDP.Probability.PublicStopping
import FormalDP.Probability.RoundProtocol

/-!
# Stop a simultaneous protocol without releasing subsequent draws

On the first round after a stop every client sends a fixed null value
and clears its local state. The public response is then constant. A
finite-horizon identity for the joint state, including all private
updates, proves the exact public law for each prefix.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

namespace RoundProtocol
open scoped Classical
variable {ι G M A : Type*}
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    {D H : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (H i)]
    (P : RoundProtocol G D H M A) (S : PublicStopping G (Batch ι M A))
    (c : Family H)
local notation "Data" => Family D
local notation "States" => Family H
local notation "Pick" => Draws M H
local notation "Msg" => Batch ι M A
local notation "Hist" => History G (Batch ι M A)
local notation "Stage" => Configuration G (Batch ι M A) H

def emptyRound : Msg := (fun _ => P.null,P.blank)

def stopped : RoundProtocol G D H M A where
  publicLaw := P.publicLaw
  null := P.null
  blank := P.blank
  initial := P.initial
  initial_markov := P.initial_markov
  localStep t i := Kernel.piecewise (measurable_fst (S.measurable_byTime t))
    (Kernel.const _ (Measure.dirac (P.null,c i))) (P.localStep t i)
  local_markov t i := by infer_instance
  server t := Kernel.piecewise (measurable_fst (S.measurable_byTime t))
    (Kernel.const _ (Measure.dirac P.blank)) (P.server t)
  server_markov t := by infer_instance

def reset : (t : ℕ) → Stage t → States
  | 0, s => s.2
  | t+1, s => if previous s.1 ∈ S.byTime t then c else s.2

def maskedState (t : ℕ) (s : Stage t) : Stage t :=
  (S.mask P.emptyRound t s.1,reset S c t s)

theorem measurable_maskedState (t : ℕ) : Measurable (P.maskedState S c t) := by
  refine ((S.measurable_mask _ _).comp measurable_fst).prodMk ?_
  cases t with
  | zero => exact measurable_snd
  | succ t =>
      exact Measurable.ite ((measurable_previous.comp measurable_fst) (S.measurable_byTime t))
        measurable_const measurable_snd

theorem maskedState_zero (s : Stage 0) : P.maskedState S c 0 s = s :=
  Prod.ext (Prod.ext rfl (funext fun j => Fin.elim0 j)) rfl

theorem maskedState_active {t : ℕ} (s : Stage t) (h : s.1 ∉ S.byTime t) :
    P.maskedState S c t s = s := by
  refine Prod.ext (S.mask_active _ h) ?_
  change reset S c t s = s.2
  cases t with
  | zero => rfl
  | succ t =>
      rw [reset, ite_eq_right (fun h₀ => h ((S.byTime_iff _).mpr (Or.inl h₀)))]

theorem maskedState_finish {t : ℕ} (s : Stage t) (r : Pick) (a : A) :
    P.maskedState S c (t+1) (finish s r a) =
      if s.1 ∈ S.byTime t then
        (HiddenProtocol.extend (S.mask P.emptyRound t s.1) P.emptyRound,c)
      else finish s r a := by
  simp only [maskedState, finish, S.mask_extend, reset, previous_extend]
  by_cases h : s.1 ∈ S.byTime t
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, S.mask_active _ h]

variable [Fintype ι]

theorem stopped_draw (x : Data) (t : ℕ) (s : Stage t) :
    (P.stopped S c).drawKernel x t s =
      if s.1 ∈ S.byTime t then Measure.dirac (fun i => (P.null,c i))
      else P.drawKernel x t s := by
  change Measure.pi (fun i => (P.stopped S c).localStep t i (s.1,x i,s.2 i)) = _
  simp only [stopped, Kernel.piecewise_apply, Kernel.const_apply, Set.mem_preimage]
  by_cases h : s.1 ∈ S.byTime t
  · simp only [ite_eq_left h]
    let f := fun (i : ι) (_ : Unit) => (P.null,c i)
    have he := Measure.pi_map_pi (μ := fun _ : ι => Measure.dirac ()) (f := f)
      (fun _ => measurable_const.aemeasurable)
    change (Measure.pi (fun _ : ι => Measure.dirac ())).map (fun _ => fun i => (P.null,c i)) =
      Measure.pi (fun i => (Measure.dirac ()).map (fun _ => (P.null,c i))) at he
    simpa only [Measure.map_const, measure_univ, one_smul] using he.symm
  · simp only [ite_eq_right h]; rfl

omit [Fintype ι] in
theorem stopped_response {t : ℕ} (s : Stage t) (r : Pick) :
    (P.stopped S c).response s r =
      if s.1 ∈ S.byTime t then Measure.dirac P.blank else P.response s r := by
  simp only [stopped, response, Kernel.piecewise_apply, Kernel.const_apply, Set.mem_preimage]

theorem stopped_step (x : Data) (t : ℕ) (s : Stage t) :
    (P.stopped S c).step x t s =
      if s.1 ∈ S.byTime t then Measure.dirac (HiddenProtocol.extend s.1 P.emptyRound,c)
      else P.step x t s := by
  rw [step_apply, stopped_draw]
  by_cases h : s.1 ∈ S.byTime t
  · have hm (r : Pick) : Measurable (finish s r) :=
      measurable_finish.comp (measurable_const (a := (s,r)) |>.prodMk measurable_id)
    have he (r : Pick) := Measure.map_dirac' (hm r) P.blank
    simp only [stopped_response, ite_eq_left h, he]
    rw [Measure.dirac_bind]
    · rfl
    · exact Measure.measurable_dirac.comp (measurable_finish.comp
        (((measurable_const (a := s)).prodMk measurable_id).prodMk (measurable_const (a := P.blank))))
  · simp only [ite_eq_right h, stopped_response, step_apply]

theorem step_maskedState (x : Data) (t : ℕ) (s : Stage t) :
    (P.stopped S c).step x t (P.maskedState S c t s) =
      (P.step x t s).map (P.maskedState S c (t+1)) := by
  have hm (r : Pick) : Measurable (finish s r) :=
    measurable_finish.comp ((measurable_const (a := (s,r))).prodMk measurable_id)
  have hk : Measurable (fun r : Pick => (P.response s r).map (finish s r)) :=
    (P.finishKernel t).measurable.comp
      ((measurable_const (a := s)).prodMk measurable_id)
  rw [P.stopped_step, P.step_apply x t s,
    map_bind_output _ _ hk _ (P.measurable_maskedState S c (t+1))]
  have he : (P.maskedState S c t s).1 ∈ S.byTime t ↔ s.1 ∈ S.byTime t :=
    S.mask_byTime _ t _
  by_cases h : s.1 ∈ S.byTime t
  · rw [ite_eq_left (he.mpr h)]
    have hr (r : Pick) : ((P.response s r).map (finish s r)).map
        (P.maskedState S c (t+1)) =
        Measure.dirac (HiddenProtocol.extend (S.mask P.emptyRound t s.1) P.emptyRound,c) := by
      rw [Measure.map_map (P.measurable_maskedState S c _) (hm r)]
      simp only [Function.comp_def, maskedState_finish, ite_eq_left h, Measure.map_const,
        measure_univ, one_smul]
    simp_rw [hr]
    rw [Measure.bind_const, measure_univ, one_smul]
    rfl
  · rw [ite_eq_right (mt he.mp h), P.maskedState_active S c s h, step_apply]
    apply congrArg (Measure.bind _)
    funext r
    rw [Measure.map_map (P.measurable_maskedState S c _) (hm r)]
    simp only [Function.comp_def, maskedState_finish, ite_eq_right h]

theorem stopped_stateLaw (x : Data) (t : ℕ) :
    (P.stopped S c).stateLaw x t = (P.stateLaw x t).map (P.maskedState S c t) := by
  induction t with
  | zero =>
    rw [show P.maskedState S c 0 = id from funext (P.maskedState_zero S c), Measure.map_id]
    rfl
  | succ t ih =>
    rw [stateLaw, ih, bind_map_input _ _ (P.measurable_maskedState S c t) _ (Kernel.measurable _),
      stateLaw, map_bind_output _ _ (Kernel.measurable _) _ (P.measurable_maskedState S c _)]
    exact congrArg (Measure.bind _) (funext (P.step_maskedState S c x t))

theorem stopped_publicAt (x : Data) (t : ℕ) :
    (P.stopped S c).publicAt x t = (P.publicAt x t).map (S.mask P.emptyRound t) := by
  rw [publicAt, publicAt, P.stopped_stateLaw, Measure.map_map measurable_fst
    (P.measurable_maskedState S c t), Measure.map_map (S.measurable_mask _ t) measurable_fst]
  rfl

end RoundProtocol
end FormalDP
end
