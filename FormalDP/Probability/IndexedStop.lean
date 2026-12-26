import FormalDP.Probability.IndexedMask
import FormalDP.Probability.IndexedTrajectory

/-!
# Termination on the original sequence of public and private spaces

After the first signal, each public slot and each local state is
replaced by a fixed value of the appropriate type. The induction
keeps the complete state, so even the hidden states at the stopping
round retain their actual joint distribution.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
open HiddenProtocol (Family)
open IndexedHistory
namespace IndexedProtocol
open scoped Classical
variable {ι : Type*} {G : Type*} {D : ι → Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
local notation "Pick" => IndexedDraws M H
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A
variable (S : IndexedStopping G (IndexedBatch M A)) (y : ∀ t, IndexedBatch M A t)
    (c : ∀ t, Family (H t))

def stopped : IndexedProtocol G D H M A where
  publicLaw := P.publicLaw
  initial := P.initial
  initial_markov := P.initial_markov
  localStep t i := Kernel.piecewise (measurable_fst (S.measurable_byTime t))
    (Kernel.const _ (Measure.dirac ((y t).1 i,c (t+1) i))) (P.localStep t i)
  local_markov t i := by infer_instance
  server t := Kernel.piecewise (measurable_fst (S.measurable_byTime t))
    (Kernel.const _ (Measure.dirac (y t).2)) (P.server t)
  server_markov t := by infer_instance

def reset : (t : ℕ) → Stage t → Family (H t)
  | 0, s => s.2
  | t+1, s => if previous s.1 ∈ S.byTime t then c (t+1) else s.2

def maskedState (t : ℕ) (s : Stage t) : Stage t :=
  (S.mask y t s.1,reset S c t s)

theorem measurable_maskedState (t : ℕ) : Measurable (maskedState S y c t) := by
  refine ((S.measurable_mask _ _).comp measurable_fst).prodMk ?_
  cases t with
  | zero => exact measurable_snd
  | succ t =>
      exact Measurable.ite ((measurable_previous.comp measurable_fst) (S.measurable_byTime t))
        measurable_const measurable_snd

omit [∀ t i, MeasurableSpace (H t i)] in
theorem maskedState_zero (s : Stage 0) : maskedState S y c 0 s = s :=
  Prod.ext (Prod.ext rfl (funext fun j => Fin.elim0 j)) rfl

omit [∀ t i, MeasurableSpace (H t i)] in
theorem maskedState_active {t : ℕ} (s : Stage t) (h : s.1 ∉ S.byTime t) :
    maskedState S y c t s = s := by
  refine Prod.ext (S.mask_active _ h) ?_
  change reset S c t s = s.2
  cases t with
  | zero => rfl
  | succ t =>
      rw [reset, ite_eq_right (fun h₀ : previous s.1 ∈ S.byTime t => h (S.byTime_mono (Nat.le_succ t) h₀))]

omit [∀ t i, MeasurableSpace (H t i)] in
theorem maskedState_finish {t : ℕ} (s : Stage t) (r : Pick t) (a : A t) :
    maskedState S y c (t+1) (finish s r a) =
      if s.1 ∈ S.byTime t then
        (IndexedHistory.extend (S.mask y t s.1) (y t),c (t+1))
      else finish s r a := by
  simp only [maskedState, finish, S.mask_extend, reset, previous_extend]
  by_cases h : s.1 ∈ S.byTime t
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, S.mask_active _ h]

variable [Fintype ι]

theorem stopped_draw (x : Data) (t : ℕ) (s : Stage t) :
    (P.stopped S y c).drawLaw x s =
      if s.1 ∈ S.byTime t then Measure.dirac (fun i => ((y t).1 i,c (t+1) i))
      else P.drawLaw x s := by
  change Measure.pi (fun i => (P.stopped S y c).localStep t i (s.1,x i,s.2 i)) = _
  simp only [stopped, Kernel.piecewise_apply, Kernel.const_apply, Set.mem_preimage]
  by_cases h : s.1 ∈ S.byTime t
  · simp only [ite_eq_left h]
    let f := fun (i : ι) (_ : Unit) => ((y t).1 i,c (t+1) i)
    have he := Measure.pi_map_pi (μ := fun _ : ι => Measure.dirac ()) (f := f)
      (fun _ => measurable_const.aemeasurable)
    change (Measure.pi (fun _ : ι => Measure.dirac ())).map (fun _ => fun i => ((y t).1 i,c (t+1) i)) =
      Measure.pi (fun i => (Measure.dirac ()).map (fun _ => ((y t).1 i,c (t+1) i))) at he
    simpa only [Measure.map_const, measure_univ, one_smul] using he.symm
  · simp only [ite_eq_right h]; rfl

omit [Fintype ι] in
theorem stopped_response {t : ℕ} (s : Stage t) (r : Pick t) :
    (P.stopped S y c).response s r =
      if s.1 ∈ S.byTime t then Measure.dirac (y t).2 else P.response s r := by
  simp only [stopped, response, Kernel.piecewise_apply, Kernel.const_apply, Set.mem_preimage]

theorem stopped_step (x : Data) (t : ℕ) (s : Stage t) :
    (P.stopped S y c).stepLaw x t s =
      if s.1 ∈ S.byTime t then Measure.dirac (IndexedHistory.extend s.1 (y t),c (t+1))
      else P.stepLaw x t s := by
  rw [stepLaw, stopped_draw]
  by_cases h : s.1 ∈ S.byTime t
  · have hm (r : Pick t) : Measurable (finish s r) :=
      measurable_finish s r
    have he (r : Pick t) := Measure.map_dirac' (hm r) (y t).2
    simp only [stopped_response, ite_eq_left h, he]
    rw [Measure.dirac_bind]
    · rfl
    · apply Measure.measurable_dirac.comp
      exact (IndexedHistory.measurable_extend.comp
        (show Measurable (fun r : Pick t => (s.1, (fun i => (r i).1), (y t).2)) by fun_prop)).prodMk
        (by fun_prop)
  · simp only [ite_eq_right h, stopped_response, stepLaw]

theorem step_maskedState (x : Data) (t : ℕ) (s : Stage t) :
    (P.stopped S y c).stepLaw x t (maskedState S y c t s) =
      (P.stepLaw x t s).map (maskedState S y c (t+1)) := by
  have hm (r : Pick t) : Measurable (finish s r) := measurable_finish s r
  have hk : Measurable (fun r : Pick t => (P.response s r).map (finish s r)) :=
    (P.finishKernel t).measurable.comp
      ((measurable_const (a := s)).prodMk measurable_id)
  conv_rhs => rw [stepLaw]
  rw [P.stopped_step,
    map_bind_output _ _ hk _ (measurable_maskedState S y c (t+1))]
  have he : (maskedState S y c t s).1 ∈ S.byTime t ↔ s.1 ∈ S.byTime t :=
    S.mask_byTime _ t _
  by_cases h : s.1 ∈ S.byTime t
  · rw [ite_eq_left (he.mpr h)]
    haveI : IsProbabilityMeasure (P.drawLaw x s) :=
      inferInstanceAs (IsProbabilityMeasure (P.drawKernel x t s))
    haveI (r : Pick t) : IsProbabilityMeasure (P.response s r) := by
      unfold response
      infer_instance
    have hr (r : Pick t) : ((P.response s r).map (finish s r)).map
        (maskedState S y c (t+1)) =
        Measure.dirac (IndexedHistory.extend (S.mask y t s.1) (y t),c (t+1)) := by
      rw [Measure.map_map (measurable_maskedState S y c _) (hm r)]
      simp only [Function.comp_def, maskedState_finish, ite_eq_left h, Measure.map_const,
        measure_univ, one_smul]
    simp_rw [hr]
    rw [Measure.bind_const, measure_univ, one_smul]
    rfl
  · rw [ite_eq_right (mt he.mp h), maskedState_active S y c s h, stepLaw]
    apply congrArg (Measure.bind _)
    funext r
    rw [Measure.map_map (measurable_maskedState S y c _) (hm r)]
    simp only [Function.comp_def, maskedState_finish, ite_eq_right h]

theorem stopped_stateLaw (x : Data) (t : ℕ) :
    (P.stopped S y c).stateLaw x t = (P.stateLaw x t).map (maskedState S y c t) := by
  induction t with
  | zero =>
    rw [show maskedState S y c 0 = id from funext (maskedState_zero S y c), Measure.map_id]
    rfl
  | succ t ih =>
    rw [stateLaw, ih, bind_map_input _ _ (measurable_maskedState S y c t) _
      ((P.stopped S y c).step_measurable x t),
      stateLaw, map_bind_output _ _ (P.step_measurable x t) _ (measurable_maskedState S y c _)]
    exact congrArg (Measure.bind _) (funext (P.step_maskedState S y c x t))

theorem stopped_publicAt (x : Data) (t : ℕ) :
    (P.stopped S y c).publicAt x t = (P.publicAt x t).map (S.mask y t) := by
  rw [publicAt, publicAt, P.stopped_stateLaw, Measure.map_map measurable_fst
    (measurable_maskedState S y c t), Measure.map_map (S.measurable_mask _ t) measurable_fst]
  rfl

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]

theorem stopped_publicPath (x : Data) :
    (P.stopped S y c).publicPath x = (P.publicPath x).map (S.maskPath y) := by
  symm
  apply (P.stopped S y c).publicPath_unique
  intro t
  rw [S.maskPath_take_law, P.publicPath_take, P.stopped_publicAt]

theorem stopped_terminal (x : Data) :
    S.terminalKernel (P.stopped S y c).publicPath x = S.terminalKernel P.publicPath x := by
  rw [IndexedStopping.terminalKernel_apply,IndexedStopping.terminalKernel_apply,
    P.stopped_publicPath, S.terminal_mask_law]

theorem stopped_readout (x : Data) :
    (P.stopped S y c).publicPath x =
      (S.terminalKernel P.publicPath x).map (IndexedStopping.fill y) := by
  rw [IndexedStopping.terminalKernel_apply, P.stopped_publicPath, S.fill_terminal_law]

theorem stopped_terminates (x : Data) :
    (∀ᵐ g ∂(P.stopped S y c).publicPath x, S.terminates g) ↔
      ∀ᵐ g ∂P.publicPath x, S.terminates g := by
  rw [P.stopped_publicPath, ae_map_iff (S.measurable_maskPath y).aemeasurable S.measurable_terminates]
  simp only [S.terminates_maskPath]

end IndexedProtocol
end FormalDP
end
