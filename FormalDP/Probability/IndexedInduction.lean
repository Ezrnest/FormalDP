import FormalDP.Probability.IndexedBayes

/-!
# Posterior induction on actual simultaneous rounds

Use arbitrary nonnegative measurable tests of the transcript and all
private pairs. The forward law is the original recursion and the
conditional update is the product of the site disintegrations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol (Family)
open IndexedHistory
namespace IndexedProtocol

variable {ι : Type*} {G : Type*} {D : ι → Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
local notation "Pick" => IndexedDraws M H
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A
local notation "Loc" => IndexedPrivate D H
local notation "Bel" => Beliefs G D H M A
variable [Fintype ι] {t : ℕ}

/-- Read off the private pairs on the original experiment. -/
def assemble (x : Data) (s : Stage t) : Hist t × Loc t :=
  (s.1,fun i => (x i,s.2 i))

omit [Fintype ι] in
@[fun_prop] theorem measurable_assemble (t : ℕ) :
    Measurable (Function.uncurry (assemble (G := G) (H := H) (M := M) (A := A) (D := D) (t := t))) :=
  measurable_snd.fst.prodMk (measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd.snd))

/-- The expected test after one round starting from a public record
and the entire current private tuple. -/
def nextTest (f : Hist (t+1) × Loc (t+1) → ℝ≥0∞) (z : Hist t × Loc t) :=
  ∫⁻ r, ∫⁻ a, f (extend z.1 ((fun i => (r i).1),a), fun i => ((z.2 i).1,(r i).2))
    ∂P.server t (z.1,fun i => (r i).1) ∂Measure.pi (fun i => P.localStep t i (z.1,z.2 i))

theorem measurable_nextTest {f : Hist (t+1) × Loc (t+1) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (P.nextTest f) := by
  let L : Kernel (Hist t × Loc t) (Pick t) := independentKernel (fun i =>
    (P.localStep t i).comap (fun z : Hist t × Loc t => (z.1,z.2 i)) (by fun_prop))
  let K : Kernel ((Hist t × Loc t) × Pick t) (A t) := (P.server t).comap
    (fun z => (z.1.1,fun i => (z.2 i).1)) (by fun_prop)
  haveI : IsMarkovKernel L := by unfold L; infer_instance
  haveI : IsMarkovKernel K := by unfold K; infer_instance
  refine Measurable.lintegral_kernel_prod_right' (κ := L) (f := fun z =>
    ∫⁻ a, f (extend z.1.1 ((fun i => (z.2 i).1),a), fun i => ((z.1.2 i).1,(z.2 i).2))
      ∂K z) ?_
  refine Measurable.lintegral_kernel_prod_right' (κ := K) (f := fun z =>
    f (extend z.1.1.1 ((fun i => (z.1.2 i).1),z.2),fun i => ((z.1.1.2 i).1,(z.1.2 i).2))) ?_
  exact hf.comp ((measurable_extend.comp (measurable_fst.fst.fst.prodMk
    ((measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp
      measurable_fst.snd).fst).prodMk measurable_snd))).prodMk (by fun_prop))

theorem step_integral (x : Data) (s : Stage t) {f : Hist (t+1) × Loc (t+1) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f (assemble x z) ∂P.stepLaw x t s) = P.nextTest f (assemble x s) := by
  have ha : Measurable (assemble (G := G) (H := H) (M := M) (A := A) (t := t+1) x) :=
    (measurable_assemble _).comp measurable_prodMk_left
  rw [stepLaw, Measure.lintegral_bind
    (show AEMeasurable (fun r => (P.response s r).map (finish s r)) _ from
      ((P.finishKernel t).measurable.comp measurable_prodMk_left).aemeasurable)
    (show Measurable (fun z => f (assemble x z)) from hf.comp ha).aemeasurable]
  refine lintegral_congr fun r => ?_
  exact lintegral_map (hf.comp ha) (measurable_finish s r)

variable (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]

/-- Expectation in the generative order, data first. -/
def jointTest (f : Hist t × Loc t → ℝ≥0∞) :=
  ∫⁻ x, ∫⁻ s, f (assemble x s) ∂P.stateLaw x t ∂Measure.pi ν

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem jointTest_succ {f : Hist (t+1) × Loc (t+1) → ℝ≥0∞} (hf : Measurable f) :
    P.jointTest ν f = P.jointTest ν (P.nextTest f) := by
  refine lintegral_congr fun x => ?_
  have ha : Measurable (assemble (G := G) (H := H) (M := M) (A := A) (t := t+1) x) :=
    (measurable_assemble _).comp measurable_prodMk_left
  rw [stateLaw, Measure.lintegral_bind (P.step_measurable x t).aemeasurable
    (show Measurable (fun s => f (assemble x s)) from hf.comp ha).aemeasurable]
  exact lintegral_congr fun s => P.step_integral x s hf

/-- At time zero, condition on the independent public record and pair
each raw input with the corresponding local initial state. -/
theorem jointTest_zero {f : Hist 0 × Loc 0 → ℝ≥0∞} (hf : Measurable f) :
    P.jointTest ν f = ∫⁻ g, (P.initialBeliefs ν).average f (g,fun i => Fin.elim0 i)
      ∂(P.publicLaw : Measure G) := by
  let k := fun (x : Data) (g : G) => ∫⁻ s, f (assemble x s) ∂P.startLaw x g
  let L : Kernel (Data × G) (Stage 0) := ⟨_,P.measurable_startLaw⟩
  letI : IsMarkovKernel L := ⟨fun z => Measure.isProbabilityMeasure_map
    (μ := Measure.pi (fun i => P.initial i (z.2,z.1 i)))
    (measurable_start z.2).aemeasurable⟩
  have hk : Measurable (Function.uncurry k) :=
    Measurable.lintegral_kernel_prod_right' (κ := L) (f := fun z => f (assemble z.1.1 z.2))
      (hf.comp ((measurable_assemble 0).comp (measurable_fst.fst.prodMk measurable_snd)))
  have he : P.jointTest ν f = ∫⁻ x, ∫⁻ g, k x g ∂(P.publicLaw : Measure G) ∂Measure.pi ν := by
    refine lintegral_congr fun x => ?_
    rw [stateLaw]
    exact Measure.lintegral_bind (P.start_measurable x).aemeasurable
      (hf.comp ((measurable_assemble 0).comp measurable_prodMk_left)).aemeasurable
  rw [he,lintegral_lintegral_swap hk.aemeasurable]
  refine lintegral_congr fun g => ?_
  let g₀ : Hist 0 := (g,fun i => Fin.elim0 i)
  have he' : (P.initialBeliefs ν).average f g₀ =
      ∫⁻ x, ∫⁻ y, f (g₀,fun i => (x i,y i)) ∂Measure.pi (fun i => P.initial i (g,x i))
        ∂Measure.pi ν := by
    simp only [Beliefs.average,initialBeliefs_apply]
    exact LocalKernels.lintegral_compProd_pi ν (fun i => (P.initial i).sectR g)
      (fun z => f (g₀,z)) (hf.comp measurable_prodMk_left)
  refine Eq.trans ?_ he'.symm
  refine lintegral_congr fun x => ?_
  exact lintegral_map (hf.comp ((measurable_assemble 0).comp measurable_prodMk_left))
    (measurable_start g)

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- Tests of only the history integrate against the public marginal. -/
theorem jointTest_public {u : Hist t → ℝ≥0∞} (hu : Measurable u) :
    P.jointTest ν (u ∘ Prod.fst) =
      ∫⁻ g, u g ∂(Measure.pi ν).bind (P.publicKernel t) := by
  rw [Measure.lintegral_bind (P.publicKernel t).measurable.aemeasurable hu.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact (lintegral_map hu measurable_fst).symm

variable [∀ i, StandardBorelSpace (D i)] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)]

section Update
variable [∀ i, Nonempty (D i × H (t+1) i)]

theorem average_nextTest (B : Bel t) (g : Hist t)
    {f : Hist (t+1) × Loc (t+1) → ℝ≥0∞} (hf : Measurable f) :
    B.average (P.nextTest f) g =
      ∫⁻ m, ∫⁻ a, (P.nextBeliefs B).average f (extend g (m,a))
        ∂P.server t (g,m) ∂Measure.pi (fun i => (P.jointReply B i).fst g) := by
  let K := (P.server t).sectR g
  let u := fun (e : IndexedBatch M A t) (y : Loc (t+1)) => f (extend g e,y)
  have hu : Measurable (Function.uncurry u) :=
    hf.comp ((measurable_extend.comp
      ((measurable_const (a := g)).prodMk measurable_fst)).prodMk measurable_snd)
  let v (z : ∀ i, M t i × D i × H (t+1) i) :=
    ∫⁻ a, u ((fun i => (z i).1),a) (fun i => (z i).2) ∂K (fun i => (z i).1)
  have hv : Measurable v := by
    let m (z : ∀ i, M t i × D i × H (t+1) i) i := (z i).1
    have hm : Measurable m := by unfold m; fun_prop
    refine Measurable.lintegral_kernel_prod_right' (κ := K.comap m hm)
      (f := fun z => u (m z.1,z.2) (fun i => (z.1 i).2)) ?_
    exact hu.comp (((hm.comp measurable_fst).prodMk measurable_snd).prodMk (by fun_prop))
  refine (LocalKernels.update_integral B.localLaw (P.localStep t) (measurable_retain t) g v hv).trans ?_
  refine (LocalKernels.disintegrate_public (P.jointReply B) g K u hu).trans ?_
  refine lintegral_congr fun m => lintegral_congr fun a => ?_
  simp only [Beliefs.average, nextBeliefs_apply, u]

end Update

/-- Posterior factorization in integral form. No privacy hypothesis is
used. At every deterministic time the full public history screens the
private pairs from one another. -/
theorem jointTest_conditional {f : Hist t × Loc t → ℝ≥0∞} (hf : Measurable f) :
    P.jointTest ν f = P.jointTest ν ((P.beliefs ν t).average f ∘ Prod.fst) := by
  induction t with
  | zero =>
    rw [P.beliefs_zero ν, P.jointTest_zero ν hf,
      P.jointTest_zero ν (((P.initialBeliefs ν).measurable_average hf).comp measurable_fst),
      Beliefs.average_public]
  | succ t ih =>
    letI : ∀ i, Nonempty (D i × H (t+1) i) := P.local_nonempty ν (t+1)
    let B := P.beliefs ν t
    let u := (P.nextBeliefs B).average f
    have hu : Measurable (u ∘ (Prod.fst : Hist (t+1) × Loc (t+1) → _)) :=
      ((P.nextBeliefs B).measurable_average hf).comp measurable_fst
    change P.jointTest ν f = P.jointTest ν (u ∘ Prod.fst)
    rw [P.jointTest_succ ν hf, P.jointTest_succ ν hu, ih (P.measurable_nextTest hf),
      ih (P.measurable_nextTest hu)]
    apply congrArg (fun v => P.jointTest ν (v ∘ Prod.fst))
    funext g
    rw [P.average_nextTest _ g hf, P.average_nextTest _ g hu, Beliefs.average_public]

/-- The order of sampling can be reversed for any nonnegative measurable test. -/
theorem jointTest_disintegrate {f : Hist t × Loc t → ℝ≥0∞} (hf : Measurable f) :
    P.jointTest ν f =
      ∫⁻ g, (P.beliefs ν t).average f g ∂(Measure.pi ν).bind (P.publicKernel t) :=
  (P.jointTest_conditional ν hf).trans
    (P.jointTest_public ν ((P.beliefs ν t).measurable_average hf))

/-- The joint law of the history and the private pairs disintegrates
into the actual public marginal and a product of local conditional laws.
This is the induction invariant in the proof of A.3. -/
theorem state_disintegration (t : ℕ) :
    (Measure.pi ν ⊗ₘ P.stateKernel t).map (Function.uncurry (assemble (D := D)
      (G := G) (H := H) (M := M) (A := A) (t := t))) =
      (Measure.pi ν).bind (P.publicKernel t) ⊗ₘ independentKernel (P.beliefs ν t).localLaw := by
  ext s hs
  have hf : Measurable (s.indicator (1 : Hist t × Loc t → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map hf (measurable_assemble t), Measure.lintegral_compProd hf]
  have hh := Measure.lintegral_compProd (μ := Measure.pi ν) (κ := P.stateKernel t)
    (hf.comp (measurable_assemble t))
  exact hh.trans (P.jointTest_disintegrate ν hf)

end IndexedProtocol
end FormalDP
end
