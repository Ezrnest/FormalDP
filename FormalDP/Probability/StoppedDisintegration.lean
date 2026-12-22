import FormalDP.Probability.CountableBorelSum
import FormalDP.Probability.IndexedPrefixes
import FormalDP.Probability.IndexedStopping

/-!
# Disintegration at an almost surely finite public stopping time

Given conditional kernels indexed by finite histories, the conditional
kernel at a public stop simply uses the kernel for the observed length.
The latent variable can itself depend on the selected time. Termination
is needed only under the distribution being disintegrated.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
namespace IndexedStopping
open IndexedHistory
variable {G : Type*} {Y : ℕ → Type*} [MeasurableSpace G] [∀ t, MeasurableSpace (Y t)]
    (S : IndexedStopping G Y)
local notation "Path" => IndexedPath G Y
local notation "Hist" => IndexedHistory G Y

/-- The event of first stopping precisely now is decided by this prefix. -/
def stopAt (t : ℕ) : Set (Hist t) :=
  S.signal t ∩ ⋂ s : Fin t, (cut s.isLt.le ⁻¹' S.signal s.val)ᶜ

theorem measurableSet_stopAt (t : ℕ) : MeasurableSet (S.stopAt t) :=
  (S.measurable t).inter (MeasurableSet.iInter fun s =>
    ((measurable_cut s.isLt.le) (S.measurable s.val)).compl)

theorem mem_stopAt (g : Path) (t : ℕ) :
    take t g ∈ S.stopAt t ↔ S.terminates g ∧ S.time g = t := by
  simp only [stopAt, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
    Set.mem_preimage, cut_take]
  constructor
  · rintro ⟨h,hh⟩
    have hu : S.terminates g := ⟨t,h⟩
    refine ⟨hu, le_antisymm ((S.time_le hu t).mpr ⟨t,le_rfl,h⟩) ?_⟩
    exact le_of_not_gt fun hlt => hh ⟨_,hlt⟩ (S.first_signal hu).1
  · rintro ⟨hu,rfl⟩
    exact ⟨(S.first_signal hu).1,fun i => (S.first_signal hu).2 i.val i.isLt⟩

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
    {g : Ω → IndexedPath G Y} (hg : Measurable g) (ht : ∀ᵐ z ∂μ, S.terminates (g z))

include hg ht in
theorem lintegral_record (f : Ω → Record G Y → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    (∫⁻ z, f z (S.record (g z)) ∂μ) =
      ∑' t, ∫⁻ z, ((take t ∘ g) ⁻¹' S.stopAt t).indicator
        (fun z => f z ⟨t,take t (g z)⟩) z ∂μ := by
  let u (t : ℕ) := ((take t ∘ g) ⁻¹' S.stopAt t).indicator (fun z => f z ⟨t,take t (g z)⟩)
  have hu (t : ℕ) : Measurable (u t) :=
    (hf.comp (measurable_id.prodMk ((measurable_mk t).comp
      ((measurable_take t).comp hg)))).indicator (((measurable_take t).comp hg) (S.measurableSet_stopAt t))
  rw [← lintegral_tsum (f := u) (fun t => (hu t).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ht] with z hz
  have he (t : ℕ) : z ∈ (take t ∘ g) ⁻¹' S.stopAt t ↔ S.time (g z) = t :=
    (S.mem_stopAt (g z) t).trans (and_iff_right hz)
  rw [tsum_eq_single (f := fun t => u t z) (S.time (g z))]
  · rw [show u _ z = _ from Set.indicator_of_mem ((he _).mpr rfl)
      (fun z' => f z' ⟨S.time (g z), take _ (g z')⟩)]
    rfl
  · intro t h
    exact Set.indicator_of_notMem (mt (he t).mp (Ne.symm h)) _

/-- Paste a family of kernels on the disjoint union of finite records. -/
def atRecord (Q : (t : ℕ) → Kernel (Hist t) X) : Kernel (Record G Y) X where
  toFun r := Q r.1 r.2
  measurable' := by
    refine Measurable.of_comap_le (le_iInf fun t => ?_)
    rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
    exact (Q t).measurable.comap_le

instance (Q : (t : ℕ) → Kernel (Hist t) X) [∀ t, IsMarkovKernel (Q t)] :
    IsMarkovKernel (atRecord Q) :=
  ⟨fun r => inferInstanceAs (IsProbabilityMeasure (Q r.1 r.2))⟩

theorem atRecord_apply (Q : (t : ℕ) → Kernel (Hist t) X) (r : Record G Y) :
    atRecord Q r = Q r.1 r.2 := rfl

variable [SFinite μ] {x : Ω → X} (hx : Measurable x)
    (Q : (t : ℕ) → Kernel (IndexedHistory G Y t) X) [∀ t, IsMarkovKernel (Q t)]

include hg hx in
private theorem integrate_at_length (f : Record G Y × X → ℝ≥0∞) (hf : Measurable f) (t : ℕ)
    (hd : μ.map (fun z => (take t (g z), x z)) = μ.map (take t ∘ g) ⊗ₘ Q t) :
    (∫⁻ z, ((take t ∘ g) ⁻¹' S.stopAt t).indicator
        (fun z => f (⟨t,take t (g z)⟩,x z)) z ∂μ) =
      ∫⁻ z, ((take t ∘ g) ⁻¹' S.stopAt t).indicator
        (fun z => ∫⁻ y, f (⟨t,take t (g z)⟩,y) ∂Q t (take t (g z))) z ∂μ := by
  let T := take t ∘ g
  let u := (Prod.fst ⁻¹' S.stopAt t).indicator
    (fun z : Hist t × X => f (⟨t,z.1⟩,z.2))
  have hu : Measurable u :=
    (hf.comp ((measurable_mk t).prodMap measurable_id)).indicator
      (measurable_fst (S.measurableSet_stopAt t))
  have hm := (measurable_take t).comp hg
  calc
    _ = ∫⁻ z, u (T z,x z) ∂μ := by
      exact lintegral_congr fun z =>
        Set.indicator_comp_right (s := Prod.fst ⁻¹' S.stopAt t) (fun z => (T z,x z))
          (g := fun w : Hist t × X => f (⟨t,w.1⟩,w.2)) (x := z)
    _ = ∫⁻ z, u z ∂μ.map (fun z => (take t (g z),x z)) :=
      (lintegral_map hu (hm.prodMk hx)).symm
    _ = ∫⁻ z, ∫⁻ y, u (T z,y) ∂Q t (T z) ∂μ := by
      rw [hd,Measure.lintegral_compProd hu,lintegral_map
        (Measurable.lintegral_kernel_prod_right' (κ := Q t) hu) hm]
    _ = _ := by
      apply lintegral_congr
      intro z
      by_cases hz : T z ∈ S.stopAt t
      · rw [Set.indicator_of_mem (show z ∈ T ⁻¹' S.stopAt t from hz)]
        refine lintegral_congr fun y => Set.indicator_of_mem
          (show (T z,y) ∈ Prod.fst ⁻¹' S.stopAt t from hz) _
      · rw [Set.indicator_of_notMem (show z ∉ T ⁻¹' S.stopAt t from hz)]
        simp [u,hz]

include hg ht in
/-- Each prefix can disintegrate a different latent variable on the
same trajectory, such as the private state at that particular time. -/
theorem disintegrate_selected {u : ℕ → Ω → X} (hu : ∀ t, Measurable (u t))
    (hd : ∀ t, μ.map (fun z => (take t (g z),u t z)) = μ.map (take t ∘ g) ⊗ₘ Q t) :
    μ.map (fun z => (S.record (g z),u (S.time (g z)) z)) =
      μ.map (S.record ∘ g) ⊗ₘ atRecord Q := by
  ext s hs
  let f := s.indicator (1 : Record G Y × X → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hs
  have hm := S.measurable_record.comp hg
  have ha : Measurable (fun z : Ω × ℕ => u z.2 z.1) :=
    measurable_from_prod_countable_left hu
  have hmx : Measurable (fun z => (S.record (g z),u (S.time (g z)) z)) :=
    hm.prodMk (ha.comp (measurable_id.prodMk (S.measurable_time.comp hg)))
  have hb : Measurable (fun z : Ω × Record G Y => u z.2.1 z.1) :=
    ha.comp (measurable_fst.prodMk (measurable_sigma_fst.comp measurable_snd))
  have hi := Measurable.lintegral_kernel_prod_right' (κ := atRecord Q) hf
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    lintegral_map hf hmx,Measure.lintegral_compProd hf,lintegral_map hi hm]
  refine Eq.trans (S.lintegral_record hg ht (fun z r => f (r,u r.1 z))
    (hf.comp (measurable_snd.prodMk hb))) ?_
  refine Eq.trans ?_ (S.lintegral_record hg ht
    (fun _ r => ∫⁻ y, f (r,y) ∂atRecord Q r) (hi.comp measurable_snd)).symm
  exact tsum_congr fun t => S.integrate_at_length hg (hu t) Q f hf t (hd t)

variable
    (hd : ∀ t, μ.map (fun z => (take t (g z), x z)) = μ.map (take t ∘ g) ⊗ₘ Q t)

include hg hx ht hd in
/-- The selected finite-time conditional kernel disintegrates the
joint law of the stopped record and the latent variable. -/
theorem disintegrate_record :
    μ.map (fun z => (S.record (g z),x z)) = μ.map (S.record ∘ g) ⊗ₘ atRecord Q :=
  S.disintegrate_selected hg ht Q (u := fun _ => x) (fun _ => hx) hd

end IndexedStopping
end FormalDP
end
