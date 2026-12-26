import FormalDP.Statistics.DensityModels.SamplingDensity

/-!
# Joint versions of log scores on a closed domain

With a common reference measure, it suffices to know the score is
measurable almost everywhere separately at each parameter. We make a
single modification of the density and its weighted derivative on the
reference space, using continuity and a countable dense set. The raw
density may vanish on parameter-dependent sets.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Almost everywhere continuous parameter sections and individually
almost everywhere measurable observation sections admit a common
measurable version. No sigma-finiteness assumption is required. -/
theorem exists_measurable_continuous_version
    {T B : Type*} [TopologicalSpace T] [TopologicalSpace.MetrizableSpace T]
    [MeasurableSpace T] [SecondCountableTopology T] [OpensMeasurableSpace T] [Nonempty T]
    [Zero B] [MeasurableSpace B] [TopologicalSpace B] [TopologicalSpace.PseudoMetrizableSpace B]
    [BorelSpace B] (f : T → X → B)
    (hc : ∀ᵐ x ∂μ, Continuous (fun t => f t x)) (hm : ∀ t, AEMeasurable (f t) μ) :
    ∃ g : T → X → B, Measurable (Function.uncurry g) ∧
      (∀ x, Continuous (fun t => g t x)) ∧ ∀ᵐ x ∂μ, ∀ t, g t x = f t x := by
  let a := TopologicalSpace.denseSeq T
  have he := ae_all_iff.mpr (fun k : ℕ => (hm (a k)).ae_eq_mk)
  obtain ⟨S,hS,hs,hh⟩ := (hc.and he).exists_measurable_mem
  let g (t : T) := S.indicator (f t)
  have hg (x) : Continuous (fun t => g t x) := by
    by_cases hx : x ∈ S
    · simp only [g, Set.indicator_of_mem hx]
      exact (hh x hx).1
    · simp only [g, Set.indicator_of_notMem hx]
      exact continuous_const
  have ha (k : ℕ) : Measurable (g (a k)) := by
    convert! (hm (a k)).measurable_mk.indicator hs using 1
    funext x
    by_cases hx : x ∈ S
    · simpa only [g, Set.indicator_of_mem hx] using (hh x hx).2 k
    · simp only [g, Set.indicator_of_notMem hx]
  refine ⟨g,measurable_uncurry_of_continuous_of_measurable hg (fun t => ?_),hg,
    (show ∀ᵐ x ∂μ, x ∈ S from hS).mono (fun x hx t => Set.indicator_of_mem hx _)⟩
  obtain ⟨b,hb,ht⟩ := mem_closure_iff_seq_limit.mp (TopologicalSpace.denseRange_denseSeq T t)
  refine measurable_of_tendsto_metrizable (f := fun k => g (b k)) (fun k => ?_)
    (tendsto_pi_nhds.mpr fun x => ((hg x).tendsto t).comp ht)
  obtain ⟨j,hj⟩ := hb k
  rw [← hj]
  exact ha j

namespace DominatedSite
variable {p : ℕ} {U : Set (E p)} {ι : Type*} {D : ι → Type*}
    [∀ i, MeasurableSpace (D i)] (M : DominatedSite U D) (hne : U.Nonempty) (i : ι)

def HasJointScore : Prop :=
  ∃ g : U → D i → E p, Measurable (Function.uncurry g) ∧
    ∀ θ : U, g θ =ᵐ[M.recordLaw θ i] M.recordGradient θ i

variable (hm : ∀ θ ∈ U, AEMeasurable (M.recordGradient θ i) (M.recordLaw θ i))
include hne hm

/-- A continuous density derivative version need only agree with the
score times the density almost surely under each sampling law. -/
theorem joint_score_of_continuous (v : E p → D i → E p)
    (hc : ∀ᵐ x ∂M.ref i, ContinuousOn (fun θ => v θ x) U)
    (he : ∀ θ ∈ U, ∀ᵐ x ∂M.recordLaw θ i,
      v θ x = (M.density i θ x : ℝ) • M.recordGradient θ i x) : M.HasJointScore i := by
  haveI := hne.to_subtype
  let q (θ : U) (x : D i) := (M.density i θ x : ℝ)
  let f (θ : U) (x : D i) := (q θ x, q θ x • v θ x)
  have hfc : ∀ᵐ x ∂M.ref i, Continuous (fun t => f t x) := by
    filter_upwards [M.smooth i,hc] with x hx hv
    have hq : Continuous (fun θ : U => q θ x) := hx.continuousOn.restrict
    exact hq.prodMk (hq.smul hv.restrict)
  have hfm (θ : U) : AEMeasurable (f θ) (M.ref i) := by
    have hq : Measurable (q θ) := (M.measurable i θ θ.property).coe_nnreal_real
    have hs := hm θ θ.property
    have hg := (ae_withDensity_iff (M.measurable i θ θ.property).coe_nnreal_ennreal).mp
      ((he θ θ.property).and hs.ae_eq_mk)
    apply (hq.prodMk (hq.fun_smul (hq.fun_smul hs.measurable_mk))).aemeasurable.congr
    filter_upwards [hg] with x hx
    by_cases hz : (M.density i θ x : ℝ≥0∞) = 0
    · have hq0 : q θ x = 0 := by unfold q; exact_mod_cast hz
      simp only [f,hq0,zero_smul]
    · simp only [f,(hx hz).1,(hx hz).2,q]
  obtain ⟨g,hg,_,hgf⟩ := exists_measurable_continuous_version f hfc hfm
  refine ⟨fun θ x => (g θ x).1⁻¹ • (g θ x).1⁻¹ • (g θ x).2,
    hg.fst.inv.smul (hg.fst.inv.smul hg.snd),fun θ => ?_⟩
  apply (ae_withDensity_iff (M.measurable i θ θ.property).coe_nnreal_ennreal).mpr
  filter_upwards [hgf, (ae_withDensity_iff (M.measurable i θ θ.property).coe_nnreal_ennreal).mp
    (he θ θ.property)] with x hx he' hz
  have hq : (M.density i θ x : ℝ) ≠ 0 := by exact_mod_cast hz
  simp only [hx,f,q,he' hz,inv_smul_smul₀ hq]

/-- If derivatives are unique on the parameter domain, ambient
differentiability is needed only almost surely under each sampling law.
The differentiability exceptional sets may vary with the parameter. -/
theorem joint_score_of_uniqueDiffOn (hu : UniqueDiffOn ℝ U)
    (hd : ∀ θ ∈ U, ∀ᵐ x ∂M.recordLaw θ i,
      DifferentiableAt ℝ (fun t => (M.density i t x : ℝ)) θ) : M.HasJointScore i := by
  refine M.joint_score_of_continuous hne i hm
    (fun θ x => gradientWithin (fun t => (M.density i t x : ℝ)) U θ) ?_ ?_
  · filter_upwards [M.smooth i] with x hx
    exact (InnerProductSpace.toDual ℝ (E p)).symm.continuous.comp_continuousOn
      (hx.continuousOn_fderivWithin hu le_rfl)
  · intro θ hθ
    filter_upwards [hd θ hθ] with x hx
    rw [gradientWithin,fderivWithin_eq_fderiv (hu θ hθ) hx]
    exact (SamplingDensity.gradient_log_mul (fun t => M.density i t x) hx).gradient

/-- A common smooth extension works on arbitrary domains. Only
measurability of slices on the given domain is required. -/
theorem joint_score_of_smooth
    (hd : ∀ᵐ x ∂M.ref i, ∀ θ ∈ U,
      ContDiffAt ℝ 1 (fun t => (M.density i t x : ℝ)) θ) : M.HasJointScore i := by
  refine M.joint_score_of_continuous hne i hm
    (fun θ x => gradient (fun t => (M.density i t x : ℝ)) θ) ?_ ?_
  · filter_upwards [hd] with x hx
    exact (InnerProductSpace.toDual ℝ (E p)).symm.continuous.comp_continuousOn
      (fun θ hθ => ((hx θ hθ).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  · intro θ hθ
    apply (ae_withDensity_iff (M.measurable i θ hθ).coe_nnreal_ennreal).mpr
    filter_upwards [hd] with x hx _
    exact (SamplingDensity.gradient_log_mul (fun t => M.density i t x)
      ((hx θ hθ).differentiableAt one_ne_zero)).gradient

omit hne hm in
/-- Site scores can be chosen jointly without a common observation
space or any positivity condition on the densities. -/
theorem joint_gradientSum [Fintype ι] (hg : ∀ j, M.HasJointScore j) :
    ∃ g : U → (∀ j, D j) → E p, Measurable (Function.uncurry g) ∧
      ∀ θ : U, g θ =ᵐ[M.law θ] M.gradientSum θ := by
  unfold HasJointScore at hg
  choose s hs he using hg
  refine ⟨fun θ x => ∑ j, s j θ (x j),?_,fun θ => ?_⟩
  · exact Finset.measurable_fun_sum
      (f := fun j (z : U × (∀ j, D j)) => s j z.1 (z.2 j)) Finset.univ fun j _ =>
      (hs j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  · letI : ∀ j, IsProbabilityMeasure (M.recordLaw θ j) := fun j => M.probability j θ θ.property
    have ha (j) := (measurePreserving_eval (M.recordLaw θ) j).quasiMeasurePreserving.ae_eq
      (he j θ)
    filter_upwards [Filter.eventually_all.mpr ha] with x hx
    exact Finset.sum_congr rfl fun j _ => hx j

end DominatedSite
end FormalDP
end
