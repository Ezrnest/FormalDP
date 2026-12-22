import FormalDP.Papers.FederatedVanTrees.Likelihood.ApplicationRegularity
import FormalDP.Statistics.DensityModels.JointLikelihoodScore

/-!
# Measurable reconstruction at every parameter of an application

The allocation for the integrated inequality may be set to zero on the
boundary. With joint site scores we can instead use the actual projected
second moments on the entire domain, even where the rank changes. The
result depends only on the experiment and the observation kernel.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData Classical
namespace RecordSample

variable {p : ℕ} {ι : Type*} {n : ι → ℕ} {D : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] {U : Set (E p)} {ρ : ι → ℝ}
    (F : RecordSample U D)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ

variable (h : F.HasFiniteInformation) (hr : ∀ θ ∈ U, F.RegularAt θ)
    (hj : F.JointScores)

include hr in
/-- Derivatives on the domain are unique. Extra differentiability
conditions need only be checked on the boundary and under the sampling
law at the parameter under consideration. -/
theorem jointScores_of_uniqueDiffOn (hne : U.Nonempty) (hu : UniqueDiffOn ℝ U)
    (hd : ∀ i j θ, θ ∈ U → θ ∈ frontier U → ∀ᵐ x ∂(F i).recordLaw θ j,
      DifferentiableAt ℝ (fun t => ((F i).density j t x : ℝ)) θ) : F.JointScores := by
  intro i
  apply (F i).joint_gradientSum
  intro j
  refine (F i).joint_score_of_uniqueDiffOn hne j
    (fun θ hθ => ((hr θ hθ).integrable i j).aemeasurable) hu ?_
  intro θ hθ
  by_cases ht : θ ∈ interior U
  · apply (ae_withDensity_iff ((F i).measurable j θ hθ).coe_nnreal_ennreal).mpr
    filter_upwards [(F i).smooth j] with x hx _
    exact hx.differentiableOn_one.differentiableAt (mem_interior_iff_mem_nhds.mp ht)
  · exact hd i j θ hθ ⟨subset_closure hθ,ht⟩

include hr in
theorem jointScores_of_smooth (hne : U.Nonempty)
    (hd : ∀ i j, ∀ᵐ x ∂(F i).ref j, ∀ θ ∈ U,
      ContDiffAt ℝ 1 (fun t => ((F i).density j t x : ℝ)) θ) : F.JointScores :=
  fun i => (F i).joint_gradientSum fun j => (F i).joint_score_of_smooth hne j
    (fun θ hθ => ((hr θ hθ).integrable i j).aemeasurable) (hd i j)

include h hr hj in
theorem joint_site_score (i : ι) :
    ∃ s : ∀ θ : U, Score (F.law θ i) p,
      Measurable (fun z : U × (∀ j, D i j) => (s z.1).toFun z.2) ∧
        ∀ θ : U, (s θ).toFun =ᵐ[F.law θ i] (F i).gradientSum θ := by
  obtain ⟨g,hm,he⟩ := hj i
  have ha (θ : U) : ∃ s : Score (F.law θ i) p, s.toFun = g θ := by
    letI : ∀ j, IsProbabilityMeasure ((F i).recordLaw θ j) :=
      fun j => (F i).probability j θ θ.property
    have r := hr θ θ.property
    let t := independentScore ((F i).recordLaw θ)
      (fun j => ((F i).record (h i) j).pointScore
        ((F i).regularAt_of_site (h i) θ.property (r.integrable i)
          (r.centered i) (r.finite i) j))
    exact ⟨⟨g θ, t.memLp.ae_eq (he θ).symm, (integral_congr_ae (he θ)).trans t.centered⟩, rfl⟩
  choose s hs using ha
  exact ⟨s,by simp_rw [hs]; exact hm,fun θ => by rw [hs]; exact he θ⟩

variable (hU : MeasurableSet U) (hne : U.Nonempty)

include h hr hj hU hne in
theorem info_measurable_on (i : ι) : StronglyMeasurable (fun θ : U => F.info θ i) := by
  let L : Kernel U (∀ j, D i j) :=
    ⟨fun θ => F.law θ i, ((F i).samplingDensity hU hne).measurable_law⟩
  letI : IsMarkovKernel L := ⟨fun θ => F.probability θ.property i⟩
  obtain ⟨s,hm,he⟩ := F.joint_site_score h hr hj i
  convert! (operatorMatrix p).continuous.comp_stronglyMeasurable
    (fisherInformation_stronglyMeasurable L s hm) using 1
  funext θ
  exact congrArg (operatorMatrix p) (fisher_eq_scoreInformation (s θ) (he θ)).symm

variable [Fintype ι] {V : Type*} [MeasurableSpace V]
    (K : Kernel (RecordData D) V) [IsMarkovKernel K]

/-- The contribution before taking second moments, expressed on the
given observation space. -/
def HasSiteProjection (θ : E p) (i : ι) (g : V → E p) : Prop :=
  let R := Measure.pi (F.law θ) ⊗ₘ K
  g ∘ Prod.snd =ᵐ[R] R[(fun z => (F i).gradientSum θ (z.1 i)) |
    MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›]

include h hr hj hU hne in
/-- Simultaneous projections, with every exceptional set taken in
the sampling law at the parameter concerned. -/
theorem joint_site_projection [MeasurableSpace.CountablyGenerated V] (i : ι) :
    ∃ t : ∀ θ : U, Score ((Measure.pi (F.law θ)).bind K) p,
      Measurable (fun z : U × V => (t z.1).toFun z.2) ∧
        ∀ θ : U, F.HasSiteProjection K θ i (t θ).toFun ∧
          F.contribution K θ i = operatorMatrix p (fisherInformation (t θ)) := by
  letI : ∀ (θ : U) (i : ι), IsProbabilityMeasure (F.law θ i) := fun θ => F.probability θ.property
  let L := F.dataKernel hU hne
  let R := fun θ : U => Measure.pi (F.law θ) ⊗ₘ K
  have hR : Measurable R := by
    have he : R = ⇑((Kernel.id ×ₖ K) ∘ₖ L) := by
      funext θ
      rw [Kernel.comp_apply]
      exact Measure.compProd_eq_comp_prod _ _
    rw [he]
    exact Kernel.measurable _
  obtain ⟨s,hm,he⟩ := F.joint_site_score h hr hj i
  let g (θ : U) (z : RecordData D × V) := (s θ).toFun (z.1 i)
  have hg : Measurable (Function.uncurry g) :=
    hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd)))
  have hp (θ : U) : MeasurePreserving (fun z : RecordData D × V => z.1 i) (R θ) (F.law θ i) :=
    (measurePreserving_eval (F.law θ) i).comp
      (show MeasurePreserving Prod.fst (R θ) (Measure.pi (F.law θ)) from
        ⟨measurable_fst, Measure.fst_compProd _ _⟩)
  let P : Kernel U (RecordData D × V) := ⟨R,hR⟩
  letI : IsMarkovKernel P := ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (R θ))⟩
  let r (θ : U) : Score (P θ) p :=
    ⟨g θ,(s θ).memLp.comp_measurePreserving (hp θ),by
      have ha := hp θ
      have eq := integral_map ha.measurable.aemeasurable
        (show AEStronglyMeasurable (s θ).toFun _ by
          rw [ha.map_eq]; exact (s θ).memLp.aestronglyMeasurable)
      rw [ha.map_eq] at eq
      exact eq.symm.trans (s θ).centered⟩
  let Q := K ∘ₖ L
  have hQ (θ : U) : (P θ).map Prod.snd = Q θ := Measure.snd_compProd _ _
  obtain ⟨u,ht,ht'⟩ := exists_measurable_observedScore P r hg measurable_snd Q hQ
  refine ⟨u,ht,fun θ => ?_⟩
  have hc := condExp_congr_ae (m := MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›)
    ((hp θ).quasiMeasurePreserving.ae_eq (he θ))
  have hu : F.HasSiteProjection K θ i (u θ).toFun := (ht' θ).trans hc
  have hν : MeasurePreserving Prod.snd (R θ) ((Measure.pi (F.law θ)).bind K) :=
    ⟨measurable_snd, Measure.snd_compProd _ _⟩
  exact ⟨hu,congrArg (operatorMatrix p)
    (fisher_eq_scoreInformation_of_measurePreserving (u θ) hν hu).symm⟩

include h hr hj hU hne in
theorem contribution_measurable_on [MeasurableSpace.CountablyGenerated V] (i : ι) :
    StronglyMeasurable (fun θ : U => F.contribution K θ i) := by
  obtain ⟨s,hm,he⟩ := F.joint_site_projection h hr hj hU hne K i
  let L := K ∘ₖ F.dataKernel hU hne
  convert! (operatorMatrix p).continuous.comp_stronglyMeasurable
    (fisherInformation_stronglyMeasurable L s hm) using 1
  funext θ
  exact (he θ).2

/-- The projections add on the common public observation. This
identity needs neither privacy nor independence given the output. -/
theorem site_projection_sum {θ : E p} (r : F.RegularAt θ)
    (t : ι → V → E p) (hm : ∀ i, Measurable (t i))
    (ht : ∀ i, F.HasSiteProjection K θ i (t i)) :
    F.HasProjection K θ (fun y => ∑ i, t i y) := by
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability r.mem
  let R := Measure.pi (F.law θ) ⊗ₘ K
  let f (i : ι) (z : RecordData D × V) := (F i).gradientSum θ (z.1 i)
  have hfst : MeasurePreserving Prod.fst R (Measure.pi (F.law θ)) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hi (i) : Integrable (f i) R := by
    suffices g : Integrable ((F i).gradientSum θ) (F.law θ i) from
      ((measurePreserving_eval (F.law θ) i).comp hfst).integrable_comp_of_integrable g
    letI : ∀ j, IsProbabilityMeasure ((F i).recordLaw θ j) :=
      fun j => (F i).probability j θ r.mem
    unfold DominatedSite.gradientSum
    apply integrable_finsetSum
    intro j _
    exact (measurePreserving_eval ((F i).recordLaw θ) j).integrable_comp_of_integrable
      (r.integrable i j)
  refine ⟨(Finset.measurable_fun_sum _ fun i _ => hm i).aemeasurable, ?_⟩
  have hs : F.fullGradient θ ∘ Prod.fst = ∑ i, f i := by
    funext z
    simp only [f,fullGradient,Function.comp_apply,Finset.sum_apply]
  rw [hs]
  refine Filter.EventuallyEq.trans ?_ (condExp_finsetSum (fun i _ => hi i) _).symm
  filter_upwards [ae_all_iff.mpr ht] with z hz
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hz i

include h hr hj hU hne in
/-- Each contribution is the Fisher matrix of an actual centered
square-integrable score. The sum of the same representatives is the
transcript score, parameter by parameter. -/
theorem joint_projections [MeasurableSpace.CountablyGenerated V] :
    ∃ t : ι → ∀ θ : U, Score ((Measure.pi (F.law θ)).bind K) p,
      (∀ i, Measurable (fun z : U × V => (t i z.1).toFun z.2)) ∧
      ∀ θ : U, F.HasProjection K θ (fun y => ∑ i, (t i θ).toFun y) ∧
        ∀ i, F.HasSiteProjection K θ i (t i θ).toFun ∧
          F.contribution K θ i = operatorMatrix p (fisherInformation (t i θ)) := by
  choose t hm he using F.joint_site_projection h hr hj hU hne K
  refine ⟨t,hm,fun θ => ⟨?_,fun i => he i θ⟩⟩
  exact F.site_projection_sum K (hr θ θ.property) (fun i => (t i θ).toFun)
    (fun i => (hm i).comp measurable_prodMk_left) (fun i => (he i θ).1)

variable [∀ i j, StandardBorelSpace (D i j)] (π : CompactPrior U)

/-- Use every parameter in the domain. The prior, privacy budgets and
choice of jointly measurable representatives are absent from this formula. -/
def closedAllocation (θ : E p) (i : ι) :=
  if hθ : θ ∈ U then
    informationAllocation (F.info_posSemidef h (hr θ hθ) i) (F.contribution K θ i)
  else 0

omit [IsMarkovKernel K] in
theorem closedAllocation_eq {θ : E p} (hθ : θ ∈ interior U) :
    F.closedAllocation h hr K θ = F.allocation K h π θ := by
  funext i
  rw [closedAllocation, allocation, dif_pos hθ, dif_pos (interior_subset hθ)]

omit [IsMarkovKernel K] in
theorem closedAllocation_total :
    F.total π (F.closedAllocation h hr K) = F.total π (F.allocation K h π) := by
  unfold total allocationInformation
  congr 1
  ext i j
  apply integral_congr_ae
  filter_upwards [π.ae_interior] with θ hθ
  simp only [allocatedFisher, F.closedAllocation_eq h hr K π hθ]

omit [IsMarkovKernel K] in
theorem closedAllocation_unique (B : Alloc) (hb : IsAllocationOn U F.info n ρ B)
    (hz : ∀ θ ∉ U, ∀ i, B θ i = 0)
    (he : ∀ θ ∈ U, ∀ i,
      F.contribution K θ i = CFC.sqrt (F.info θ i) * B θ i * CFC.sqrt (F.info θ i)) :
    F.closedAllocation h hr K = B := by
  funext θ i
  by_cases hθ : θ ∈ U
  · have hJ := F.info_posSemidef h (hr θ hθ) i
    obtain ⟨hp,hu,hr',_⟩ := (hb i).2 θ hθ
    rw [closedAllocation, dif_pos hθ]
    exact informationAllocation_unique hJ hp ((allocation_range_iff hJ hp).mpr ⟨hu,hr'⟩)
      (he θ hθ i).symm
  · rw [closedAllocation, dif_neg hθ, hz θ hθ i]

variable (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ)

include hρ hK

/-- The weighted trace and each individual contribution agree pointwise.
Neither regularity of the transcript likelihood nor a prior is used. -/
theorem closedAllocation_site {θ : E p} (hθ : θ ∈ U) (i : ι) :
    let hj := F.info_posSemidef h (hr θ hθ) i
    let B := F.closedAllocation h hr K θ i
    let A := F.contribution K θ i
    B.PosSemidef ∧ (informationProjection hj - B).PosSemidef ∧
      CFC.sqrt (F.info θ i) * B * CFC.sqrt (F.info θ i) = A ∧
      B.trace = Matrix.trace (rangeInverse hj.isHermitian * A) ∧
      B.trace ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  classical
  obtain ⟨_,_,ht⟩ := F.exists_projection K θ
  have ha := (F.matrix_contraction K h (hr θ hθ) ht hρ hK).2 i
  have hb := informationAllocation_spec (F.info_posSemidef h (hr θ hθ) i) ha.1 ha.2.1
  rw [closedAllocation, dif_pos hθ]
  exact ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,hb.2.2.2.trans_le ha.2.2⟩

include hj hU hne in
theorem closedAllocation_feasible [MeasurableSpace.CountablyGenerated V] :
    IsAllocationOn U F.info n ρ (F.closedAllocation h hr K) := by
  intro i
  constructor
  · have hm := informationAllocation_stronglyMeasurable
      (fun θ : U => F.info_posSemidef h (hr θ θ.property) i)
      (F.info_measurable_on h hr hj hU hne i) (F.contribution_measurable_on h hr hj hU hne K i)
    convert! hm using 1
    funext θ
    exact dif_pos θ.property
  · intro θ hθ
    obtain ⟨hp,hu,_,_,ht⟩ := F.closedAllocation_site h hr K hρ hK hθ i
    exact ⟨hp, ((allocation_range_iff _ hp).mp hu).1, ((allocation_range_iff _ hp).mp hu).2, ht⟩

variable {F π K}

/-- A single feasible allocation realizes the Fisher matrix of an actual
transcript likelihood simultaneously at every parameter. -/
theorem Regularity.closed (r : F.Regularity π K) [MeasurableSpace.CountablyGenerated V] :
    let B := F.closedAllocation r.finite r.regular K
    IsAllocationOn U F.info n ρ B ∧
    ∃ L : F.Likelihood K, (∀ θ ∈ U, L.Differentiable θ ∧ L.Projects θ ∧
      L.information θ = allocatedFisher F.info B θ ∧
      ∀ i, F.contribution K θ i =
        CFC.sqrt (F.info θ i) * B θ i * CFC.sqrt (F.info θ i)) ∧
      Integrable L.information π.law ∧
      F.total π B = π.information + ∫ θ, L.information θ ∂π.law := by
  classical
  intro B
  obtain ⟨_,L,hl,hi,he,_⟩ := r.contraction hρ hK
  refine ⟨F.closedAllocation_feasible r.finite r.regular r.joint π.compact.measurableSet
    (π.nonempty.mono interior_subset) K hρ hK,
    L,fun θ hθ => ?_,hi,(F.closedAllocation_total r.finite r.regular K π).trans he⟩
  have hs (i : ι) := (F.closedAllocation_site r.finite r.regular K hρ hK hθ i).2.2.1.symm
  exact ⟨(hl θ hθ).1,(hl θ hθ).2.1,
    (hl θ hθ).2.2.1.trans (Finset.sum_congr rfl fun i _ => hs i),hs⟩

end RecordSample
end FormalDP
end
