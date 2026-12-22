import FormalDP.Papers.FederatedVanTrees.Sites.SiteInformation

/-!
# Jointly measurable transcript score projections

A conditional score always has a version on the observed transcript.
For the integrated bound we choose a single measurable version jointly
in the parameter and transcript. For any supplied log likelihood score
satisfying Assumption 1(vii), this version agrees almost surely at each
interior parameter. This construction needs no common density on the
output space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
variable {p : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {Θ : Set (E p)}
variable [Fintype ι] {V : Type*} [MeasurableSpace V]
    (K : Kernel (∀ i, Dataset (X i) (n i)) V) [IsMarkovKernel K]
namespace DominatedSample
variable (F : DominatedSample Θ X n) {θ : E p} {t u : V → E p}

/-- Uniqueness permits representatives that are measurable only under
the completion of the output law. -/
theorem projection_unique (hr : F.RegularAt θ)
    (ht : F.HasProjection K θ t) (hu : F.HasProjection K θ u) :
    t =ᵐ[(Measure.pi (F.law θ)).bind K] u :=
  (F.projection_eq hr K ht).trans (F.projection_eq hr K hu).symm

theorem projection_regular (hr : F.RegularAt θ) (ht : F.HasProjection K θ t) :
    MemLp t 2 ((Measure.pi (F.law θ)).bind K) ∧
      ∫ y, t y ∂(Measure.pi (F.law θ)).bind K = 0 := by
  let μ := fun i j => (F i j).law θ
  letI (i) (j) : IsProbabilityMeasure (μ i j) := (F i j).probability θ (hr i j).mem
  let s := independentScore (fun i => Measure.pi (μ i))
    (fun i => independentScore (μ i) (fun j => (F i j).pointScore (hr i j)))
  have he : t =ᵐ[(Measure.pi (F.law θ)).bind K] (kernelScore s K).toFun :=
    F.projection_eq hr K ht
  exact ⟨(kernelScore s K).memLp.ae_eq he.symm,
    (integral_congr_ae he).trans (kernelScore s K).centered⟩

variable [MeasurableSpace.CountableOrCountablyGenerated (E p) V] (π : CompactPrior Θ)

include π in
/-- The same measurable choice works at every interior parameter. -/
theorem measurable_projection :
    ∃ t : E p → V → E p, Measurable (Function.uncurry t) ∧
      ∀ θ ∈ interior Θ, F.HasProjection K θ (t θ) := by
  let M := F.model π
  let S := M.scores π.nonempty
  obtain ⟨t, hm, ht⟩ := HasTestScoreAt.measurable_projection S.input S.inputScore
    K S.measurable_inputScore
  refine ⟨fun θ => (t θ).toFun, hm, fun θ hθ => ?_⟩
  have he : S.input θ = Measure.pi (F.law θ) := congrArg Measure.pi
    ((M.scores_law π.nonempty hθ).trans (F.model_law π (interior_subset hθ)))
  have hs : (S.inputScore θ).toFun =ᵐ[S.input θ] F.fullGradient θ := by
    have hc := M.input_gradient π.nonempty hθ
    rw [show M.law θ = F.law θ from F.model_law π (interior_subset hθ)] at hc
    have ha := hc.trans (F.model_gradient π hθ)
    rw [← he] at ha
    exact ha
  have hp : MeasurePreserving Prod.fst (S.input θ ⊗ₘ K) (S.input θ) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hq : MeasurePreserving Prod.snd (S.input θ ⊗ₘ K) ((K ∘ₖ S.input) θ) :=
    ⟨measurable_snd, Measure.snd_compProd _ _⟩
  refine ⟨(hm.comp measurable_prodMk_left).aemeasurable, ?_⟩
  rw [← he]
  have hk : (t θ).toFun ∘ Prod.snd =ᵐ[S.input θ ⊗ₘ K]
      (kernelScore (S.inputScore θ) K).toFun ∘ Prod.snd :=
    hq.quasiMeasurePreserving.ae (ht θ)
  rw [kernelScore_comp_snd] at hk
  exact hk.trans (condExp_congr_ae (hp.quasiMeasurePreserving.ae hs))

end DominatedSample

namespace SiteSample
variable (F : SiteSample Θ X n) (h : F.HasFiniteInformation)
    {θ : E p} {t u : V → E p}
include h

theorem projection_unique (hr : F.RegularAt θ)
    (ht : F.HasProjection K θ t) (hu : F.HasProjection K θ u) :
    t =ᵐ[(Measure.pi (F.law θ)).bind K] u :=
  (F.records h).projection_unique K (F.records_regular h hr) ht hu

theorem projection_regular (hr : F.RegularAt θ) (ht : F.HasProjection K θ t) :
    MemLp t 2 ((Measure.pi (F.law θ)).bind K) ∧
      ∫ y, t y ∂(Measure.pi (F.law θ)).bind K = 0 :=
  (F.records h).projection_regular K (F.records_regular h hr) ht

variable [MeasurableSpace.CountableOrCountablyGenerated (E p) V] (π : CompactPrior Θ)

include π in
theorem measurable_projection :
    ∃ t : E p → V → E p, Measurable (Function.uncurry t) ∧
      ∀ θ ∈ interior Θ, F.HasProjection K θ (t θ) :=
  (F.records h).measurable_projection K π

/-- A common version satisfying the projection identity prior-almost
everywhere with an integrable Fisher field. -/
theorem exists_integrable_projection
    (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law) :
    ∃ t : E p → V → E p, Measurable (Function.uncurry t) ∧
      (∀ᵐ θ ∂π.law, F.HasProjection K θ (t θ)) ∧
      Integrable (fun θ => F.transcriptInformation K θ (t θ)) π.law := by
  obtain ⟨t, hm, ht⟩ := F.measurable_projection K h π
  have ha : ∀ᵐ θ ∂π.law, F.HasProjection K θ (t θ) :=
    π.ae_interior.mono ht
  exact ⟨t, hm, ha, (F.records h).transcript_integrable K π (F.records_integrable h π hi)
    (u := t) ha⟩

end SiteSample

end FormalDP
end
