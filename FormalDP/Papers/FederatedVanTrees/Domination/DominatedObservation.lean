import FormalDP.Papers.FederatedVanTrees.Domination.DominatedSample
import FormalDP.Papers.FederatedVanTrees.Domination.CompactObservation

/-!
# Original log scores on the raw and output spaces

The first projection identity of Assumption 1(vii) is imposed only
at the parameter under consideration. It determines the actual score
and hence the second identity on the induced observation law. No
choice of a density off the parameter set enters the proof.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Filter
namespace DominatedSample
variable {p : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : DominatedSample Θ X n)

/-- The local requirements of the raw score identities at a fixed
parameter. These are automatic in the interior. -/
def RegularAt (θ : E p) := ∀ i j, (F i j).RegularAt θ

theorem regularAt_of_interior (hΘ : MeasurableSet Θ) {θ : E p}
    (hθ : θ ∈ interior Θ) : F.RegularAt θ :=
  fun i j => (F i j).regularAt_of_interior hΘ hθ

/-- The original sum of site log gradients, including at a boundary point. -/
def siteGradient (θ : E p) (i : ι) (x : Dataset (X i) (n i)) : E p :=
  ∑ j, (F i j).logGradient θ (x j)

variable {θ : E p} (hr : F.RegularAt θ)

theorem site_information_at (i : ι) :
    letI : ∀ j, IsProbabilityMeasure ((F i j).law θ) :=
      fun j => (F i j).probability θ (hr i j).mem
    fisherInformation (independentScore (fun j => (F i j).law θ)
      (fun j => (F i j).pointScore (hr i j))) = F.siteInformation θ i := by
  letI (j : Fin (n i)) : IsProbabilityMeasure ((F i j).law θ) :=
    (F i j).probability θ (hr i j).mem
  refine (independentScore_fisher (fun j => (F i j).law θ) (fun j => (F i j).pointScore (hr i j))).trans ?_
  unfold siteInformation
  exact Finset.sum_congr rfl fun j _ => (F i j).pointScore_fisher (hr i j)

include hr

/-- Raw Fisher additivity at every point satisfying the moment identities. -/
theorem site_regular_at (i : ι) :
    (∫ x, F.siteGradient θ i x ∂F.law θ i) = 0 ∧
      scoreInformation (F.law θ i) (F.siteGradient θ i) = F.siteInformation θ i := by
  letI (j : Fin (n i)) : IsProbabilityMeasure ((F i j).law θ) :=
    (F i j).probability θ (hr i j).mem
  let s := independentScore (fun j => (F i j).law θ) (fun j => (F i j).pointScore (hr i j))
  exact ⟨s.centered, (fisher_eq_scoreInformation s Filter.EventuallyEq.rfl).symm.trans
    (F.site_information_at hr i)⟩

theorem info_posSemidef (i : ι) : (F.info θ i).PosSemidef := by
  letI (j : Fin (n i)) : IsProbabilityMeasure ((F i j).law θ) :=
    (F i j).probability θ (hr i j).mem
  rw [info, ← F.site_information_at hr]
  exact (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _)

variable [Fintype ι] {W : Type*} [MeasurableSpace W]
    (K : Kernel ((i : ι) → Dataset (X i) (n i)) W) [IsMarkovKernel K]

/-- The conditional second moment of site i on the full joint experiment. -/
def projectedSite (θ : E p) (i : ι) :=
  let R := Measure.pi (F.law θ) ⊗ₘ K
  operatorMatrix p (scoreInformation R
    (R[(fun z => F.siteGradient θ i (z.1 i)) | MeasurableSpace.comap Prod.snd ‹MeasurableSpace W›]))

def fullGradient (θ : E p) (x : (i : ι) → Dataset (X i) (n i)) : E p :=
  ∑ i, F.siteGradient θ i (x i)

/-- The first equality in the transcript score projection formula. -/
def HasProjection (θ : E p) (t : W → E p) : Prop :=
  let R := Measure.pi (F.law θ) ⊗ₘ K
  AEMeasurable t ((Measure.pi (F.law θ)).bind K) ∧
    t ∘ Prod.snd =ᵐ[R] R[F.fullGradient θ ∘ Prod.fst |
      MeasurableSpace.comap Prod.snd ‹MeasurableSpace W›]

/-- The raw second moment of any given version of the output score. -/
def transcriptInformation (θ : E p) (t : W → E p) :=
  operatorMatrix p (scoreInformation ((Measure.pi (F.law θ)).bind K) t)

local notation "laws" => (fun i j => DominatedFamily.law (F i j) θ)
local notation "scores" => (fun i j => DominatedFamily.pointScore (F i j) (hr i j))
local notation "combined" => independentScore (fun i => Measure.pi (laws i))
  (fun i => independentScore (laws i) (scores i))

variable {t : W → E p} (ht : F.HasProjection K θ t)
include ht

/-- Any projected score agrees with the canonical channel score, even
if it is only measurable in the completion of the output law. -/
theorem projection_eq :
    letI : ∀ i j, IsProbabilityMeasure (laws i j) :=
      fun i j => (F i j).probability θ (hr i j).mem
    t =ᵐ[(Measure.pi (F.law θ)).bind K] (kernelScore combined K).toFun := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  exact kernelScore_eq_of_ae_projection combined K ht.1 ht.2

theorem projection_information :
    letI : ∀ i j, IsProbabilityMeasure (laws i j) :=
      fun i j => (F i j).probability θ (hr i j).mem
    F.transcriptInformation K θ t = operatorMatrix p (fisherInformation (kernelScore combined K)) := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  exact congrArg (operatorMatrix p)
    (fisher_eq_scoreInformation (kernelScore combined K) (F.projection_eq hr K ht).symm).symm

/-- The second equality of the transcript score projection formula. -/
theorem projection_moment :
    let R := Measure.pi (F.law θ) ⊗ₘ K
    F.transcriptInformation K θ t =
      operatorMatrix p (scoreInformation R (R[F.fullGradient θ ∘ Prod.fst |
        MeasurableSpace.comap Prod.snd ‹MeasurableSpace W›])) := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  rw [F.projection_information hr K ht, kernelScore_information]
  rfl

omit hr ht
variable (π : CompactPrior Θ)

theorem model_gradient (hθ : θ ∈ interior Θ) :
    (F.model π).fullGradient θ =ᵐ[Measure.pi (F.law θ)] F.fullGradient θ := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) :=
    (F i j).probability θ (interior_subset hθ)
  letI (i : ι) : IsProbabilityMeasure (F.law θ i) := by
    change IsProbabilityMeasure (Measure.pi (laws i))
    infer_instance
  have he (i) : (F.model π).siteGradient θ i =ᵐ[F.law θ i] F.siteGradient θ i := by
    have hc (j) := (Measure.quasiMeasurePreserving_eval (laws i) j).ae
      ((F i j).compactModel_score π.compact.measurableSet hθ)
    filter_upwards [ae_all_iff.mpr hc] with x hx
    exact Finset.sum_congr rfl fun j _ => hx j
  filter_upwards [ae_all_iff.mpr (fun i =>
    (Measure.quasiMeasurePreserving_eval (F.law θ) i).ae (he i))] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

include ht in
theorem model_observation (hθ : θ ∈ interior Θ) :
    (F.model π).observedInformation K θ = F.transcriptInformation K θ t := by
  have hr := F.regularAt_of_interior π.compact.measurableSet hθ
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  letI (i : ι) : IsProbabilityMeasure (F.law θ i) := by
    change IsProbabilityMeasure (Measure.pi (laws i))
    infer_instance
  have hp : MeasurePreserving Prod.fst (Measure.pi (F.law θ) ⊗ₘ K) (Measure.pi (F.law θ)) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hc := condExp_congr_ae (m := MeasurableSpace.comap Prod.snd ‹MeasurableSpace W›)
    (hp.quasiMeasurePreserving.ae (p := fun x => (F.model π).fullGradient θ x = F.fullGradient θ x)
      (F.model_gradient π hθ))
  rw [F.projection_moment hr K ht, CompactSample.observedInformation,
    F.model_law π (interior_subset hθ)]
  ext i j
  rw [scoreInformation_apply, scoreInformation_apply]
  apply integral_congr_ae
  filter_upwards [hc] with z hz
  simp only [Function.comp_def] at hz ⊢
  rw [hz]

variable [MeasurableSpace.CountableOrCountablyGenerated (E p) W]
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)
    {u : E p → W → E p} (hu : ∀ᵐ θ ∂π.law, F.HasProjection K θ (u θ))

include hi hu

theorem transcript_integrable :
    Integrable (fun θ => F.transcriptInformation K θ (u θ)) π.law := by
  refine ((F.model π).observed_integrable π K (F.model_integrable π hi)).congr ?_
  filter_upwards [π.ae_interior, hu] with θ hθ ht
  exact F.model_observation K ht π hθ

theorem model_average :
    (F.model π).observedAverage π K =
      ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law := by
  rw [(F.model π).observedAverage_eq_integral π K (F.model_integrable π hi)]
  apply integral_congr_ae
  filter_upwards [π.ae_interior, hu] with θ hθ ht
  exact F.model_observation K ht π hθ

theorem transcript_posDef :
    (π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law).PosDef := by
  rw [← F.model_average K π hi hu]
  exact (F.model π).observed_total_posDef π K (F.model_integrable π hi)

end DominatedSample
end FormalDP
end
