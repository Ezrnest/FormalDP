import FormalDP.Papers.FederatedVanTrees.Records.RecordSample
import FormalDP.Papers.FederatedVanTrees.Sites.SiteObservation

/-!
# Observation laws for heterogeneous records

Decoding at the kernel input leaves the estimator, its distribution
and the entire output space unchanged. Transfer the Bayes risk and
the true conditional score projections on the joint data-output law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace RecordSample

variable {p d : ℕ} {ι : Type*} {n : ι → ℕ} {D : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] {Θ : Set (E p)} {ρ : ι → ℝ}
    (F : RecordSample Θ D)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ

variable [Fintype ι] {V : Type*} [MeasurableSpace V]
    (K : Kernel (RecordData D) V) [IsMarkovKernel K]

/-- The sum of the actual score vectors on the original input. -/
def fullGradient (θ : E p) (x : RecordData D) := ∑ i, (F i).gradientSum θ (x i)

/-- The first identity in Assumption 1(vii). -/
def HasProjection (θ : E p) (t : V → E p) : Prop :=
  let R := Measure.pi (F.law θ) ⊗ₘ K
  AEMeasurable t ((Measure.pi (F.law θ)).bind K) ∧
    t ∘ Prod.snd =ᵐ[R] R[F.fullGradient θ ∘ Prod.fst |
      MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›]

def transcriptInformation (θ : E p) (t : V → E p) :=
  operatorMatrix p (scoreInformation ((Measure.pi (F.law θ)).bind K) t)

def contribution (θ : E p) (i : ι) :=
  let R := Measure.pi (F.law θ) ⊗ₘ K
  operatorMatrix p (scoreInformation R
    (R[(fun z => (F i).gradientSum θ (z.1 i)) | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›]))

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (e : ∀ i j, MeasurableEncoding (D i j) (X i))

/-- The product encoding acts separately on each observation. -/
def dataEncoding : MeasurableEncoding (RecordData D) (∀ i, Dataset (X i) (n i)) :=
  MeasurableEncoding.pi (fun i => MeasurableEncoding.pi (e i))

/-- The output kernel applied after decoding the site samples. -/
def decoded := K.comap (dataEncoding e).decode (dataEncoding e).measurable_decode

instance : IsMarkovKernel (decoded K e) := by unfold decoded; infer_instance

omit [Fintype ι] in
theorem decode_site {θ : E p} (hθ : θ ∈ Θ) (i : ι) :
    MeasurePreserving (MeasurableEncoding.pi (e i)).decode ((F.encode e).law θ i) (F.law θ i) := by
  refine ⟨(MeasurableEncoding.pi (e i)).measurable_decode, ?_⟩
  rw [show (F.encode e).law θ i = _ from (F i).encode_law (e i) hθ]
  exact (MeasurableEncoding.pi (e i)).map_decode _

omit [Fintype ι] in
theorem encode_probability {θ : E p} (hθ : θ ∈ Θ) (i : ι) :
    IsProbabilityMeasure ((F.encode e).law θ i) := by
  letI : IsProbabilityMeasure (F.law θ i) := F.probability hθ i
  rw [show (F.encode e).law θ i = (F.law θ i).map (MeasurableEncoding.pi (e i)).encode from
    (F i).encode_law (e i) hθ]
  exact (Measure.isProbabilityMeasure_map_iff (MeasurableEncoding.pi (e i)).measurable_encode.aemeasurable).mpr inferInstance

theorem encode_data {θ : E p} (hθ : θ ∈ Θ) :
    Measure.pi ((F.encode e).law θ) = (Measure.pi (F.law θ)).map (dataEncoding e).encode := by
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hθ
  rw [dataEncoding, MeasurableEncoding.pi_map]
  exact congrArg Measure.pi (funext fun i => (F i).encode_law (e i) hθ)

omit [IsMarkovKernel K] in
theorem encode_output {θ : E p} (hθ : θ ∈ Θ) :
    (Measure.pi ((F.encode e).law θ)).bind (decoded K e) = (Measure.pi (F.law θ)).bind K := by
  rw [F.encode_data e hθ]
  exact (dataEncoding e).bind_decode _ K

theorem encode_joint {θ : E p} (hθ : θ ∈ Θ) :
    MeasurePreserving (Prod.map (dataEncoding e).encode id) (Measure.pi (F.law θ) ⊗ₘ K)
      (Measure.pi ((F.encode e).law θ) ⊗ₘ decoded K e) := by
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hθ
  rw [F.encode_data e hθ]
  exact (dataEncoding e).joint _ K

omit [IsMarkovKernel K] in
theorem encode_risk (π : CompactPrior Θ) (l : E p → V → ℝ≥0∞) :
    (∫⁻ θ, ∫⁻ y, l θ y ∂(Measure.pi ((F.encode e).law θ)).bind (decoded K e) ∂π.law) =
      ∫⁻ θ, ∫⁻ y, l θ y ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  apply lintegral_congr_ae
  filter_upwards [π.ae_interior] with θ hθ
  rw [F.encode_output K e (interior_subset hθ)]

omit [IsMarkovKernel K] in
theorem encode_integral {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (π : CompactPrior Θ) (l : E p → V → B) :
    (∫ θ, ∫ y, l θ y ∂(Measure.pi ((F.encode e).law θ)).bind (decoded K e) ∂π.law) =
      ∫ θ, ∫ y, l θ y ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  apply integral_congr_ae
  filter_upwards [π.ae_interior] with θ hθ
  rw [F.encode_output K e (interior_subset hθ)]

theorem encode_projection {θ : E p} (hθ : θ ∈ Θ) (t : V → E p) :
    (F.encode e).HasProjection (decoded K e) θ t ↔ F.HasProjection K θ t := by
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hθ
  unfold SiteSample.HasProjection HasProjection
  dsimp only
  rw [F.encode_output K e hθ, F.encode_data e hθ]
  exact and_congr Iff.rfl ((dataEncoding e).projection_iff _ K (F.fullGradient θ) t)

omit [IsMarkovKernel K] in
theorem encode_transcript {θ : E p} (hθ : θ ∈ Θ) (t : V → E p) :
    (F.encode e).transcriptInformation (decoded K e) θ t = F.transcriptInformation K θ t := by
  rw [SiteSample.transcriptInformation, F.encode_output K e hθ]
  rfl

theorem encode_contribution {θ : E p} (hθ : θ ∈ Θ) (i : ι) :
    (F.encode e).contribution (decoded K e) θ i = F.contribution K θ i := by
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hθ
  unfold SiteSample.contribution contribution
  rw [F.encode_data e hθ]
  exact congrArg (operatorMatrix p)
    ((dataEncoding e).projectedInformation_map _ K (fun x => (F i).gradientSum θ (x i)))

variable [∀ i j, StandardBorelSpace (D i j)]

theorem decode_private (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ) :
    IsPrivateTranscript (decoded K e) ρ :=
  hK.decoded hρ e

theorem decode_posterior {θ : E p} (hθ : θ ∈ Θ)
    (hp : letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hθ
          HasProductPosterior (F.law θ) K) :
    letI : ∀ i, IsProbabilityMeasure ((F.encode e).law θ i) :=
      F.encode_probability e hθ
    HasProductPosterior ((F.encode e).law θ) (decoded K e) := by
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hθ
  letI : ∀ i, IsProbabilityMeasure ((F.encode e).law θ i) := F.encode_probability e hθ
  exact hp.comap ((F.encode e).law θ) _ (F.decode_site e hθ)

variable (h : F.HasFiniteInformation) {θ : E p} {t u : V → E p}
include h

theorem projection_unique (hr : F.RegularAt θ)
    (ht : F.HasProjection K θ t) (hu : F.HasProjection K θ u) :
    t =ᵐ[(Measure.pi (F.law θ)).bind K] u := by
  let c := F.code ⟨θ,hr.mem⟩
  rw [← F.encode_output K c hr.mem]
  exact (F.encode c).projection_unique (decoded K c) ((F.encode_finite c).mpr h)
    ((F.encode_regular c).mpr hr) ((F.encode_projection K c hr.mem t).mpr ht)
    ((F.encode_projection K c hr.mem u).mpr hu)

theorem projection_regular (hr : F.RegularAt θ) (ht : F.HasProjection K θ t) :
    MemLp t 2 ((Measure.pi (F.law θ)).bind K) ∧
      ∫ y, t y ∂(Measure.pi (F.law θ)).bind K = 0 := by
  let c := F.code ⟨θ,hr.mem⟩
  rw [← F.encode_output K c hr.mem]
  exact (F.encode c).projection_regular (decoded K c) ((F.encode_finite c).mpr h)
    ((F.encode_regular c).mpr hr) ((F.encode_projection K c hr.mem t).mpr ht)

variable (π : CompactPrior Θ)

omit h [∀ i j, StandardBorelSpace (D i j)] in
theorem encode_ae_projection {s : E p → V → E p}
    (hs : ∀ᵐ θ ∂π.law, F.HasProjection K θ (s θ)) :
    ∀ᵐ θ ∂π.law, (F.encode e).HasProjection (decoded K e) θ (s θ) := by
  filter_upwards [π.ae_interior, hs] with θ hθ h'
  exact (F.encode_projection K e (interior_subset hθ) _).mpr h'

omit h [IsMarkovKernel K] [∀ i j, StandardBorelSpace (D i j)] in
theorem encode_average (s : E p → V → E p) :
    (∫ θ, (F.encode e).transcriptInformation (decoded K e) θ (s θ) ∂π.law) =
      ∫ θ, F.transcriptInformation K θ (s θ) ∂π.law := by
  apply integral_congr_ae
  filter_upwards [π.ae_interior] with θ hθ
  exact F.encode_transcript K e (interior_subset hθ) _

variable [MeasurableSpace.CountableOrCountablyGenerated (E p) V]

include π in
theorem measurable_projection :
    ∃ t : E p → V → E p, Measurable (Function.uncurry t) ∧
      ∀ θ ∈ interior Θ, F.HasProjection K θ (t θ) := by
  let c := F.code (π.nonempty.mono interior_subset)
  obtain ⟨t,hm,ht⟩ :=
    (F.encode c).measurable_projection (decoded K c) ((F.encode_finite c).mpr h) π
  exact ⟨t,hm,fun θ hθ => (F.encode_projection K c (interior_subset hθ) _).mp (ht θ hθ)⟩

theorem transcript_integrable
    (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law) {s : E p → V → E p}
    (hs : ∀ᵐ θ ∂π.law, F.HasProjection K θ (s θ)) :
    Integrable (fun θ => F.transcriptInformation K θ (s θ)) π.law := by
  let c := F.code (π.nonempty.mono interior_subset)
  let hc := (F.encode_finite c).mpr h
  have hh := ((F.encode c).records hc).transcript_integrable (decoded K c) π
    ((F.encode c).records_integrable hc π (F.encode_integrable c π hi))
    (u := s) (F.encode_ae_projection K c π hs)
  refine hh.congr ?_
  filter_upwards [π.ae_interior] with θ hθ
  exact F.encode_transcript K c (interior_subset hθ) _

theorem exists_integrable_projection
    (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law) :
    ∃ t : E p → V → E p, Measurable (Function.uncurry t) ∧
      (∀ θ ∈ interior Θ, F.HasProjection K θ (t θ)) ∧
      Integrable (fun θ => F.transcriptInformation K θ (t θ)) π.law := by
  obtain ⟨t,hm,ht⟩ := F.measurable_projection K h π
  exact ⟨t,hm,ht,F.transcript_integrable K h π hi (s := t) (π.ae_interior.mono ht)⟩

end RecordSample
end FormalDP
end
