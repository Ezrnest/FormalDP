import FormalDP.Papers.FederatedVanTrees.Records.RecordInformation
import FormalDP.Papers.FederatedVanTrees.Sites.SiteRisk

/-!
# The public transcript's allocation on the original records

Whiten the actual conditional second moment at every interior point.
The range constraint determines this allocation uniquely from the site
contributions. Any record encodings used to establish measurability
or feasibility therefore produce the same allocation.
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
open scoped Classical

variable [∀ i j, StandardBorelSpace (D i j)]
variable [Fintype ι] {V : Type*} [MeasurableSpace V]
    (K : Kernel (RecordData D) V) [IsMarkovKernel K]
variable (h : F.HasFiniteInformation) (π : CompactPrior Θ)
    (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)

/-- Whiten the actual site moment on the interior and set the
allocation to zero at all remaining parameters. -/
def allocation (θ : E p) (i : ι) :=
  if hθ : θ ∈ interior Θ then
    informationAllocation (F.info_posSemidef h
      (F.regularAt_of_interior h π.compact.measurableSet hθ) i) (F.contribution K θ i)
  else 0

omit [IsMarkovKernel K] in
/-- Only the measurability of the parameter domain is used. -/
theorem allocation_independent (π' : CompactPrior Θ) :
    F.allocation K h π = F.allocation K h π' := rfl

omit [IsMarkovKernel K] in
theorem allocation_zero {θ : E p} (hθ : θ ∉ interior Θ) (i : ι) :
    F.allocation K h π θ i = 0 := dite_eq_right hθ

omit [IsMarkovKernel K] in
/-- A feasible representation of these site contributions, zero off
the interior, is the canonical one. -/
theorem allocation_unique (B : Alloc) (hb : IsAllocationOn Θ F.info n ρ B)
    (hz : ∀ θ ∉ interior Θ, ∀ i, B θ i = 0)
    (he : ∀ θ ∈ interior Θ, ∀ i,
      F.contribution K θ i = CFC.sqrt (F.info θ i) * B θ i * CFC.sqrt (F.info θ i)) :
    F.allocation K h π = B := by
  funext θ i
  by_cases hθ : θ ∈ interior Θ
  · have hj := F.info_posSemidef h (F.regularAt_of_interior h π.compact.measurableSet hθ) i
    obtain ⟨hp,hu,hr,_⟩ := (hb i).2 θ (interior_subset hθ)
    rw [allocation, dite_eq_left hθ]
    exact informationAllocation_unique hj hp ((allocation_range_iff hj hp).mpr ⟨hu,hr⟩)
      (he θ hθ i).symm
  · rw [F.allocation_zero K h π hθ i, hz θ hθ i]

omit [∀ i j, StandardBorelSpace (D i j)] [IsMarkovKernel K] in
/-- A measurable readout at one parameter does not need countable
generation of the output space. -/
theorem exists_projection (θ : E p) :
    ∃ t : V → E p, StronglyMeasurable t ∧ F.HasProjection K θ t := by
  let R := Measure.pi (F.law θ) ⊗ₘ K
  obtain ⟨s,hs,he⟩ := (stronglyMeasurable_condExp
    (μ := R) (m := MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›)
    (f := F.fullGradient θ ∘ Prod.fst)).exists_eq_measurable_comp
  exact ⟨s,hs,hs.aemeasurable, Filter.EventuallyEq.of_eq he.symm⟩

variable [DecidableEq ι] (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ)
variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (e : ∀ i j, MeasurableEncoding (D i j) (X i))

include h hρ hK

/-- Each contribution is the actual conditional moment before any
representation change. This pointwise identity needs no integrability
under the prior. -/
theorem allocation_site {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    let J := F.info θ i
    F.contribution K θ i = CFC.sqrt J * F.allocation K h π θ i * CFC.sqrt J := by
  have hr := F.regularAt_of_interior h π.compact.measurableSet hθ
  have hj := F.info_posSemidef h hr i
  obtain ⟨s,_,ht⟩ := F.exists_projection K θ
  have hb := (F.matrix_contraction K h hr ht hρ hK).2 i
  rw [allocation, dite_eq_left hθ]
  exact (informationAllocation_spec hj hb.1 hb.2.1).2.2.1.symm

theorem allocation_trace {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    let hj := F.info_posSemidef h (F.regularAt_of_interior h π.compact.measurableSet hθ) i
    Matrix.trace (F.allocation K h π θ i) =
      Matrix.trace (rangeInverse hj.isHermitian * F.contribution K θ i) := by
  intro hj
  obtain ⟨_,_,ht⟩ := F.exists_projection K θ
  have ha := (F.matrix_contraction K h (F.regularAt_of_interior h π.compact.measurableSet hθ)
    ht hρ hK).2 i
  rw [allocation, dite_eq_left hθ]
  exact (informationAllocation_spec hj ha.1 ha.2.1).2.2.2

theorem allocation_apply {θ : E p} (hθ : θ ∈ interior Θ)
    {t : V → E p} (ht : F.HasProjection K θ t) :
    allocatedFisher F.info (F.allocation K h π) θ = F.transcriptInformation K θ t := by
  have hr := F.regularAt_of_interior h π.compact.measurableSet hθ
  rw [(F.matrix_contraction K h hr ht hρ hK).1]
  exact Finset.sum_congr rfl fun i _ => (F.allocation_site K h π hρ hK hθ i).symm

variable [MeasurableSpace.CountablyGenerated V]

include hi

/-- Every measurable encoding returns the same allocation. -/
theorem encode_allocation :
    (F.encode e).allocation (decoded K e) ((F.encode_finite e).mpr h) π =
      F.allocation K h π := by
  let hc := (F.encode_finite e).mpr h
  have hk := decode_private K e hρ hK
  have hb := (F.encode e).allocation_feasible (decoded K e) hc π
    (F.encode_integrable e π hi) hρ hk
  symm
  refine F.allocation_unique K h π _ ((F.encode_feasible_iff e _).mp hb) ?_ ?_
  · intro θ hθ i
    unfold SiteSample.allocation Transcript.dominatedAllocation Transcript.compactAllocation
    rw [Set.indicator_of_notMem hθ]
    rfl
  · intro θ hθ i
    rw [← F.encode_contribution K e (interior_subset hθ),
      ← F.encode_info e (interior_subset hθ)]
    exact (F.encode e).allocation_site (decoded K e) hc π hρ hk hθ i

theorem allocation_feasible :
    IsAllocationOn Θ F.info n ρ (F.allocation K h π) := by
  let c := F.code (π.nonempty.mono interior_subset)
  rw [← F.encode_allocation K h π hi hρ hK c, ← F.encode_feasible_iff c]
  exact (F.encode c).allocation_feasible (decoded K c) ((F.encode_finite c).mpr h) π
    (F.encode_integrable c π hi) hρ (decode_private K c hρ hK)

/-- The resulting total uses exactly the original likelihood score
whenever the projection hypothesis of Assumption 1(vii) is supplied. -/
theorem allocation_total {s : E p → V → E p}
    (hs : ∀ᵐ θ ∂π.law, F.HasProjection K θ (s θ)) :
    F.total π (F.allocation K h π) =
      π.information + ∫ θ, F.transcriptInformation K θ (s θ) ∂π.law := by
  let c := F.code (π.nonempty.mono interior_subset)
  rw [← F.encode_allocation K h π hi hρ hK c, ← F.encode_total c,
    ← F.encode_average K c π s]
  exact (F.encode c).allocation_total (decoded K c) ((F.encode_finite c).mpr h) π
    (F.encode_integrable c π hi) (u := s) (F.encode_ae_projection K c π hs)
    hρ (decode_private K c hρ hK)

end RecordSample
end FormalDP
end
