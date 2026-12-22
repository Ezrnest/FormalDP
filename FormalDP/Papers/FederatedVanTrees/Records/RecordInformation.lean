import FormalDP.Papers.FederatedVanTrees.Records.RecordObservation

/-!
# Pointwise contraction on arbitrary record spaces

Use the given score version of the original public transcript and the
conditional moments of each true site score. The fixed parameter can
be any regular point, including a boundary point.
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

variable [∀ i j, StandardBorelSpace (D i j)]
variable [Fintype ι] {V : Type*} [MeasurableSpace V]
    (K : Kernel (RecordData D) V) [IsMarkovKernel K]

variable (h : F.HasFiniteInformation) {θ : E p} (hr : F.RegularAt θ)
    {t : V → E p} (ht : F.HasProjection K θ t)

omit [Fintype ι] in
include h hr in
theorem info_posSemidef (i : ι) : (F.info θ i).PosSemidef := by
  let c := F.code ⟨θ,hr.mem⟩
  rw [← F.encode_info c hr.mem]
  exact (F.encode c).info_posSemidef ((F.encode_finite c).mpr h) ((F.encode_regular c).mpr hr) i

include h hr ht

theorem projection_moment :
    let R := Measure.pi (F.law θ) ⊗ₘ K
    F.transcriptInformation K θ t =
      operatorMatrix p (scoreInformation R (R[F.fullGradient θ ∘ Prod.fst |
        MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›])) := by
  let c := F.code ⟨θ,hr.mem⟩
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hr.mem
  rw [← F.encode_transcript K c hr.mem,
    (F.encode c).projection_moment (decoded K c) ((F.encode_finite c).mpr h)
      ((F.encode_regular c).mpr hr) ((F.encode_projection K c hr.mem t).mpr ht)]
  dsimp only
  rw [F.encode_data c hr.mem]
  exact congrArg (operatorMatrix p)
    ((dataEncoding c).projectedInformation_map _ K (F.fullGradient θ))

variable [DecidableEq ι]

/-- A.4 needs only the factorization under this parameter. -/
theorem score_decomposition
    (hp : letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hr.mem
          HasProductPosterior (F.law θ) K) :
    F.transcriptInformation K θ t = ∑ i, F.contribution K θ i := by
  let c := F.code ⟨θ,hr.mem⟩
  have he := (F.encode c).score_decomposition (decoded K c) ((F.encode_finite c).mpr h)
    ((F.encode_regular c).mpr hr) ((F.encode_projection K c hr.mem t).mpr ht)
    (F.decode_posterior K c hr.mem hp)
  simpa only [F.encode_transcript K c hr.mem, F.encode_contribution K c hr.mem] using he

variable (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ)
include hρ hK

/-- III.3 for record-specific spaces, reference measures and densities. -/
theorem matrix_contraction :
    F.transcriptInformation K θ t = ∑ i, F.contribution K θ i ∧
    ∀ i, let L := F.contribution K θ i
         L.PosSemidef ∧ (F.info θ i - L).PosSemidef ∧
           Matrix.trace (rangeInverse (F.info_posSemidef h hr i).isHermitian * L) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  let c := F.code ⟨θ,hr.mem⟩
  have hc := (F.encode_finite c).mpr h
  have hr' := (F.encode_regular c).mpr hr
  obtain ⟨he,ha⟩ := (F.encode c).matrix_contraction (decoded K c) hc hr'
    ((F.encode_projection K c hr.mem t).mpr ht) hρ (decode_private K c hρ hK)
  refine ⟨?_, fun i => ?_⟩
  · simpa only [F.encode_transcript K c hr.mem, F.encode_contribution K c hr.mem] using he
  · have hj := congrFun (F.encode_info c hr.mem) i
    have hinv := rangeInverse_congr ((F.encode c).info_posSemidef hc hr' i).isHermitian
      (F.info_posSemidef h hr i).isHermitian hj
    dsimp only
    rw [← hinv, ← hj, ← F.encode_contribution K c hr.mem i]
    exact ha i

/-- The equivalent range-restricted form, using one allocation for the
total and each site, including singular matrices. -/
theorem matrix_allocation :
    ∃ B : ι → Mat, F.transcriptInformation K θ t =
        ∑ i, CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
      ∀ i, F.contribution K θ i =
        CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
        (B i).PosSemidef ∧ (informationProjection (F.info_posSemidef h hr i) - B i).PosSemidef ∧
        Matrix.trace (B i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  obtain ⟨he,ha⟩ := F.matrix_contraction K h hr ht hρ hK
  let B := fun i => informationAllocation (F.info_posSemidef h hr i) (F.contribution K θ i)
  have hb (i) := informationAllocation_spec (F.info_posSemidef h hr i) (ha i).1 (ha i).2.1
  refine ⟨B, he.trans (Finset.sum_congr rfl fun i _ => (hb i).2.2.1.symm), fun i => ?_⟩
  exact ⟨(hb i).2.2.1.symm, (hb i).1, (hb i).2.1, (hb i).2.2.2.trans_le (ha i).2.2⟩

theorem heterogeneous_trace :
    Matrix.trace (F.transcriptInformation K θ t) ≤ heterogeneousTraceBudget n ρ (F.info θ) := by
  obtain ⟨he,ha⟩ := F.matrix_contraction K h hr ht hρ hK
  rw [he, Matrix.trace_sum]
  exact Finset.sum_le_sum fun i _ => clientTraceCap_bound (F.info_posSemidef h hr i)
    (ha i).1 (ha i).2.1 (ha i).2.2

end RecordSample
end FormalDP
end
