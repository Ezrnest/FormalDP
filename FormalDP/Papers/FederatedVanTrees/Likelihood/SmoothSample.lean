import FormalDP.Statistics.DensityModels.ObservedExperiment
import FormalDP.Papers.FederatedVanTrees.Likelihood.TranscriptLikelihood
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.RoundRisk

/-!
# Smooth experiments in the raw likelihood formulation of Assumption 1

Use the actual records, laws and Fisher information of an application
also at boundary points. For finite experiments and for experiments with
integrable C¹ envelopes, one likelihood version satisfies the score
projection for **all** parameters of the model.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace FederatedSample

variable {p : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {U : Set (E p)} (F : FederatedSample U X n)

def Smooth := ∀ i j, (F i j).Smooth

def Enveloped := ∀ i j, (F i j).Enveloped

theorem enveloped_smooth (he : F.Enveloped) : F.Smooth := fun i j => (he i j).smooth

variable (h : F.Smooth)

def smoothRecords : RecordSample U (fun i (_ : Fin (n i)) => X i) :=
  fun i => RegularExperiment.site (F i) (h i)

theorem smoothRecords_law (θ : E p) : (F.smoothRecords h).law θ = F.law θ :=
  funext fun i => RegularExperiment.site_law (F i) (h i) θ

theorem smoothRecords_info {θ : E p} (hθ : θ ∈ U) :
    (F.smoothRecords h).info θ = F.info θ :=
  funext fun i => congrArg (operatorMatrix p) (RegularExperiment.site_information (F i) (h i) hθ)

theorem smoothRecords_finite : (F.smoothRecords h).HasFiniteInformation :=
  fun i _ hθ => RegularExperiment.site_finite _ (h i) (interior_subset hθ)

theorem smoothRecords_regular {θ : E p} (hθ : θ ∈ U) :
    (F.smoothRecords h).RegularAt θ := by
  refine ⟨hθ, fun i j => ?_, fun i j => ?_, fun i => RegularExperiment.site_finite _ (h i) hθ⟩
  · rw [smoothRecords, RegularExperiment.site_recordLaw]
    exact (((F i j).score θ).memLp.ae_eq ((F i j).log_gradient (h i j) hθ)).integrable
      (by norm_num)
  · rw [smoothRecords, RegularExperiment.site_recordLaw]
    exact (integral_congr_ae ((F i j).log_gradient (h i j) hθ)).symm.trans
      ((F i j).score θ).centered

theorem smoothRecords_integrable (π : CompactPrior U)
    (hi : ∀ i, Integrable (fun θ => F.info θ i) π.law) (i : ι) :
    Integrable (fun θ => ‖(F.smoothRecords h i).information θ‖) π.law := by
  apply Integrable.norm
  apply (operatorMatrix p).integrable_comp_iff.mp
  apply (hi i).congr
  filter_upwards [π.concentrated] with θ hθ
  exact congrFun (F.smoothRecords_info h hθ).symm i

variable [Fintype ι]

include h in
theorem input_smooth : F.input.Smooth :=
  RegularExperiment.independent_smooth _ (fun i =>
    RegularExperiment.independent_smooth (F i) (h i))

theorem smoothRecords_score {θ : E p} (hθ : θ ∈ U) :
    (F.input.score θ).toFun =ᵐ[Measure.pi (F.law θ)] (F.smoothRecords h).fullGradient θ := by
  have ha (i : ι) := (Measure.quasiMeasurePreserving_eval (F.law θ) i).ae_eq
    (RegularExperiment.site_score (F i) (h i) hθ)
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

variable [∀ i, StandardBorelSpace (X i)]
    {V : Type*} [MeasurableSpace V]
    (K : Kernel ((i : ι) → Dataset (X i) (n i)) V) [IsMarkovKernel K]

/-- The density, its ordinary derivative and the first equality
of the transcript score identity. No compactness, privacy or
observation-specific regularity hypothesis enters this statement. -/
theorem finite_likelihood [∀ i, Finite (X i)] :
    ∃ L : (F.smoothRecords h).Likelihood K, IsProbabilityMeasure L.ref ∧
      Measurable (fun z : E p × V => L.density z.1 z.2) ∧
      (∀ y, ContDiffOn ℝ 1 (fun t => (L.density t y : ℝ)) U) ∧
      ∀ θ ∈ U, (∀ y, DifferentiableAt ℝ (fun t => (L.density t y : ℝ)) θ) ∧ L.Projects θ := by
  obtain ⟨ν,q,hν,hm,hc,hq⟩ := F.input.finite_likelihood (F.input_smooth h) K
  let L : (F.smoothRecords h).Likelihood K :=
    { ref := ν
      density := q
      measurable := fun _ _ => hm.comp measurable_prodMk_left
      law := fun θ hθ => by rw [F.smoothRecords_law h θ]; exact (hq θ hθ).1 }
  refine ⟨L,hν,hm,hc,fun θ hθ => ⟨(hq θ hθ).2.1,?_⟩⟩
  have hs : MeasurePreserving Prod.fst (Measure.pi (F.law θ) ⊗ₘ K) (Measure.pi (F.law θ)) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  unfold RecordSample.Likelihood.Projects
  rw [F.smoothRecords_law h θ]
  exact (hq θ hθ).2.2.trans (condExp_congr_ae
    (hs.quasiMeasurePreserving.ae_eq (F.smoothRecords_score h hθ)))

omit [∀ i, StandardBorelSpace (X i)] in
theorem input_enveloped (he : F.Enveloped) : F.input.Enveloped :=
  RegularExperiment.independent_enveloped _ fun i =>
    RegularExperiment.independent_enveloped _ (he i)

/-- The same transcript density works at all parameters, with
heterogeneous data laws, record counts and supports. -/
theorem enveloped_likelihood (he : F.Enveloped) :
    ∃ L : (F.smoothRecords (F.enveloped_smooth he)).Likelihood K, IsProbabilityMeasure L.ref ∧
      Measurable (fun z : E p × V => L.density z.1 z.2) ∧
      HasC1Envelope L.ref (fun t y => (L.density t y : ℝ)) ∧ ∀ θ ∈ U, L.Projects θ := by
  let h := F.enveloped_smooth he
  obtain ⟨ν,q,hν,hm,hc,hq⟩ := RegularExperiment.enveloped_density (F.input_enveloped he) K
  let L : (F.smoothRecords h).Likelihood K :=
    { ref := ν
      density := q
      measurable := fun _ _ => hm.comp measurable_prodMk_left
      law := fun θ hθ => by rw [F.smoothRecords_law h θ]; exact (hq θ hθ).1 }
  refine ⟨L,hν,hm,hc,fun θ hθ => ?_⟩
  have hs : MeasurePreserving Prod.fst (Measure.pi (F.law θ) ⊗ₘ K) (Measure.pi (F.law θ)) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  unfold RecordSample.Likelihood.Projects
  rw [F.smoothRecords_law h θ]
  exact (hq θ hθ).2.trans (condExp_congr_ae
    (hs.quasiMeasurePreserving.ae_eq (F.smoothRecords_score h hθ)))

variable {K} {ρ : ι → ℝ} {θ : E p}

/-- III.3 in the application model. Both raw and transcript information
are computed with the corresponding likelihoods, without replacing
the record spaces or conditioning on unobserved data. -/
theorem likelihood_contraction (L : (F.smoothRecords h).Likelihood K)
    (hθ : θ ∈ U) (hp : L.Projects θ) (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ) :
    L.information θ = ∑ i, (F.smoothRecords h).contribution K θ i ∧
    ∀ i, let A := (F.smoothRecords h).contribution K θ i
         A.PosSemidef ∧ (F.info θ i - A).PosSemidef ∧
           Matrix.trace (rangeInverse (F.info_posSemidef θ i).isHermitian * A) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  have hf := F.smoothRecords_finite h
  have hr := F.smoothRecords_regular h hθ
  obtain ⟨hI,ha⟩ := L.matrix_contraction hf hr hp hρ hK
  refine ⟨hI,fun i => ?_⟩
  have hj := congrFun (F.smoothRecords_info h hθ) i
  have hinv := rangeInverse_congr ((F.smoothRecords h).info_posSemidef hf hr i).isHermitian
    (F.info_posSemidef θ i).isHermitian hj
  dsimp only
  rw [← hinv, ← hj]
  exact ha i

/-- The equivalent range-restricted allocation in III.3, retaining
each contribution with its original site label. -/
theorem likelihood_allocation (L : (F.smoothRecords h).Likelihood K)
    (hθ : θ ∈ U) (hp : L.Projects θ) (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ) :
    ∃ B : ι → Matrix (Fin p) (Fin p) ℝ, L.information θ =
        ∑ i, CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
      ∀ i, (F.smoothRecords h).contribution K θ i =
        CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
        (B i).PosSemidef ∧ (informationProjection (F.info_posSemidef θ i) - B i).PosSemidef ∧
        Matrix.trace (B i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  obtain ⟨he,ha⟩ := F.likelihood_contraction h L hθ hp hρ hK
  let B := fun i => informationAllocation (F.info_posSemidef θ i)
    ((F.smoothRecords h).contribution K θ i)
  have hb (i) := informationAllocation_spec (F.info_posSemidef θ i) (ha i).1 (ha i).2.1
  refine ⟨B, he.trans (Finset.sum_congr rfl fun i _ => (hb i).2.2.1.symm), fun i => ?_⟩
  exact ⟨(hb i).2.2.1.symm, (hb i).1, (hb i).2.1, (hb i).2.2.2.trans_le (ha i).2.2⟩

theorem likelihood_trace (L : (F.smoothRecords h).Likelihood K)
    (hθ : θ ∈ U) (hp : L.Projects θ) (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ) :
    Matrix.trace (L.information θ) ≤ heterogeneousTraceBudget n ρ (F.info θ) := by
  rw [← F.smoothRecords_info h hθ]
  exact L.heterogeneous_trace (F.smoothRecords_finite h)
    (F.smoothRecords_regular h hθ) hp hρ hK

theorem likelihood_integrable [MeasurableSpace.CountablyGenerated V]
    (L : (F.smoothRecords h).Likelihood K) (hp : ∀ θ ∈ U, L.Projects θ)
    (π : CompactPrior U) (hi : ∀ i, Integrable (fun θ => F.info θ i) π.law) :
    Integrable L.information π.law :=
  L.integrable_information (F.smoothRecords_finite h) π (F.smoothRecords_integrable h π hi)
    (π.concentrated.mono hp)

end FederatedSample
end FormalDP
end
