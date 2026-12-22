import FormalDP.Statistics.DensityModels.ObservationDensity
import FormalDP.PrivateStatistics.RecordDomination
import FormalDP.Papers.FederatedVanTrees.Records.RecordObservation

/-!
# Actual full-data and transcript likelihoods for Assumption 1

All parameter laws on the domain, including the boundary, are
preserved. The score identities hold in the interior for likelihoods
constructed here. A supplied score identity can also be used at
individual boundary points without a separate measurability premise.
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

theorem data_probability {θ} (hθ : θ ∈ Θ) : IsProbabilityMeasure (Measure.pi (F.law θ)) := by
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hθ
  infer_instance

/-- The marginal law at every actual record, including at the boundary of the domain. -/
theorem record_marginal {θ} (hθ : θ ∈ Θ) (i : ι) (j : Fin (n i)) :
    MeasurePreserving (fun x : RecordData D => x i j)
      (Measure.pi (F.law θ)) ((F i).recordLaw θ j) := by
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hθ
  letI : ∀ j, IsProbabilityMeasure ((F i).recordLaw θ j) :=
    fun j => (F i).probability j θ hθ
  exact (measurePreserving_eval ((F i).recordLaw θ) j).comp (measurePreserving_eval (F.law θ) i)

/-- Equation (6), `eq:heterogeneous-independent-client-model`. The client-major
sample has the single product law over all pairs of client and local index. -/
theorem record_product {θ} (hθ : θ ∈ Θ) :
    (Measure.pi (F.law θ)).map (fun (x : RecordData D) (a : (i : ι) × Fin (n i)) => x a.1 a.2) =
      Measure.pi (fun a : (i : ι) × Fin (n i) => (F a.1).recordLaw θ a.2) := by
  letI : ∀ i j, IsProbabilityMeasure ((F i).recordLaw θ j) :=
    fun i j => (F i).probability j θ hθ
  have h := Measure.infinitePi_map_piCurry_symm (fun i => (F i).recordLaw θ)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

/-- Joint independence across and within clients, allowing heterogeneous and empty samples. -/
theorem record_independent {θ} (hθ : θ ∈ Θ) :
    iIndepFun (fun (a : (i : ι) × Fin (n i)) (x : RecordData D) => x a.1 a.2)
      (Measure.pi (F.law θ)) := by
  letI := F.data_probability hθ
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun a => (F.record_marginal hθ a.1 a.2).measurable.aemeasurable)).2
  rw [F.record_product hθ]
  exact congrArg Measure.pi (funext fun a => (F.record_marginal hθ a.1 a.2).map_eq.symm)

/-- Only the integrability of each record score is needed here. -/
theorem fullGradient_integrable {θ} (hθ : θ ∈ Θ)
    (hi : ∀ i j, Integrable ((F i).recordGradient θ j) ((F i).recordLaw θ j)) :
    Integrable (F.fullGradient θ) (Measure.pi (F.law θ)) := by
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hθ
  unfold fullGradient
  apply integrable_finsetSum
  intro i _
  suffices hh : Integrable ((F i).gradientSum θ) (F.law θ i) from
    (measurePreserving_eval (F.law θ) i).integrable_comp_of_integrable hh
  letI : ∀ j, IsProbabilityMeasure ((F i).recordLaw θ j) :=
    fun j => (F i).probability j θ hθ
  unfold DominatedSite.gradientSum
  apply integrable_finsetSum
  intro j _
  exact (measurePreserving_eval ((F i).recordLaw θ) j).integrable_comp_of_integrable (hi i j)

variable (hΘ : MeasurableSet Θ) (hne : Θ.Nonempty)

/-- A single probability measure on the actual product data space. -/
def samplingDensity : SamplingDensity Θ (fun θ => Measure.pi (F.law θ)) F.fullGradient :=
  SamplingDensity.pi F.law (fun i => (F i).gradientSum)
    (fun i => (F i).samplingDensity hΘ hne) (fun _ hθ => F.probability hθ)

theorem data_log_gradient {θ} (hθ : θ ∈ interior Θ) :
    ∀ᵐ x ∂Measure.pi (F.law θ), HasGradientAt
      (fun t => Real.log ((F.samplingDensity hΘ hne).density t x : ℝ)) (F.fullGradient θ x) θ :=
  (F.samplingDensity hΘ hne).log_gradient hθ

def dataKernel : Kernel Θ (RecordData D) :=
  ⟨fun θ => Measure.pi (F.law θ), (F.samplingDensity hΘ hne).measurable_law⟩

instance : IsMarkovKernel (F.dataKernel hΘ hne) := ⟨fun θ => F.data_probability θ.property⟩

include hΘ in
/-- Even when the input supports change, one may take the output
at any fixed parameter as reference and choose a positive version. -/
theorem private_density [MeasurableSpace.CountablyGenerated V] (hp : IsRecordPrivate K ρ)
    (θ₀ : Θ) : ∃ q : Θ → V → ℝ≥0, Measurable (fun z : Θ × V => q z.1 z.2) ∧
      (∀ θ y, 0 < q θ y) ∧ ∀ θ : Θ,
      ((Measure.pi (F.law θ₀)).bind K).withDensity (fun y => (q θ y : ℝ≥0∞)) =
        (Measure.pi (F.law θ)).bind K := by
  letI := F.data_probability θ₀.property
  exact hp.positive_density (F.dataKernel hΘ ⟨θ₀,θ₀.property⟩) (Measure.pi (F.law θ₀))

variable [∀ i j, StandardBorelSpace (D i j)]

/-- The joint equality alone implies marginal measurability for
any supplied log likelihood gradient in Assumption 1(vii). -/
theorem hasProjection_iff {θ} (hθ : θ ∈ Θ) (t : V → E p) :
    F.HasProjection K θ t ↔
      let R := Measure.pi (F.law θ) ⊗ₘ K
      t ∘ Prod.snd =ᵐ[R] R[F.fullGradient θ ∘ Prod.fst | MeasurableSpace.comap Prod.snd
        ‹MeasurableSpace V›] := by
  letI := F.data_probability hθ
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (Measure.pi (F.law θ))
  exact ⟨fun ha => ha.2, fun ha =>
    ⟨(integrable_of_condExp_eq _ K ha).aestronglyMeasurable.aemeasurable,ha⟩⟩

theorem hasProjection_iff_posterior {θ} (hr : F.RegularAt θ) (t : V → E p) :
    letI := F.data_probability hr.mem
    letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (Measure.pi (F.law θ))
    F.HasProjection K θ t ↔ t =ᵐ[(Measure.pi (F.law θ)).bind K]
      fun y => ∫ x, F.fullGradient θ x ∂(K†(Measure.pi (F.law θ))) y := by
  letI := F.data_probability hr.mem
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (Measure.pi (F.law θ))
  exact (F.hasProjection_iff K hr.mem t).trans
    (eq_posterior_iff _ K (F.fullGradient_integrable hr.mem hr.integrable) t).symm

/-- The conditional-density version uses a fixed input reference.
It applies without privacy and does not require common input support. -/
def outputDensity : E p → V → ℝ≥0 :=
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (F.samplingDensity hΘ hne).ref
  (F.samplingDensity hΘ hne).outputDensity K

def logOutputScore (θ : E p) (y : V) :=
  gradient (fun t => Real.log (F.outputDensity K hΘ hne t y : ℝ)) θ

theorem measurable_density :
    Measurable (fun z : E p × V => F.outputDensity K hΘ hne z.1 z.2) := by
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (F.samplingDensity hΘ hne).ref
  exact (F.samplingDensity hΘ hne).measurable_outputDensity K

theorem output_law {θ : E p} (hθ : θ ∈ Θ) :
    ((F.samplingDensity hΘ hne).ref.bind K).withDensity
      (fun y => (F.outputDensity K hΘ hne θ y : ℝ≥0∞)) = (Measure.pi (F.law θ)).bind K := by
  letI := F.data_probability hθ
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (F.samplingDensity hΘ hne).ref
  exact (F.samplingDensity hΘ hne).output_law K hθ

def OutputInterchange (θ : E p) : Prop :=
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (F.samplingDensity hΘ hne).ref
  (F.samplingDensity hΘ hne).OutputInterchange K θ

omit [∀ i j, StandardBorelSpace (D i j)] in
theorem gradient_integrable {θ} (hr : F.RegularAt θ) :
    Integrable (F.fullGradient θ) (Measure.pi (F.law θ)) :=
  F.fullGradient_integrable hr.mem hr.integrable

theorem outputInterchange_of_dominated {θ} (hθ : θ ∈ interior Θ)
    (hd : (F.samplingDensity hΘ hne).DominatedAt θ) : F.OutputInterchange K hΘ hne θ := by
  letI := F.data_probability (interior_subset hθ)
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (F.samplingDensity hΘ hne).ref
  exact (F.samplingDensity hΘ hne).outputInterchange_of_dominated K hθ hd

/-- Derive the projection identity for the actual output log gradient.
No posterior independence or sample privacy is required. -/
theorem likelihood_projection {θ} (hθ : θ ∈ interior Θ)
    (hi : Integrable (F.fullGradient θ) (Measure.pi (F.law θ))) (hd : F.OutputInterchange K hΘ hne θ) :
    F.HasProjection K θ (F.logOutputScore K hΘ hne θ) := by
  letI := F.data_probability (interior_subset hθ)
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (F.samplingDensity hΘ hne).ref
  exact (F.hasProjection_iff K (interior_subset hθ) _).mpr
    ((F.samplingDensity hΘ hne).log_output_projection K hθ hi hd)

theorem likelihood_projection_of_dominated (h : F.HasFiniteInformation) {θ} (hθ : θ ∈ interior Θ)
    (hd : (F.samplingDensity hΘ hne).DominatedAt θ) :
    F.HasProjection K θ (F.logOutputScore K hΘ hne θ) :=
  F.likelihood_projection K hΘ hne hθ (F.gradient_integrable (F.regularAt_of_interior h hΘ hθ))
    (F.outputInterchange_of_dominated K hΘ hne hθ hd)

end RecordSample
end FormalDP
end
