import FormalDP.Probability.IndependentRecords
import FormalDP.Papers.FederatedVanTrees.Information.Heterogeneous
import FormalDP.LinearAlgebra.MeasurableAllocation
import FormalDP.Statistics.Scores.ProjectedField
import FormalDP.Statistics.VanTrees.Moments

/-! Parameter dependence of the actual information allocations in
`thm:matrix-fed-dp-vantrees` for kernels of independent records. -/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
namespace FederatedProtocol
variable {Θ ι : Type*} [MeasurableSpace Θ] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {p : ℕ}
    (μ : (i : ι) → Fin (n i) → Kernel Θ (X i)) [∀ i j, IsMarkovKernel (μ i j)]
    (s : ∀ θ i j, Score (μ i j θ) p)
    (hs : ∀ i j, Measurable (fun z : Θ × X i => (s z.1 i j).toFun z.2))

local notation "laws" => (fun θ i j => μ i j θ)
local notation "sites" => (fun θ i => Measure.pi (laws θ i))
include hs

/-- Raw Fisher matrices of independent clients are measurable in the
parameter if the individual scores are jointly measurable. -/
theorem clientFisher_stronglyMeasurable (i : ι) :
    StronglyMeasurable (fun θ => clientFisher (laws θ) (s θ) i) := by
  let L : Kernel Θ (Dataset (X i) (n i)) :=
    ⟨fun θ => sites θ i, measurable_pi_probability (fun θ => laws θ i)
      (fun j => (μ i j).measurable)⟩
  letI : IsMarkovKernel L := ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (sites θ i))⟩
  have hm : Measurable (fun z : Θ × Dataset (X i) (n i) =>
      (independentScore (laws z.1 i) (s z.1 i)).toFun z.2) :=
    Finset.measurable_fun_sum
      (f := fun j (z : Θ × Dataset (X i) (n i)) => (s z.1 i j).toFun (z.2 j))
      Finset.univ fun j _ =>
      (hs i j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  exact (operatorMatrix p).continuous.comp_stronglyMeasurable
    (fisherInformation_stronglyMeasurable L (fun θ => independentScore (laws θ i) (s θ i)) hm)

variable [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
    {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]
    [MeasurableSpace.CountableOrCountablyGenerated Θ (PublicSeed × (ℕ → ι × Message))]
    (P : FederatedProtocol PublicSeed PrivateSeed X Message n)

/-- Measurability of the actual contribution A of a client, derived from
the product sampling kernel and the measurable raw record scores. -/
theorem projectedClientFisher_stronglyMeasurable (i : ι) :
    StronglyMeasurable (fun θ => P.projectedClientFisher (laws θ) (s θ) i) := by
  let D := (j : ι) → Dataset (X j) (n j)
  let L : Kernel Θ D := ⟨fun θ => Measure.pi (sites θ),
    measurable_pi_probability sites (fun j =>
      measurable_pi_probability (fun θ => laws θ j) (fun k => (μ j k).measurable))⟩
  letI : IsMarkovKernel L :=
    ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (Measure.pi (sites θ)))⟩
  let R (θ : Θ) := (Measure.pi (sites θ)).prod P.seedLaw
  have hR : Measurable R := by
    have h := (L ×ₖ Kernel.const Θ P.seedLaw).measurable
    simpa only [show ⇑(L ×ₖ Kernel.const Θ P.seedLaw) = R from
      funext (fun θ => Kernel.prod_apply _ _ θ)] using h
  let S θ := independentScore (laws θ i) (s θ i)
  let f θ := (P.siteInputScore (sites θ) i (S θ)).toFun
  have hf : Measurable (Function.uncurry f) :=
    Finset.measurable_fun_sum
      (f := fun j (z : Θ × ExperimentSpace PublicSeed PrivateSeed X n) =>
        (s z.1 i j).toFun (z.2.1 i j)) Finset.univ fun j _ =>
      (hs i j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))
  have h2 (θ : Θ) : MemLp (f θ) 2 (R θ) := (P.siteInputScore (sites θ) i (S θ)).memLp
  have h := secondMoment_condExp_stronglyMeasurable R hR P.measurable_fullTranscript f hf h2
  convert! h using 1
  funext θ
  exact congrArg (operatorMatrix p) (P.projected_site_information (sites θ) i (S θ)).symm

/-- Parameter measurability of the protocol's canonical B in III.4. No
constant-rank assumption or jointly measurable choice of eigenvectors is used. -/
theorem clientAllocation_stronglyMeasurable (i : ι) :
    StronglyMeasurable (fun θ => P.clientAllocation (laws θ) (s θ) i) :=
  informationAllocation_stronglyMeasurable
    (fun θ => clientFisher_posSemidef (laws θ) (s θ) i)
    (clientFisher_stronglyMeasurable μ s hs i) (P.projectedClientFisher_stronglyMeasurable μ s hs i)

end FederatedProtocol
end FormalDP
end
