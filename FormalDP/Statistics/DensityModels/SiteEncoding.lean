import FormalDP.Statistics.DensityModels.DominatedSite
import FormalDP.Probability.EncodedObservation

/-!
# Changing the sample space of each record at a site

Push each reference measure forward along an encoding and compose the
density with the decoder. This preserves the likelihood assumptions,
the actual score moments and the joint observation law on the whole
parameter set, including its boundary.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP

variable {p : ℕ}

namespace MeasurableEncoding

variable {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace V] [MeasurableEq Y] (e : MeasurableEncoding X Y)
    (μ : Measure X)

theorem finiteFisher_iff (s : X → E p) :
    FiniteFisher (μ.map e.encode) (s ∘ e.decode) ↔ FiniteFisher μ s := by
  simp only [FiniteFisher, e.embedding.integrable_map_iff, Function.comp_def, decode_encode]

theorem scoreInformation_map (s : X → E p) :
    scoreInformation (μ.map e.encode) (s ∘ e.decode) = scoreInformation μ s := by
  apply (operatorMatrix p).injective
  ext i j
  simp only [scoreInformation_apply, e.embedding.integral_map, Function.comp_apply, decode_encode]

theorem projectedInformation_map [IsProbabilityMeasure μ] (K : Kernel X V) [IsMarkovKernel K]
    (s : X → E p) :
    let R := μ ⊗ₘ K
    let T := μ.map e.encode ⊗ₘ K.comap e.decode e.measurable_decode
    scoreInformation T
      (T[s ∘ e.decode ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›]) =
      scoreInformation R
        (R[s ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›]) := by
  intro R T
  apply (operatorMatrix p).injective
  ext i j
  rw [scoreInformation_apply, scoreInformation_apply]
  exact e.conditional_integral μ K s (fun v => v i * v j)

end MeasurableEncoding

namespace DominatedSite

variable {Θ : Set (E p)} {ι : Type*} {D X : ι → Type*}
    [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableEq (X i)]
    (M : DominatedSite Θ D) (e : ∀ i, MeasurableEncoding (D i) (X i))

/-- Each reference measure and density uses the encoding of its own record. -/
def encode : DominatedSite Θ X where
  ref i := (M.ref i).map (e i).encode
  density i θ := M.density i θ ∘ (e i).decode
  measurable i θ hθ := (M.measurable i θ hθ).comp (e i).measurable_decode
  probability i θ hθ := by
    change IsProbabilityMeasure (((M.ref i).map (e i).encode).withDensity
      ((fun d => (M.density i θ d : ℝ≥0∞)) ∘ (e i).decode))
    rw [(e i).density_map]
    letI := M.probability i θ hθ
    exact (Measure.isProbabilityMeasure_map_iff (e i).measurable_encode.aemeasurable).mpr inferInstance
  smooth i := by
    rw [(e i).embedding.ae_map_iff]
    simp only [Function.comp_apply, MeasurableEncoding.decode_encode]
    exact M.smooth i
  interchange i θ hθ := by
    simp only [(e i).embedding.integral_map, Function.comp_apply, MeasurableEncoding.decode_encode]
    exact M.interchange i θ hθ

theorem encode_recordLaw (θ : E p) (i : ι) :
    (M.encode e).recordLaw θ i = (M.recordLaw θ i).map (e i).encode :=
  (e i).density_map (M.ref i) (fun d => (M.density i θ d : ℝ≥0∞))

theorem encode_recordGradient (θ : E p) (i : ι) :
    (M.encode e).recordGradient θ i = M.recordGradient θ i ∘ (e i).decode := rfl

theorem encode_integrable_iff (θ : E p) (i : ι) :
    Integrable ((M.encode e).recordGradient θ i) ((M.encode e).recordLaw θ i) ↔
      Integrable (M.recordGradient θ i) (M.recordLaw θ i) := by
  rw [M.encode_recordLaw, M.encode_recordGradient, (e i).embedding.integrable_map_iff,
    Function.comp_assoc, (e i).leftInverse.id, Function.comp_id]

theorem encode_mean (θ : E p) (i : ι) :
    (∫ y, (M.encode e).recordGradient θ i y ∂(M.encode e).recordLaw θ i) =
      ∫ y, M.recordGradient θ i y ∂M.recordLaw θ i := by
  simp only [M.encode_recordLaw, M.encode_recordGradient, (e i).embedding.integral_map,
    Function.comp_apply, MeasurableEncoding.decode_encode]

variable [Fintype ι]

theorem encode_gradientSum (θ : E p) :
    (M.encode e).gradientSum θ = M.gradientSum θ ∘ (MeasurableEncoding.pi e).decode := rfl

theorem encode_law {θ : E p} (hθ : θ ∈ Θ) :
    (M.encode e).law θ = (M.law θ).map (MeasurableEncoding.pi e).encode := by
  letI (i : ι) : IsProbabilityMeasure (M.recordLaw θ i) := M.probability i θ hθ
  unfold law
  rw [MeasurableEncoding.pi_map]
  exact congrArg Measure.pi (funext (M.encode_recordLaw e θ))

local instance : MeasurableEq (∀ i, X i) where
  measurableSet_diagonal := by
    have h : Set.diagonal (∀ i, X i) =
        ⋂ i, {z : (∀ i, X i) × (∀ i, X i) | z.1 i = z.2 i} := by
      ext z
      simp only [Set.mem_diagonal_iff, Set.mem_iInter, Set.mem_setOf, funext_iff]
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)

theorem encode_information {θ : E p} (hθ : θ ∈ Θ) :
    (M.encode e).information θ = M.information θ := by
  rw [information, M.encode_law e hθ, M.encode_gradientSum, MeasurableEncoding.scoreInformation_map]
  rfl

theorem encode_finite_iff {θ : E p} (hθ : θ ∈ Θ) :
    FiniteFisher ((M.encode e).law θ) ((M.encode e).gradientSum θ) ↔
      FiniteFisher (M.law θ) (M.gradientSum θ) := by
  rw [M.encode_law e hθ, M.encode_gradientSum, MeasurableEncoding.finiteFisher_iff]

theorem encode_hasFiniteInformation :
    (M.encode e).HasFiniteInformation ↔ M.HasFiniteInformation :=
  forall_congr' fun _ => forall_congr' fun hθ => M.encode_finite_iff e (interior_subset hθ)

end DominatedSite
end FormalDP
end
