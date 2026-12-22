import FormalDP.Papers.FederatedVanTrees.Likelihood.SmoothSample

/-!
# Assumption 1 for the application experiments

The prior supplies the domain and prior conditions. Here the local
identities, test derivatives, information integrability, actual output
density and both score identities hold together for the same data laws.
No condition on the values of the record scores outside the parameter
set is needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
variable {p : ℕ} {ι : Type*} {n : ι → ℕ} {U : Set (E p)}
    {V : Type*} [MeasurableSpace V]

namespace RecordSample
variable {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    [Fintype ι] (F : RecordSample U D) (π : CompactPrior U)
    (K : Kernel (RecordData D) V)

/-- Joint versions of the site scores on the entire parameter set.
Exceptional data may depend on the parameter. -/
def JointScores : Prop :=
  ∀ i, ∃ s : U → (∀ j, D i j) → E p, Measurable (Function.uncurry s) ∧
    ∀ θ : U, s θ =ᵐ[F.law θ i] (F i).gradientSum θ

/-- A sufficient form of `ass:van-trees-regularity`. The output
version is the same at all parameters, including boundary points.
The prior and record types already contain the raw density conditions.
All three score assertions refer to the unmodified sampling measures. -/
structure Regularity : Prop where
  joint : F.JointScores
  finite : F.HasFiniteInformation
  regular : ∀ θ ∈ U, F.RegularAt θ
  tests : ∀ θ ∈ U, F.RecordTestsAt θ
  integrable : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law
  observed : ∃ L : F.Likelihood K, IsProbabilityMeasure L.ref ∧
    Measurable (fun z : E p × V => L.density z.1 z.2) ∧
    (∀ y, ContDiffOn ℝ 1 (fun t => (L.density t y : ℝ)) U) ∧
    ∀ θ ∈ U, (∀ y, DifferentiableAt ℝ (fun t => (L.density t y : ℝ)) θ) ∧ L.Projects θ ∧
      let R := Measure.pi (F.law θ) ⊗ₘ K
      L.information θ = operatorMatrix p (scoreInformation R
        (R[F.fullGradient θ ∘ Prod.fst | MeasurableSpace.comap Prod.snd
          ‹MeasurableSpace V›]))

variable {F π K} [∀ i j, StandardBorelSpace (D i j)] [IsMarkovKernel K]
    [MeasurableSpace.CountablyGenerated V] {ρ : ι → ℝ}

/-- The actual Fisher decomposition at all parameters, the integrated
allocation, and the risk bound for every functional use the same
transcript density. The optimized value is the exact dual value. -/
theorem Regularity.contraction (h : F.Regularity π K)
    (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ) :
    let B₀ := F.allocation K h.finite π
    IsAllocationOn U F.info n ρ B₀ ∧
    ∃ L : F.Likelihood K, (∀ θ, ∀ hθ : θ ∈ U, L.Differentiable θ ∧ L.Projects θ ∧
      L.information θ = ∑ i, F.contribution K θ i ∧
      ∀ i, let A := F.contribution K θ i
           A.PosSemidef ∧ (F.info θ i - A).PosSemidef ∧
             Matrix.trace (rangeInverse (F.info_posSemidef h.finite
               (h.regular θ hθ) i).isHermitian * A) ≤
               (Real.exp (2 * ρ i) - 1) * (n i : ℝ)) ∧
    Integrable L.information π.law ∧
    F.total π B₀ = π.information + ∫ θ, L.information θ ∂π.law ∧
    ∀ (d : ℕ) (ψ : E p → E d), ContDiffOn ℝ 1 ψ U → ∀ f : V → E d, Measurable f →
      let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
      let R := ⨅ B, ⨅ _ : IsAllocationOn U F.info n ρ B, ENNReal.ofReal (F.loss π D B)
      R = ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin d) ℝ, F.dual π ρ D Y) ∧
      R ≤ ENNReal.ofReal (F.loss π D B₀) ∧
      ENNReal.ofReal (F.loss π D B₀) ≤
        ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  classical
  intro B₀
  obtain ⟨L,_,_,_,hl⟩ := h.observed
  have hp := π.concentrated.mono (fun θ hθ => (hl θ hθ).2.1)
  obtain ⟨hb,he⟩ := L.allocation h.finite π h.integrable hp hρ hK
  refine ⟨hb,L,fun θ hθ => ⟨Filter.Eventually.of_forall (hl θ hθ).1, (hl θ hθ).2.1,
    L.matrix_contraction h.finite (h.regular θ hθ) (hl θ hθ).2.1 hρ hK⟩,
    L.integrable_information h.finite π h.integrable hp,he,fun d ψ hψ f hf => ?_⟩
  intro D R
  refine ⟨F.functional_dual h.finite π h.integrable hρ D,
    iInf_le_of_le B₀ (iInf_le _ hb), ?_⟩
  unfold loss
  rw [show F.total π B₀ = _ from he]
  exact L.vanTrees_trace h.finite π h.integrable hp ψ hψ f hf

end RecordSample

namespace FederatedSample
variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (F : FederatedSample U X n)
    (h : F.Smooth)

/-- The score version comes directly from the raw product experiment.
This does not require the test-derivative or transcript hypotheses. -/
theorem smoothRecords_joint : (F.smoothRecords h).JointScores := by
  intro i
  let G := RegularExperiment.independent (F i)
  refine ⟨fun θ => (G.score θ).toFun,
    G.measurable_score.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd),
    fun θ => ?_⟩
  change _ =ᵐ[(RegularExperiment.site (F i) (h i)).law θ] _
  rw [RegularExperiment.site_law]
  exact RegularExperiment.site_score (F i) (h i) θ.property

theorem smoothRecords_tests {θ} (hθ : θ ∈ U)
    (ht : ∀ i j, HasTestScoreAt (F i j).law θ ((F i j).score θ)) :
    (F.smoothRecords h).RecordTestsAt θ := by
  intro i j f hf C hC a
  simp only [smoothRecords, RegularExperiment.site_recordLaw]
  have hi := ht i j f hf C hC a
  have he : (∫ x, f x * ⟪((F i j).score θ).toFun x,a⟫ ∂(F i j).law θ) =
      ∫ x, f x * ⟪(RegularExperiment.site (F i) (h i)).recordGradient θ j x,a⟫
        ∂(F i j).law θ := by
    refine integral_congr_ae ?_
    filter_upwards [(F i j).log_gradient (h i j) hθ] with x hx
    rw [hx]
    rfl
  rw [← he]
  exact hi

variable [Fintype ι] [∀ i, StandardBorelSpace (X i)] (π : CompactPrior U)
    (hi : ∀ i, Integrable (fun θ => F.info θ i) π.law)
    (K : Kernel ((i : ι) → Dataset (X i) (n i)) V) [IsMarkovKernel K]

include hi

theorem finite_regularity [∀ i, Finite (X i)] :
    (F.smoothRecords h).Regularity π K := by
  obtain ⟨L,hν,hm,hc,hl⟩ := F.finite_likelihood h K
  refine ⟨F.smoothRecords_joint h, F.smoothRecords_finite h, fun _ => F.smoothRecords_regular h,fun _ hθ =>
    F.smoothRecords_tests h hθ (fun _ _ => RegularExperiment.finite_testScore hθ),
    F.smoothRecords_integrable h π hi, L,hν,hm,hc,fun θ hθ => ?_⟩
  exact ⟨(hl θ hθ).1,(hl θ hθ).2,
    L.information_eq (F.smoothRecords_finite h) (F.smoothRecords_regular h hθ) (hl θ hθ).2⟩

theorem enveloped_regularity (he : F.Enveloped) :
    (F.smoothRecords (F.enveloped_smooth he)).Regularity π K := by
  let h := F.enveloped_smooth he
  obtain ⟨L,hν,hm,hc,hl⟩ := F.enveloped_likelihood K he
  refine ⟨F.smoothRecords_joint h, F.smoothRecords_finite h, fun _ => F.smoothRecords_regular h,fun _ hθ =>
    F.smoothRecords_tests h hθ (fun i j => (he i j).testScore hθ),
    F.smoothRecords_integrable h π hi, L,hν,hm,fun y => (hc.smooth y).contDiffOn,
    fun θ hθ => ?_⟩
  exact ⟨fun y => (hc.smooth y).differentiable one_ne_zero θ,hl θ hθ,
    L.information_eq (F.smoothRecords_finite h) (F.smoothRecords_regular h hθ) (hl θ hθ)⟩

end FederatedSample
end FormalDP
end
