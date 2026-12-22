import FormalDP.Papers.FederatedVanTrees.Domination.DominatedObservation

/-!
# The matrix van Trees inequality with the actual transcript score

Theorem B.1 in the original dominated model, for an arbitrary observation
kernel. Its total information is calculated from the supplied score
on the observation space. The projection identity is needed only for
almost every parameter under the prior. No privacy hypothesis enters.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace DominatedSample
variable {p d : ℕ} {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {Θ : Set (E p)} (F : DominatedSample Θ X n) (π : CompactPrior Θ)
    {W : Type*} [MeasurableSpace W]
    (K : Kernel ((i : ι) → Dataset (X i) (n i)) W) [IsMarkovKernel K]
    [MeasurableSpace.CountableOrCountablyGenerated (E p) W]
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)
    {u : E p → W → E p} (hu : ∀ᵐ θ ∂π.law, F.HasProjection K θ (u θ))
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ) (f : W → E d) (hf : Measurable f)
include hi hu hψ hf

/-- B.1 for the ordinary matrix of second moments. -/
theorem transcript_matrix
    (hrisk : (∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2)
      ∂(Measure.pi (F.law θ)).bind K ∂π.law) ≠ ∞) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let V := Matrix.of fun i j => ∫ θ, ∫ y,
      (f y - ψ θ) i * (f y - ψ θ) j ∂(Measure.pi (F.law θ)).bind K ∂π.law
    (V - D * (π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law)⁻¹ * Dᵀ).PosSemidef := by
  intro D V
  have he : V = Matrix.of fun i j => ∫ θ, ∫ y,
      (f y - ψ θ) i * (f y - ψ θ) j ∂(Measure.pi ((F.model π).law θ)).bind K ∂π.law := by
    ext i j
    apply integral_congr_ae
    filter_upwards [π.ae_interior] with θ hθ
    rw [F.model_law π (interior_subset hθ)]
  rw [← F.model_average K π hi hu, he]
  apply (F.model π).observed_matrix π K (F.model_integrable π hi) ψ hψ f hf
  rwa [F.model_risk π K (fun θ y => ENNReal.ofReal (‖f y - ψ θ‖^2))]

/-- Every contrast has an extended nonnegative risk, including when
the whole estimator does not have a second moment. -/
theorem transcript_contrast {r : ℕ} (R : E d →L[ℝ] E r) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let L := rectangularOperatorMatrix R
    ENNReal.ofReal (Matrix.trace
      (L * (D * (π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law)⁻¹ * Dᵀ) * Lᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖R (f y - ψ θ)‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro D L
  rw [← F.model_average K π hi hu, ← F.model_risk π K (fun θ y => ENNReal.ofReal (‖R (f y - ψ θ)‖^2))]
  exact (F.model π).observed_contrast π K (F.model_integrable π hi) ψ hψ f hf R

theorem transcript_trace :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (Matrix.trace (D * (π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law)⁻¹ * Dᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro D
  rw [← F.model_average K π hi hu, ← F.model_risk π K (fun θ y => ENNReal.ofReal (‖f y - ψ θ‖^2))]
  exact (F.model π).observed_trace π K (F.model_integrable π hi) ψ hψ f hf

omit hψ hf in
/-- The identity target in B.1. -/
theorem transcript_identity (g : W → E p) (hg : Measurable g) :
    ENNReal.ofReal (Matrix.trace (π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law)⁻¹) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖g y - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  rw [← F.model_average K π hi hu, ← F.model_risk π K (fun θ y => ENNReal.ofReal (‖g y - θ‖^2))]
  exact (F.model π).observed_identity π K (F.model_integrable π hi) g hg

end DominatedSample
end FormalDP
end
