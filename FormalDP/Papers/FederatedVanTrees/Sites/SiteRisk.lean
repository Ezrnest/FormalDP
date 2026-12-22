import FormalDP.Papers.FederatedVanTrees.Sites.SiteObservation
import FormalDP.Papers.FederatedVanTrees.Sites.SiteAllocation
import FormalDP.Papers.FederatedVanTrees.Domination.DominatedRisk
import FormalDP.Papers.FederatedVanTrees.Domination.DominatedRealization

/-!
# Federated van Trees with raw site information

The inputs are the second moments of the original site scores and the
integrability of their operator norms. The risk, allocation constraints
and target derivatives all refer to the original parameter domain.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace SiteSample

variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : SiteSample Θ X n)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ

variable [Fintype ι] {V : Type*} [MeasurableSpace V]
    (K : Kernel (∀ i, Dataset (X i) (n i)) V) [IsMarkovKernel K]
variable [MeasurableSpace.CountablyGenerated V] (h : F.HasFiniteInformation)
    (π : CompactPrior Θ) (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
    {u : E p → V → E p} (hu : ∀ᵐ θ ∂π.law, F.HasProjection K θ (u θ))

include h hi hu in
/-- B.1 on the actual output score. This result does not require privacy. -/
theorem transcript_matrix (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f)
    (hrisk : (∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2)
      ∂(Measure.pi (F.law θ)).bind K ∂π.law) ≠ ∞) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let R := Matrix.of fun i j => ∫ θ, ∫ y,
      (f y - ψ θ) i * (f y - ψ θ) j ∂(Measure.pi (F.law θ)).bind K ∂π.law
    (R - D * (π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law)⁻¹ * Dᵀ).PosSemidef :=
  (F.records h).transcript_matrix π K (F.records_integrable h π hi) (u := u) hu ψ hψ f hf hrisk

variable [DecidableEq ι] (hρ : ∀ i, 0 ≤ ρ i) (hK : IsPrivateTranscript K ρ)

/-- The allocation of the protocol, set to zero outside the interior. -/
def allocation := Transcript.dominatedAllocation K π (F.records h)

include h hρ hK

omit [MeasurableSpace.CountablyGenerated V] in
theorem allocation_site {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    let J := F.info θ i
    F.contribution K θ i = CFC.sqrt J * F.allocation K h π θ i * CFC.sqrt J := by
  intro J
  unfold J
  rw [← F.info_interior h π hθ]
  exact hK.dominatedAllocation_site π hρ (F.records h) hθ i

include hi

theorem allocation_feasible :
    IsAllocationOn Θ F.info n ρ (F.allocation K h π) := by
  let D := F.problem h π hi hρ
  let M := (F.records h).model π
  have ha := (hK.scoreAllocation_spec π.density π.smooth π.energy hρ (M.scores π.nonempty)
    (M.scores_integrable π ((F.records h).model_integrable π (F.records_integrable h π hi)))).1
  exact D.domain_of_feasible isOpen_interior.measurableSet
    (fun _ hx => F.problem_information h π hi hρ hx) ha

include hu in
/-- The selected feasible point gives the actual integrated information. -/
theorem allocation_total :
    F.total π (F.allocation K h π) =
      π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law := by
  rw [← F.records_total h π]
  exact hK.dominatedAllocation_total π hρ (F.records h) (F.records_integrable h π hi)
    (u := u) hu

/-- B.1 in the actual protocol allocation. The jointly measurable
projection is constructed internally. -/
theorem allocation_matrix (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f)
    (hrisk : (∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2)
      ∂(Measure.pi (F.law θ)).bind K ∂π.law) ≠ ∞) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let R := Matrix.of fun i j => ∫ θ, ∫ y,
      (f y - ψ θ) i * (f y - ψ θ) j ∂(Measure.pi (F.law θ)).bind K ∂π.law
    (R - L * (F.total π (F.allocation K h π))⁻¹ * Lᵀ).PosSemidef := by
  obtain ⟨t, _, ht, _⟩ := F.exists_integrable_projection K h π hi
  rw [F.allocation_total K h π hi (u := t) ht hρ hK]
  exact F.transcript_matrix K h π hi (u := t) ht ψ hψ f hf hrisk

/-- Linear contrasts still apply when the full squared error is infinite. -/
theorem allocation_contrast (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) {r : ℕ} (R : E d →L[ℝ] E r) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let A := rectangularOperatorMatrix R
    ENNReal.ofReal (Matrix.trace
      (A * (L * (F.total π (F.allocation K h π))⁻¹ * Lᵀ) * Aᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖R (f y - ψ θ)‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  obtain ⟨t, _, ht, _⟩ := F.exists_integrable_projection K h π hi
  rw [F.allocation_total K h π hi (u := t) ht hρ hK]
  exact (F.records h).transcript_contrast π K (F.records_integrable h π hi)
    (u := t) ht ψ hψ f hf R

theorem allocation_risk (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (F.loss π L (F.allocation K h π)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro L
  obtain ⟨t, _, ht, _⟩ := F.exists_integrable_projection K h π hi
  rw [loss, F.allocation_total K h π hi (u := t) ht hρ hK]
  exact (F.records h).transcript_trace π K (F.records_integrable h π hi)
    (u := t) ht ψ hψ f hf

theorem allocation_identity (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal (Matrix.trace (F.total π (F.allocation K h π))⁻¹) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  obtain ⟨t, _, ht, _⟩ := F.exists_integrable_projection K h π hi
  rw [F.allocation_total K h π hi (u := t) ht hρ hK]
  exact (F.records h).transcript_identity π K (F.records_integrable h π hi) (u := t) ht f hf

/-- B.2 for a rectangular target. The original observation may have
arbitrary law and the risk may be infinite. -/
theorem functionalVanTrees (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro L
  exact iInf_le_of_le (F.allocation K h π) (iInf_le_of_le (F.allocation_feasible K h π hi hρ hK)
    (F.allocation_risk K h π hi hρ hK ψ hψ f hf))

/-- III.4 with the extended trace inverse and the on-domain allocation constraints. -/
theorem matrixVanTrees (f : V → E p) (hf : Measurable f) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  have hb := F.allocation_feasible K h π hi hρ hK
  refine iInf_le_of_le (F.allocation K h π) (iInf_le_of_le hb ?_)
  rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one (F.total_posDef h π hi hρ hb)]
  simpa only [finiteInverseLoss, Matrix.one_mul, Matrix.mul_one] using
    F.allocation_identity K h π hi hρ hK f hf

/-- III.5 applied to the same prior and likelihood as III.4. -/
theorem matrixVanTrees_dual (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal (⨆ Y : Mat, F.dual π ρ 1 Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  rw [← (F.exact_matrix_dual h π hi hρ).1]
  exact F.matrixVanTrees K h π hi hρ hK f hf

theorem functionalVanTrees_dual (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin d) ℝ, F.dual π ρ L Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro L
  rw [← F.functional_dual h π hi hρ L]
  exact F.functionalVanTrees K h π hi hρ hK ψ hψ f hf

theorem functionalVanTrees_capped (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin d) ℝ,
      traceReward L π.information Y - ∫ θ, ∑ i,
        fractionalKyFan (min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂π.law) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro L
  rw [← F.functional_dual_capped h π hi hρ L]
  exact F.functionalVanTrees K h π hi hρ hK ψ hψ f hf

theorem heterogeneousVanTrees (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  have he : (∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) =
      ∫ θ, heterogeneousTraceBudget n ρ ((F.records h).info θ) ∂π.law := by
    refine integral_congr_ae ?_
    filter_upwards [π.ae_interior] with θ hθ
    rw [F.info_interior h π hθ]
  rw [he]
  exact hK.dominatedHeterogeneousVanTrees π hρ (F.records h) (F.records_integrable h π hi) f hf

/-- B.3 with a scalar estimator, original gradient and client caps. -/
theorem scalarVanTrees (ψ : E p → ℝ) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → ℝ) (hf : Measurable f) :
    let a := (∫ θ, gradient ψ θ ∂π.law)
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal ((fun i => a i) ⬝ᵥ (J⁻¹ *ᵥ fun i => a i)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ)^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro a J
  have he : J = π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • (F.records h).info θ i ∂π.law := by
    refine congrArg (π.information + ·) (integral_congr_ae ?_)
    filter_upwards [π.ae_interior] with θ hθ
    rw [F.info_interior h π hθ]
  rw [he]
  exact hK.dominatedScalarVanTrees π hρ (F.records h) (F.records_integrable h π hi) ψ hψ f hf

end SiteSample
end FormalDP
end
