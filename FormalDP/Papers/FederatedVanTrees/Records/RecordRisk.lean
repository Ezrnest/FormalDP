import FormalDP.Papers.FederatedVanTrees.Records.RecordAllocation
import FormalDP.Papers.FederatedVanTrees.Records.RecordDesign

/-!
# Raw federated van Trees inequalities for heterogeneous record spaces

The mechanism acts on the given data tuple. Every criterion below is
evaluated for the original estimator, raw site information, prior and
output law. The proof uses the allocation of that very transcript.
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
variable (h : F.HasFiniteInformation) (π : CompactPrior Θ)
    (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
variable [MeasurableSpace.CountablyGenerated V]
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
    (R - D * (π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law)⁻¹ * Dᵀ).PosSemidef := by
  let c := F.code (π.nonempty.mono interior_subset)
  have hc := (F.encode_finite c).mpr h
  have hic := F.encode_integrable c π hi
  have he := F.encode_risk K c π (fun θ y => ENNReal.ofReal (‖f y - ψ θ‖^2))
  have hm := (F.encode c).transcript_matrix (decoded K c) hc π hic (u := u)
    (F.encode_ae_projection K c π hu) ψ hψ f hf (he.trans_ne hrisk)
  dsimp only at hm ⊢
  rw [F.encode_average K c π u] at hm
  have hu' (i j : Fin d) := F.encode_integral K c π
    (fun θ y => (f y - ψ θ) i * (f y - ψ θ) j)
  simp only [hu'] at hm
  exact hm

include h hi hu in
theorem transcript_contrast (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) {r : ℕ} (R : E d →L[ℝ] E r) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let L := rectangularOperatorMatrix R
    ENNReal.ofReal (Matrix.trace
      (L * (D * (π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law)⁻¹ * Dᵀ) * Lᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖R (f y - ψ θ)‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro D L
  let c := F.code (π.nonempty.mono interior_subset)
  have hc := (F.encode_finite c).mpr h
  rw [← F.encode_average K c π u,
    ← F.encode_risk K c π (fun θ y => ENNReal.ofReal (‖R (f y - ψ θ)‖^2))]
  exact ((F.encode c).records hc).transcript_contrast π (decoded K c)
    ((F.encode c).records_integrable hc π (F.encode_integrable c π hi))
    (u := u) (F.encode_ae_projection K c π hu) ψ hψ f hf R

include h hi hu in
theorem transcript_trace (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (Matrix.trace (D * (π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law)⁻¹ * Dᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro D
  let c := F.code (π.nonempty.mono interior_subset)
  have hc := (F.encode_finite c).mpr h
  rw [← F.encode_average K c π u,
    ← F.encode_risk K c π (fun θ y => ENNReal.ofReal (‖f y - ψ θ‖^2))]
  exact ((F.encode c).records hc).transcript_trace π (decoded K c)
    ((F.encode c).records_integrable hc π (F.encode_integrable c π hi))
    (u := u) (F.encode_ae_projection K c π hu) ψ hψ f hf

include h hi hu in
theorem transcript_identity (g : V → E p) (hg : Measurable g) :
    ENNReal.ofReal (Matrix.trace (π.information + ∫ θ, F.transcriptInformation K θ (u θ) ∂π.law)⁻¹) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖g y - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  let c := F.code (π.nonempty.mono interior_subset)
  have hc := (F.encode_finite c).mpr h
  rw [← F.encode_average K c π u,
    ← F.encode_risk K c π (fun θ y => ENNReal.ofReal (‖g y - θ‖^2))]
  exact ((F.encode c).records hc).transcript_identity π (decoded K c)
    ((F.encode c).records_integrable hc π (F.encode_integrable c π hi))
    (u := u) (F.encode_ae_projection K c π hu) g hg

variable [DecidableEq ι] (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ)
include h hi hρ hK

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
  obtain ⟨t,_,ht,_⟩ := F.exists_integrable_projection K h π hi
  have ha := π.ae_interior.mono ht
  rw [F.allocation_total K h π hi hρ hK (s := t) ha]
  exact F.transcript_matrix K h π hi (u := t) ha ψ hψ f hf hrisk

/-- Linear contrasts still apply when the full squared error is infinite. -/
theorem allocation_contrast (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) {r : ℕ} (R : E d →L[ℝ] E r) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let A := rectangularOperatorMatrix R
    ENNReal.ofReal (Matrix.trace
      (A * (L * (F.total π (F.allocation K h π))⁻¹ * Lᵀ) * Aᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖R (f y - ψ θ)‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro L A
  obtain ⟨t,_,ht,_⟩ := F.exists_integrable_projection K h π hi
  have ha := π.ae_interior.mono ht
  rw [F.allocation_total K h π hi hρ hK (s := t) ha]
  exact F.transcript_contrast K h π hi (u := t) ha ψ hψ f hf R

theorem allocation_risk (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (F.loss π L (F.allocation K h π)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro L
  unfold loss
  obtain ⟨t,_,ht,_⟩ := F.exists_integrable_projection K h π hi
  have ha := π.ae_interior.mono ht
  rw [F.allocation_total K h π hi hρ hK (s := t) ha]
  exact F.transcript_trace K h π hi (u := t) ha ψ hψ f hf

theorem allocation_identity (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal (Matrix.trace (F.total π (F.allocation K h π))⁻¹) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  obtain ⟨t,_,ht,_⟩ := F.exists_integrable_projection K h π hi
  have ha := π.ae_interior.mono ht
  rw [F.allocation_total K h π hi hρ hK (s := t) ha]
  exact F.transcript_identity K h π hi (u := t) ha f hf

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
  let c := F.code (π.nonempty.mono interior_subset)
  have hc := (F.encode_finite c).mpr h
  have hic := F.encode_integrable c π hi
  have he : (∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) =
      ∫ θ, heterogeneousTraceBudget n ρ ((F.encode c).info θ) ∂π.law := by
    refine integral_congr_ae ?_
    filter_upwards [π.ae_interior] with θ hθ
    rw [F.encode_info c (interior_subset hθ)]
  rw [he, ← F.encode_risk K c π (fun θ y => ENNReal.ofReal (‖f y - θ‖^2))]
  exact (F.encode c).heterogeneousVanTrees (decoded K c) hc π hic hρ
    (decode_private K c hρ hK) f hf

/-- B.3 with a scalar estimator, original gradient and client caps. -/
theorem scalarVanTrees (ψ : E p → ℝ) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → ℝ) (hf : Measurable f) :
    let a := (∫ θ, gradient ψ θ ∂π.law)
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal ((fun i => a i) ⬝ᵥ (J⁻¹ *ᵥ fun i => a i)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ)^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro a J
  let c := F.code (π.nonempty.mono interior_subset)
  have hc := (F.encode_finite c).mpr h
  have hic := F.encode_integrable c π hi
  have he : J = π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • (F.encode c).info θ i ∂π.law := by
    refine congrArg (π.information + ·) (integral_congr_ae ?_)
    filter_upwards [π.ae_interior] with θ hθ
    rw [F.encode_info c (interior_subset hθ)]
  rw [he, ← F.encode_risk K c π (fun θ y => ENNReal.ofReal ((f y - ψ θ)^2))]
  exact (F.encode c).scalarVanTrees (decoded K c) hc π hic hρ
    (decode_private K c hρ hK) ψ hψ f hf

end RecordSample
end FormalDP
end
