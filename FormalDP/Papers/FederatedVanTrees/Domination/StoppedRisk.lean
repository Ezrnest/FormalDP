import FormalDP.Papers.FederatedVanTrees.Domination.DominatedRisk
import FormalDP.PrivateStatistics.StoppedFederation

/-!
# van Trees bounds at a public stopping time

Both privacy and risk are evaluated on the observed variable-length
record. There is no deterministic horizon or moment bound on its length.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol
namespace RoundProtocol
variable {p d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
    (S : PublicStopping G (Batch ι M A))
local notation "Hist" => PublicStopping.Record G (Batch ι M A)

/-- A loss measurable for each fixed parameter may be integrated under
any prior and any conditional data law. Infinite risks are preserved. -/
theorem stoppedRisk_eq {D : Type*} [MeasurableSpace D] (c : Family H)
    (ν : Measure D) (μ : D → Measure ((i : ι) → Dataset (X i) (n i)))
    (L : D → Hist → ℝ≥0∞) (hL : ∀ θ, Measurable (L θ)) :
    ∫⁻ θ, ∫⁻ g, L θ g ∂(μ θ).bind (P.stoppedKernel S) ∂ν =
      ∫⁻ θ, ∫⁻ g, L θ (S.record g) ∂(μ θ).bind ((P.stopped S c).releaseKernel .all) ∂ν :=
  lintegral_congr_ae (Filter.Eventually.of_forall fun θ => P.stopped_loss_eq S c (μ θ) (L θ) (hL θ))

variable [StandardBorelSpace G] {Θ : Set (E p)} (π : CompactPrior Θ) (hρ : ∀ i, 0 ≤ ρ i)
    (h : P.Stops S) (hP : P.IsStoppedZCDP S ρ) (F : DominatedSample Θ X n)
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)

section Heterogeneous
include h hρ hP hi

/-- B.2 for the actual stopped observation. -/
theorem stoppedFunctionalVanTrees (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.stoppedKernel S)
        ∂π.law := by
  intro L
  let c : Family H := Classical.choice inferInstance
  have hh : (P.stopped S c).IsPrivate .all ρ :=
    (P.stopped_zcdp_iff S c h ρ).mpr hP
  rw [P.stoppedRisk_eq S c π.law (fun θ => Measure.pi (F.law θ))
    (fun θ g => ENNReal.ofReal (‖f g - ψ θ‖^2)) (fun θ => by fun_prop)]
  exact (P.stopped S c).dominatedFunctionalVanTrees π hρ hh F hi ψ hψ
    (f ∘ S.record) (hf.comp S.measurable_record)

/-- III.4, with the original constraints on the compact domain. -/
theorem stoppedMatrixVanTrees (f : Hist → E p) (hf : Measurable f) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.stoppedKernel S)
        ∂π.law := by
  let c : Family H := Classical.choice inferInstance
  have hh : (P.stopped S c).IsPrivate .all ρ :=
    (P.stopped_zcdp_iff S c h ρ).mpr hP
  rw [P.stoppedRisk_eq S c π.law (fun θ => Measure.pi (F.law θ))
    (fun θ g => ENNReal.ofReal (‖f g - θ‖^2)) (fun θ => by fun_prop)]
  exact (P.stopped S c).dominatedMatrixVanTrees π hρ hh F hi
    (f ∘ S.record) (hf.comp S.measurable_record)

theorem stoppedHeterogeneousVanTrees (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.stoppedKernel S)
        ∂π.law := by
  let c : Family H := Classical.choice inferInstance
  have hh : (P.stopped S c).IsPrivate .all ρ :=
    (P.stopped_zcdp_iff S c h ρ).mpr hP
  rw [P.stoppedRisk_eq S c π.law (fun θ => Measure.pi (F.law θ))
    (fun θ g => ENNReal.ofReal (‖f g - θ‖^2)) (fun θ => by fun_prop)]
  exact (P.stopped S c).dominatedHeterogeneousVanTrees π hρ hh F hi
    (f ∘ S.record) (hf.comp S.measurable_record)

/-- B.3 with a real-valued readout of the stopped record. -/
theorem stoppedScalarVanTrees (ψ : E p → ℝ) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → ℝ) (hf : Measurable f) :
    let a := (∫ θ, gradient ψ θ ∂π.law)
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal ((fun i => a i) ⬝ᵥ (J⁻¹ *ᵥ fun i => a i)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ)^2) ∂(Measure.pi (F.law θ)).bind (P.stoppedKernel S)
        ∂π.law := by
  intro a J
  let c : Family H := Classical.choice inferInstance
  have hh : (P.stopped S c).IsPrivate .all ρ :=
    (P.stopped_zcdp_iff S c h ρ).mpr hP
  rw [P.stoppedRisk_eq S c π.law (fun θ => Measure.pi (F.law θ))
    (fun θ g => ENNReal.ofReal ((f g - ψ θ)^2)) (fun θ => by fun_prop)]
  exact (P.stopped S c).dominatedScalarVanTrees π hρ hh F hi ψ hψ
    (f ∘ S.record) (hf.comp S.measurable_record)

end Heterogeneous

variable {W : Type*} [MeasurableSpace W]
    (Q : RoundProtocol G (fun i => Dataset W (n i)) H M A)

include hρ in
/-- III.2 when all records have the same distribution. -/
theorem stoppedVanTrees (hs : Q.Stops S) (hQ : Q.IsStoppedZCDP S ρ) (M₀ : DominatedFamily Θ W)
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • M₀.information θ‖) π.law)
    (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (M₀.information θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (M₀.law θ) (n i))).bind (Q.stoppedKernel S) ∂π.law := by
  let c : Family H := Classical.choice inferInstance
  have hh : (Q.stopped S c).IsPrivate .all ρ :=
    (Q.stopped_zcdp_iff S c hs ρ).mpr hQ
  rw [Q.stoppedRisk_eq S c π.law (fun θ => Measure.pi (fun i => iidLaw (M₀.law θ) (n i)))
    (fun θ g => ENNReal.ofReal (‖f g - θ‖^2)) (fun θ => by fun_prop)]
  exact (Q.stopped S c).dominatedVanTrees π hρ hh M₀ hi
    (f ∘ S.record) (hf.comp S.measurable_record)

end RoundProtocol
end FormalDP
end
