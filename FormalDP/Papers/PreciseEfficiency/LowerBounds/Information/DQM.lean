import FormalDP.Statistics.DQM.Experiments.ProductKernel
import FormalDP.Statistics.DQM.Experiments.PointwiseBridge
import FormalDP.Statistics.VanTrees.Moments
import FormalDP.Papers.PreciseEfficiency.LowerBounds.PrivacyDominated

/-!
# Papers / PreciseEfficiency / LowerBounds / Information / DQM

Local averaging of Fisher information for models differentiable in quadratic mean.
-/

section

/-! Intrinsic DQM information averaged under the actual local priors.
This supplies support DQM and all average-information obligations without joint score
measurability; constructing a joint score version for van Trees remains separate. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.SmoothPrior
variable {p : ℕ}

/-- Actual DQM models, pointwise scaled information membership and local stability yield
support DQM, finite averaged Fisher information and arbitrarily accurate region matching.
The normalized field is the actual extended Fisher field divided by its nonzero scale. -/
theorem dqm_averageInformation
    (π : SmoothPrior p) (hp : p ≠ 0)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1)
    {U : Set (E p)} (θ₀ : U) (R τ : ℕ → ℝ≥0)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hτ : Tendsto (fun n => (τ n : ℝ)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / τ n) atTop (𝓝 0))
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] (ν : ∀ n, Measure (Y n))
    (N : ∀ n, DQMDensityModel (ν n) U)
    (c : ℕ → ℝ) (hc : ∀ᶠ n in atTop, c n ≠ 0)
    (S : E p → Set (E p →L[ℝ] E p))
    (hcompact : IsCompact (S θ₀.val)) (hconv : Convex ℝ (S θ₀.val))
    (hstability : ∀ ε > 0, ∃ δ > 0, ∀ θ, dist θ θ₀.val ≤ δ → ∀ J ∈ S θ,
      ∃ A ∈ S θ₀.val, hilbertSchmidtNorm (J - A) < ε)
    (hregion : ∀ᶠ n in atTop, ∀ θ : U, ∃ J ∈ S θ.val,
      fisherInformation ((N n).score θ) = c n • J) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      (∀ θ ∈ tsupport (fun θ => ((π.localSequence θ₀.val R τ n).density θ : ℝ)),
        Nonempty (KernelDQMAt (ν n) ((N n).extendedKernel θ₀)
          ((N n).extendedScore θ₀ θ).toFun θ)) ∧
      Integrable (fun θ => (c n)⁻¹ • fisherInformation ((N n).extendedScore θ₀ θ))
        (π.localSequence θ₀.val R τ n).law ∧
      Integrable (fun θ => Matrix.trace (operatorMatrix p
        (fisherInformation ((N n).extendedScore θ₀ θ)))) (π.localSequence θ₀.val R τ n).law ∧
      averageFisherMatrix ((N n).extendedKernel θ₀) (π.localSequence θ₀.val R τ n).law
        ((N n).extendedScore θ₀) = c n • operatorMatrix p
          (∫ θ, (c n)⁻¹ • fisherInformation ((N n).extendedScore θ₀ θ)
            ∂(π.localSequence θ₀.val R τ n).law) ∧
      ∃ A ∈ S θ₀.val, hilbertSchmidtNorm
        ((∫ θ, (c n)⁻¹ • fisherInformation ((N n).extendedScore θ₀ θ)
          ∂(π.localSequence θ₀.val R τ n).law) - A) ≤ ε := by
  let πn := fun n => π.localSequence θ₀.val R τ n
  let J := fun n θ => (c n)⁻¹ • fisherInformation ((N n).extendedScore θ₀ θ)
  have hwindow := localParameterWindow_eventually_subset (N 0).open_domain θ₀.val θ₀.property
    R τ ((localPrior_eventually_positive R τ hR hτ).mono fun _ h => h.2) hlocal
  have hsupport : ∀ᶠ n in atTop,
      tsupport (fun θ => ((πn n).density θ : ℝ)) ⊆ U := by
    filter_upwards [π.localSequence_support_window hp hs θ₀.val R τ hR hτ, hwindow] with n hn hw
    exact hn.trans hw
  have hJ : ∀ n, AEStronglyMeasurable (J n) (πn n).law := fun n =>
    (((N n).extendedScore_fisher_stronglyMeasurable θ₀).const_smul ((c n)⁻¹)).aestronglyMeasurable
  have hm : ∀ᶠ n in atTop, ∀ᵐ θ ∂(πn n).law, J n θ ∈ S θ := by
    filter_upwards [hsupport, hc, hregion] with n hn hcn hr
    filter_upwards [prior_ae_mem_of_tsupport_subset (πn n).density (πn n).measurable hn] with θ hθ
    have h := normalizedFisher_mem_of_scaled ((N n).score ⟨θ, hθ⟩) hcn (hr ⟨θ, hθ⟩)
    have he : domainRetraction U θ₀ θ = ⟨θ, hθ⟩ := domainRetraction_coe θ₀ ⟨θ, hθ⟩
    change (c n)⁻¹ • fisherInformation ((N n).score (domainRetraction U θ₀ θ)) ∈ S θ
    rw [he]
    exact h
  have havg := local_averageInformation_eventually_matching S θ₀.val hcompact hconv hstability
    (fun n => (πn n).law)
    (π.localSequence_concentrates hp hs θ₀.val R τ hR hτ hlocal) J hJ hm
  intro ε hε
  filter_upwards [havg ε hε, hsupport, hc] with n hn hsup hcn
  have hscale := averageFisherMatrix_of_ae_scaled ((N n).extendedKernel θ₀)
    ((N n).extendedScore θ₀) hn.1 (c n)
    (Eventually.of_forall fun θ => by simp [J, smul_smul, mul_inv_cancel₀ hcn])
  refine ⟨?_, hn.1, hscale.1, hscale.2, hn.2⟩
  intro θ hθ
  exact (N n).extendedKernel_dqmAt_exists θ₀ ⟨θ, hsup hθ⟩
end FormalDP.SmoothPrior
end

end
