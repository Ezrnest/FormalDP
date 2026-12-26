import FormalDP.Papers.PreciseEfficiency.LowerBounds.Information.Average
import FormalDP.Papers.PreciseEfficiency.Contraction.FinitePartition.Contraction
import FormalDP.Papers.PreciseEfficiency.Setup.Priors
import FormalDP.Papers.PreciseEfficiency.Contraction.PrivacyDominated.DQM
import FormalDP.Papers.PreciseEfficiency.Setup.Scales
import FormalDP.Papers.PreciseEfficiency.LowerBounds.PrivacyDominated
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Representation

/-!
# Papers / PreciseEfficiency / LowerBounds / Transition

The transition information bound yields a local minimax lower bound via smooth priors.
-/

section

/-! The transition information bound applied to actual smooth priors and actual
private releases. Both Fisher integrability and the output's jointly measurable
DQM score are constructed, before applying weighted van Trees and inverse order.
Manuscript: the van Trees step following `eq:trans-averaged-info-bound`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix.Norms.Elementwise ENNReal
namespace FormalDP
variable {p : ℕ}
local instance : ContinuousENorm (Matrix (Fin p) (Fin p) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

namespace DQMDensityModel
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {U : Set (E p)}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  [MeasurableSpace.CountablyGenerated Y]

/-- Uniform transition Bayes bound for actual mechanisms, arbitrary smooth priors
supported in the shrinking window, and all measurable estimators. The true output
DQM model and its jointly measurable score are constructed internally. -/
theorem transition_bayesRisk_eventually_lower (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (r ρ : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hρ : Tendsto ρ atTop (nhdsWithin 0 (Set.Ioi 0)))
    {lam β : ℝ} (hlam : 0 ≤ lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam))
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (he : β = lam / (1 + lam))
    {e : ℝ} (hepos : 0 < e) :
    ∀ᶠ n in atTop, ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
      ∀ π : SmoothPrior p,
        tsupport (fun θ => (π.density θ : ℝ)) ⊆ U →
        (∀ᵐ θ ∂π.law, dist θ θ₀.val ≤ r n) →
      ∀ T : Y → E p, Measurable T →
      ∀ W : E p →L[ℝ] E p, PositiveSemidefinite W →
        ∃ H ∈ unifiedInformationRegion (M.score θ₀) hβ,
          (β • H + e • 1 + (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation π.score)).PosDef ∧
          ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
            (β • H + e • 1 + (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation π.score))) ≤
          ENNReal.ofReal (n : ℝ) *
            ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T y)
              ∂(N.kernel ∘ₘ iidLaw (μ.withDensity (fun x => M.density θ x)) n) ∂π.law := by
  filter_upwards [M.averagedFisher_eventually_unified_bound (Y := Y) hC1 θ₀ r ρ hr hρ
    hlam hnρ hβ he hepos, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro N hN π hsupport hwindow T hT W hW
  obtain ⟨A, hl, _, hm, _⟩ := M.exists_privateIIDOutput_information N θ₀
  let πU := π.law.map (domainRetraction U θ₀)
  have hret := domainRetraction_measurable M.open_domain.measurableSet θ₀
  have hπU : IsProbabilityMeasure πU := (Measure.isProbabilityMeasure_map_iff hret.aemeasurable).mpr inferInstance
  have hmem : ∀ᵐ θ ∂π.law, θ ∈ U :=
    prior_ae_mem_of_tsupport_subset π.density π.measurable hsupport
  have hw : ∀ᵐ θ ∂πU, dist θ.val θ₀.val ≤ r n := by
    apply (ae_map_iff hret.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
    filter_upwards [hwindow, hmem] with θ hθ ht
    change dist (domainRetraction U θ₀ θ).val θ₀.val ≤ r n
    rw [domainRetraction_coe θ₀ ⟨θ, ht⟩]
    exact hθ
  obtain ⟨hI, H, hH, hb⟩ := hn N hN _ A hl πU hπU hw
  have havg := A.retractedPrior_averageFisher θ₀ π.law hI
  have hjoint := (A.extendedScore_measurable θ₀ hm).aestronglyMeasurable
    (μ := π.law ⊗ₘ A.extendedKernel θ₀)
  have hD : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)),
      Nonempty (KernelDQMAt _ (A.extendedKernel θ₀) (A.extendedScore θ₀ θ).toFun θ) :=
    fun θ hθ => A.extendedKernel_dqmAt_exists θ₀ ⟨θ, hsupport hθ⟩
  have hVT := π.vanTrees_weighted (A.extendedKernel θ₀) (A.extendedScore θ₀)
    hjoint havg.1 hD T hT W hW
  rw [← havg.2] at hb
  have hnorm := normalized_inverseRisk_of_domination (operatorMatrix p W)
    (operatorMatrix p (fisherInformation π.score))
    (averageFisherMatrix (A.extendedKernel θ₀) π.law (A.extendedScore θ₀))
    (β • H + e • 1) ((operatorMatrix_posSemidef_iff W).mpr hW)
    (π.totalInformation_posDef _ _ hjoint havg.1) (by exact_mod_cast hnpos) hb _ hVT
  refine ⟨H, hH, hnorm.1, hnorm.2.trans_eq ?_⟩
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hmem] with θ hθ
  rw [A.extendedKernel_law θ₀ ⟨θ, hθ⟩, hl ⟨θ, hθ⟩]

end DQMDensityModel
end FormalDP
end

end

section

/-! Actual local minimax lower bound in the finite positive transition regime.
The smooth local prior, actual private output, finite Bayes inequality, vanishing
prior information, singular limit and minimax sequence quantifiers are all internal.
Manuscript: `thm:trans-local-lower`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Matrix.Norms.Elementwise
namespace FormalDP
variable {p : ℕ}

/-- `eq:trans-prior-info-vanishes`: the actual smooth local-prior Fisher divided
by n tends to zero whenever nρ has a finite limit. Initial zero budgets are allowed. -/
theorem SmoothPrior.transitionNormalized_fisher_tendsto (π : SmoothPrior p) (hp : p ≠ 0)
    (θ₀ : E p) (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    {lam : ℝ} (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation
      (π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).score)) atTop (𝓝 0) := by
  have hprior := π.localSequence_fisher_tendsto hp θ₀ R
    (fun n => privacyPriorRate n (ρ n)) hR hτ
  have hlim := hnρ.smul hprior
  rw [smul_zero] at hlim
  apply hlim.congr'
  filter_upwards [privacyBudget_eventually_positive ρ hτ, hτ.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with n hρn hτn hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : privacyLocalRate n (ρ n)^2 = (n : ℝ)^2 * ρ n := by
    rw [privacyLocalRate, mul_pow, Real.sq_sqrt hρn.le]
  have he : ((n : ℝ) * ρ n) * (privacyLocalRate n (ρ n))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
    field_simp
    nlinarith [hs]
  change ((n : ℝ) * ρ n) • ((privacyLocalRate n (ρ n))⁻¹ ^ 2 • _) = _
  rw [smul_smul, he]

namespace DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  {U : Set (E p)}

/-- Finite-transition local minimax lower bound in n-risk normalization. No Fisher
invertibility or finite-risk assumption is imposed; zero weights and p = 0 are retained. -/
theorem transitionLocal_minimax_lower (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρnonneg : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0))
    {lam β : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam))
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (he : β = lam / (1 + lam)) :
    ENNReal.ofReal β⁻¹ * unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
        privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
          (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop := by
  by_cases hp : p = 0
  · subst p
    have hzero : operatorMatrix 0 W = 0 := by ext i; exact Fin.elim0 i
    rw [hzero, unifiedEfficiencyConstant_zero_weight, mul_zero]
    exact bot_le
  have hτ := (finiteTransition_scales ρ hρnonneg hlam hnρ he).1
  classical
  obtain ⟨π, hs⟩ := exists_smoothPrior_unitCube p
  let τ := fun n => privacyPriorRate n (ρ n)
  let πn := fun n => π.localSequence θ₀.val R τ n
  let S := (fun H : Matrix (Fin p) (Fin p) ℝ => β • H) ''
    unifiedInformationRegion (M.score θ₀) hβ
  have hβpos : 0 < β := by rw [he]; positivity
  have hS : IsCompact S :=
    (unifiedInformationRegion_isCompact (M.score θ₀) hβ).image (by fun_prop)
  have hPSD : ∀ H ∈ S, H.PosSemidef := by
    rintro _ ⟨H, hH, rfl⟩
    exact (unifiedInformationRegion_posSemidef (M.score θ₀) hβ hH).smul hβpos.le
  have hconstant : ENNReal.ofReal β⁻¹ *
      unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ ≤
      ⨅ H : S, extendedInverseLoss (operatorMatrix p W) H.val := by
    apply le_iInf
    rintro ⟨_, H, hH, rfl⟩
    rw [extendedInverseLoss_smul_information _
      (unifiedInformationRegion_posSemidef (M.score θ₀) hβ hH) hβpos]
    exact mul_le_mul' le_rfl (iInf_le
      (fun J : unifiedInformationRegion (M.score θ₀) hβ =>
        extendedInverseLoss (operatorMatrix p W) J.val) ⟨H, hH⟩)
  have hpos := localPrior_eventually_positive R τ hR hτ
  have hwindow := localParameterWindow_eventually_subset M.open_domain θ₀.val θ₀.property
    R τ (hpos.mono fun _ h => h.2) hlocal
  have hsupport : ∀ᶠ n in atTop, tsupport (fun θ => ((πn n).density θ : ℝ)) ⊆ U := by
    filter_upwards [π.localSequence_support_window hp hs θ₀.val R τ hR hτ, hwindow] with n hn hw
    exact hn.trans hw
  have hae := π.localSequence_ae_mem_window hp hs θ₀.val R τ hR hτ
  have hball : ∀ᶠ n in atTop, ∀ᵐ θ ∂(πn n).law,
      dist θ θ₀.val ≤ (R n : ℝ) / privacyLocalRate n (ρ n) := by
    filter_upwards [hae, hpos] with n hn hpn
    filter_upwards [hn] with θ hθ
    have hx := (localParameterWindow_iff θ₀.val (R n) (τ n) hpn.2 θ).mp hθ
    have ht : (τ n : ℝ) = privacyLocalRate n (ρ n) := rfl
    rw [ht] at hx
    rwa [dist_eq_norm]
  apply privateMinimax_liminf_of_bayes_sequences
    (fun θ => μ.withDensity (fun x => M.density θ x)) id ρ hρnonneg W
    (fun n => localParameterWindow θ₀.val (R n) (τ n)) (fun n : ℕ => (n : ℝ))
    (fun n => (πn n).law) hae
  intro A
  apply hconstant.trans
  apply compact_inverseRisk_liminf (operatorMatrix p W)
    ((operatorMatrix_posSemidef_iff W).mpr hW) S hS hPSD
    (fun n : ℕ => (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation (πn n).score))
    (π.transitionNormalized_fisher_tendsto hp θ₀.val R ρ hR hτ hnρ)
  intro e hepos
  have hb := M.transition_bayesRisk_eventually_lower (Y := E p) hC1 θ₀
    (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) ρ hlocal
    (tendsto_nhdsWithin_iff.mpr ⟨hρ, privacyBudget_eventually_positive ρ hτ⟩)
    hlam.le hnρ hβ he hepos
  filter_upwards [hb, hsupport, hball] with n hn hsn hbn
  obtain ⟨H, hH, hdef, hrisk⟩ := hn (A n).val (A n).property (πn n) hsn hbn
    id measurable_id W hW
  refine ⟨β • H, ⟨H, hH, rfl⟩, hdef, ?_⟩
  convert hrisk using 1
  congr 1
  apply lintegral_congr
  intro θ
  exact iidQuadraticRisk_output _ _ _ _ θ

end DQMDensityModel
end FormalDP
end

end
