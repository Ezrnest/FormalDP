import FormalDP.Papers.PreciseEfficiency.LowerBounds.PrivacyDominated
import FormalDP.Papers.PreciseEfficiency.LowerBounds.Information.LocalOuter

/-!
# Actual private local outer information bounds

Source: `rem:local-outer-bound`. Local trace boundedness replaces continuity
of the information regions. The same actual private output experiment and
smooth priors supply the Bayes inequality and the full minimax quantifiers.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
namespace FormalDP
variable {p : ℕ}
namespace SmoothPrior

/-- Local Γ control and actual support-DQM output experiments give the local
outer Bayes bound. No information-region continuity, risk bound, information
average, or matching certificate is supplied by the caller. -/
theorem privateExperiment_localOuter_bayesRisk_liminf
    (π : SmoothPrior p) (hp : p ≠ 0)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (θ₀ : E p) (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0))
    (S : E p → Set (E p →L[ℝ] E p)) {r Γ : ℝ} (hr : 0 < r)
    (hSPSD : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ S θ, PositiveSemidefinite J)
    (htrace : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ S θ,
      Matrix.trace (operatorMatrix p J) ≤ Γ)
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (K : ∀ n, Kernel (E p) (Y n)) [∀ n, IsMarkovKernel (K n)]
    (s : ∀ n θ, Score (K n θ) p)
    (hm : ∀ n, Measurable (fun z : E p × Y n => (s n z.1).toFun z.2))
    (ν : ∀ n, Measure (Y n))
    (hD : ∀ᶠ n in atTop, ∀ θ ∈ tsupport
      (fun θ => ((π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).density θ : ℝ)),
      Nonempty (KernelDQMAt (ν n) (K n) (s n θ).toFun θ))
    (hregion : ∀ᶠ n in atTop,
      ∀ᵐ θ ∂(π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).law,
      ∃ J ∈ S θ, fisherInformation (s n θ) = privacyInformationScale n (ρ n) • J)
    (T : ∀ n, Y n → E p) (hT : ∀ n, Measurable (T n)) :
    localOuterInformationConstant (operatorMatrix p W) (localOuterInformationRegion S θ₀) ≤ liminf (fun n =>
      ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
        ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T n y) ∂K n θ
          ∂(π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).law) atTop := by
  let πn := fun n => π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n
  let c := fun n => privacyInformationScale n (ρ n)
  let J := fun n θ => (c n)⁻¹ • fisherInformation (s n θ)
  have hpos : ∀ᶠ n in atTop, 0 < c n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), privacyBudget_eventually_positive ρ hτ] with n hn hρn
    exact privacyInformationScale_pos hn.ne' hρn
  have hJ : ∀ n, AEStronglyMeasurable (J n) (πn n).law := fun n =>
    ((fisherInformation_stronglyMeasurable (K n) (s n) (hm n)).const_smul ((c n)⁻¹)).aestronglyMeasurable
  have hmem : ∀ᶠ n in atTop, ∀ᵐ θ ∂(πn n).law, J n θ ∈ S θ := by
    filter_upwards [hregion, hpos] with n hn hc
    exact hn.mono fun θ hθ => normalizedFisher_mem_of_scaled (s n θ) hc.ne' hθ
  have hcompact := localOuterInformationRegion_isCompact_of_local_trace_bound S θ₀ hr hSPSD htrace
  have havg := localOuter_averageInformation_eventually_matching S θ₀ hr hSPSD htrace
    (fun n => (πn n).law)
    (π.localSequence_concentrates hp hs θ₀ R _ hR hτ hlocal) J hJ hmem
  have hint : ∀ᶠ n in atTop, Integrable (J n) (πn n).law :=
    (havg 1 zero_lt_one).mono fun _ hn => hn.1
  have hscale : ∀ᶠ n in atTop,
      Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s n θ)))) (πn n).law ∧
      averageFisherMatrix (K n) (πn n).law (s n) =
        c n • operatorMatrix p (∫ θ, J n θ ∂(πn n).law) := by
    filter_upwards [hint, hpos] with n hn hc
    apply averageFisherMatrix_of_ae_scaled (K n) (s n) hn (c n)
    exact Eventually.of_forall fun θ => by simp [J, smul_smul, mul_inv_cancel₀ hc.ne']
  have hPSD : ∀ᶠ n in atTop,
      (operatorMatrix p (∫ θ, J n θ ∂(πn n).law)).PosSemidef := by
    filter_upwards [hscale, hpos] with n hn hc
    have hA := averageFisherMatrix_posSemidef (K n) (s n)
      (experimentScore_memLp_of_integrable_trace (K n) (s n) (hm n).aestronglyMeasurable hn.1)
    have hB := hA.smul (inv_nonneg.mpr hc.le)
    rw [hn.2, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hB
    exact hB
  let P := fun n => operatorMatrix p (fisherInformation (πn n).score)
  have hP : ∀ n, (P n).PosDef := fun n => (πn n).fisher_posDef
  have hregular : ∀ᶠ n in atTop,
      (operatorMatrix p (∫ θ, J n θ ∂(πn n).law) + (c n)⁻¹ • P n).PosDef := by
    filter_upwards [hPSD, hpos] with n hn hc
    exact Matrix.PosDef.posSemidef_add hn ((hP n).smul (inv_pos.mpr hc))
  apply localOuterInformationConstant_le_risk_liminf S θ₀ (operatorMatrix p W)
    ((operatorMatrix_posSemidef_iff W).mpr hW) hcompact
    (localOuterInformationRegion_matrix_posSemidefinite_of_local S θ₀ hr hSPSD)
    (fun n => ∫ θ, J n θ ∂(πn n).law)
    (fun ε hε => (havg ε hε).mono fun _ hn => hn.2)
    (fun n => (c n)⁻¹ • P n)
    (π.privateNormalized_fisher_tendsto hp θ₀ R ρ hR hρ hτ) hregular
    (fun n => privacyRiskFactor (ρ n)) (privacyRiskFactor_sequence_tendsto ρ hρ hτ)
    (Eventually.of_forall fun n => privacyRiskFactor_nonneg (ρ n))
    (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
      ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T n y) ∂K n θ ∂(πn n).law)
  filter_upwards [hscale, hD, hPSD, hpos, eventually_gt_atTop (0 : ℕ),
    privacyBudget_eventually_positive ρ hτ] with n hn hd hJn hc hnpos hρn
  have hb := (πn n).vanTrees_weighted (K n) (s n) (hm n).aestronglyMeasurable
    hn.1 hd (T n) (hT n) W hW
  change ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
    (P n + averageFisherMatrix (K n) (πn n).law (s n))) ≤
      ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T n y) ∂K n θ ∂(πn n).law at hb
  rw [hn.2] at hb
  rw [← privacyRate_sq_div_informationScale hnpos.ne' hρn]
  exact scaled_finiteInverse_bound (operatorMatrix p W) (P n)
    (operatorMatrix p (∫ θ, J n θ ∂(πn n).law)) (hP n) hJn hc
    (privacyLocalRate n (ρ n)) _ hb

end SmoothPrior
/-- Extending the parameter family by its center outside the domain preserves
exactly the original local outer region on the parameter subtype. -/
theorem localOuterInformationRegion_domainRetraction {U : Set (E p)}
    (R : U → Set (E p →L[ℝ] E p)) (θ₀ : U) :
    localOuterInformationRegion (fun θ : E p => R (domainRetraction U θ₀ θ)) θ₀.val =
      localOuterInformationRegion R θ₀ := by
  classical
  have he (η : {r : ℝ // 0 < r}) :
      (⋃ θ ∈ Metric.closedBall θ₀.val η.val, R (domainRetraction U θ₀ θ)) =
        ⋃ θ ∈ Metric.closedBall θ₀ η.val, R θ := by
    ext J
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨θ, hθ, hJ⟩
      by_cases ht : θ ∈ U
      · refine ⟨⟨θ, ht⟩, hθ, ?_⟩
        simpa only [domainRetraction, dite_eq_left ht] using hJ
      · refine ⟨θ₀, by simpa using η.property.le, ?_⟩
        simpa only [domainRetraction, dite_eq_right ht] using hJ
    · rintro ⟨θ, hθ, hJ⟩
      exact ⟨θ.val, hθ, by simpa only [domainRetraction_coe] using hJ⟩
  unfold localOuterInformationRegion
  simp_rw [he]

namespace DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The actual iid Bayes lower bound under local Γ boundedness, for every
private estimator sequence and every supported smooth local prior. -/
theorem privateLocal_outer_bayesRisk_lower (θ₀ : U)
    (hΓ : ∃ r > 0, ∃ Γ : ℝ, ∀ θ : U, dist θ θ₀ ≤ r →
      traceInformationEnvelope (M.score θ) ≤ Γ)
    (π : SmoothPrior p) (hp : p ≠ 0)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρnonneg : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0))
    (A : ∀ n, EstimatorKernel X n p) (hA : ∀ n, IsZCDP (A n) (ρ n)) :
    localOuterInformationConstant (operatorMatrix p W)
      (localOuterInformationRegion (fun θ : U => diameterInformationRegion (M.score θ)) θ₀) ≤
      liminf (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
        ∫⁻ θ, iidQuadraticRisk
          (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id (A n) W θ
          ∂(π.localSequence θ₀.val R (fun n => privacyPriorRate n (ρ n)) n).law) atTop := by
  classical
  obtain ⟨r, hr, Γ, hΓ⟩ := hΓ
  let S := fun θ => diameterInformationRegion (M.score (domainRetraction U θ₀ θ))
  have hPSD : ∀ θ, dist θ θ₀.val ≤ r → ∀ J ∈ S θ, PositiveSemidefinite J := by
    intro θ _ J hJ
    exact diameterInformationRegion_positiveSemidefinite _ hJ
  have htrace : ∀ θ, dist θ θ₀.val ≤ r → ∀ J ∈ S θ,
      Matrix.trace (operatorMatrix p J) ≤ Γ := by
    intro θ hθ J hJ
    apply (diameterInformationRegion_trace_le_envelope _ hJ).trans
    apply hΓ
    by_cases ht : θ ∈ U
    · simpa only [domainRetraction, dite_eq_left ht, Subtype.dist_eq] using hθ
    · simp only [domainRetraction, dite_eq_right ht, dist_self]
      exact hr.le
  rw [← localOuterInformationRegion_domainRetraction _ θ₀]
  let ν := fun n => (((iidLaw μ n).toFinite ⊗ₘ (A n).kernel).map Prod.snd)
  have hex (n : ℕ) := M.exists_privateIIDOutput_information (A n) θ₀
  choose N hl hF hm hInfo using hex
  have hwindow := localParameterWindow_eventually_subset M.open_domain θ₀.val θ₀.property
    R (fun n => privacyPriorRate n (ρ n))
    ((localPrior_eventually_positive R (fun n => privacyPriorRate n (ρ n)) hR hτ).mono fun _ h => h.2)
    hlocal
  have hsupport : ∀ᶠ n in atTop,
      tsupport (fun θ => ((π.localSequence θ₀.val R (fun n => privacyPriorRate n (ρ n)) n).density θ : ℝ)) ⊆ U := by
    filter_upwards [π.localSequence_support_window hp hs θ₀.val R
      (fun n => privacyPriorRate n (ρ n)) hR hτ, hwindow] with n hn hw
    exact hn.trans hw
  have hD : ∀ᶠ n in atTop, ∀ θ ∈ tsupport (fun θ =>
      ((π.localSequence θ₀.val R (fun n => privacyPriorRate n (ρ n)) n).density θ : ℝ)),
      Nonempty (KernelDQMAt (ν n) ((N n).extendedKernel θ₀)
        ((N n).extendedScore θ₀ θ).toFun θ) := by
    filter_upwards [hsupport] with n hn
    intro θ hθ
    exact (N n).extendedKernel_dqmAt_exists θ₀ ⟨θ, hn hθ⟩
  have hregion : ∀ᶠ n in atTop, ∀ᵐ θ ∂(π.localSequence θ₀.val R
      (fun n => privacyPriorRate n (ρ n)) n).law,
      ∃ J ∈ S θ, fisherInformation ((N n).extendedScore θ₀ θ) =
        privacyInformationScale n (ρ n) • J :=
    Eventually.of_forall fun n => Eventually.of_forall fun θ =>
      (hInfo n (ρ n) (hρnonneg n) (hA n) (domainRetraction U θ₀ θ)).1
  have hb := π.privateExperiment_localOuter_bayesRisk_liminf hp hs W hW θ₀.val R ρ
    hR hρ hτ hlocal S hr hPSD htrace
    (fun n => (N n).extendedKernel θ₀) (fun n => (N n).extendedScore θ₀)
    (fun n => (N n).extendedScore_measurable θ₀ (hm n)) ν hD hregion
    (fun _ => id) (fun _ => measurable_id)
  apply hb.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hsupport] with n hn
  apply le_of_eq
  congr 1
  apply lintegral_congr_ae
  filter_upwards [prior_ae_mem_of_tsupport_subset
    (π.localSequence θ₀.val R (fun n => privacyPriorRate n (ρ n)) n).density
    (π.localSequence θ₀.val R (fun n => privacyPriorRate n (ρ n)) n).measurable hn] with θ hθ
  rw [iidQuadraticRisk_output, (N n).extendedKernel_law θ₀ ⟨θ, hθ⟩, hl n ⟨θ, hθ⟩]
  rfl


/-- The local outer information lower bound from the actual DQM model under
only local Γ boundedness. All private outputs, priors, information averages,
Bayes bounds, and full minimax quantifiers are constructed internally.
No density-score continuity, Fisher invertibility, or finite risk is assumed. -/
theorem privateLocal_outer_minimax_lower (θ₀ : U)
    (hΓ : ∃ r > 0, ∃ Γ : ℝ, ∀ θ : U, dist θ θ₀ ≤ r →
      traceInformationEnvelope (M.score θ) ≤ Γ)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρnonneg : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    localOuterInformationConstant (operatorMatrix p W)
      (localOuterInformationRegion (fun θ : U => diameterInformationRegion (M.score θ)) θ₀) ≤
      liminf (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
        privateMinimaxRisk (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id
          n (ρ n) W (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop := by
  classical
  by_cases hp : p = 0
  · subst p
    have hzero : operatorMatrix 0 W = 0 := by ext i; exact Fin.elim0 i
    let S := localOuterInformationRegion (fun θ : U => diameterInformationRegion (M.score θ)) θ₀
    have hmem : (0 : E 0 →L[ℝ] E 0) ∈ S :=
      subset_localOuterInformationRegion _ θ₀ (subset_closure (zero_mem_diameterInformationGenerators _))
    letI : Nonempty S := ⟨⟨0, hmem⟩⟩
    have he : localOuterInformationConstant (operatorMatrix 0 W) S = 0 := by
      simp [hzero, localOuterInformationConstant, extendedInverseLoss_zero_weight]
    change localOuterInformationConstant (operatorMatrix 0 W) S ≤ _
    rw [he]
    exact bot_le
  obtain ⟨π, hs⟩ := exists_smoothPrior_unitCube p
  apply privateMinimax_liminf_of_bayes_sequences
    (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id ρ hρnonneg W
    (fun n => localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))
    (fun n => privacyLocalRate n (ρ n)^2)
    (fun n => (π.localSequence θ₀.val R (fun n => privacyPriorRate n (ρ n)) n).law)
    (π.localSequence_ae_mem_window hp hs θ₀.val R _ hR hτ)
  intro A
  exact M.privateLocal_outer_bayesRisk_lower θ₀ hΓ π hp hs W hW R ρ hρnonneg
    hR hρ hτ hlocal (fun n => (A n).val) (fun n => (A n).property)

end DQMDensityModel
end FormalDP
