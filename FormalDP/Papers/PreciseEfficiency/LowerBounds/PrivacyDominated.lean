import FormalDP.Papers.PreciseEfficiency.Setup.Scales
import FormalDP.Papers.PreciseEfficiency.Contraction.PrivacyDominated.Information
import FormalDP.Papers.PreciseEfficiency.Setup.Priors
import FormalDP.Papers.PreciseEfficiency.LowerBounds.Information.Average
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Statistics.VanTrees.Moments
import FormalDP.Statistics.DQM.Basic
import FormalDP.Statistics.DQM.Experiments.PointwiseBridge
import FormalDP.Papers.PreciseEfficiency.Contraction.PrivacyDominated.DQM

/-!
# Papers / PreciseEfficiency / LowerBounds / PrivacyDominated

Rescaled prior information yields local minimax lower bounds when privacy dominates sampling.
-/

section

/-! The manuscript's actual privacy normalization τ_n=n√ρ_n and
s_n=2ρ_n n² δ(ρ_n)², including the vanishing normalized prior term. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP

/-- The exact common information scale in private Fisher contraction. -/
def privacyInformationScale (n : ℕ) (ρ : ℝ) : ℝ :=
  2 * ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2

/-- The risk prefactor after normalization by τ². -/
def privacyRiskFactor (ρ : ℝ) : ℝ := (2 * privacyContractionFactor ρ ^ 2)⁻¹

/-- The common privacy inflation factor is strictly positive at every positive budget. -/
theorem privacyContractionFactor_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < privacyContractionFactor ρ :=
  Real.sqrt_pos.mpr (div_pos (densityDiameterBound_pos hρ) (by positivity))

/-- Information scale in terms of the actual local rate, including zero budgets. -/
theorem privacyInformationScale_eq_rate (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    privacyInformationScale n ρ = 2 * privacyLocalRate n ρ ^ 2 * privacyContractionFactor ρ ^ 2 := by
  simp only [privacyInformationScale, privacyLocalRate, mul_pow, Real.sq_sqrt hρ]
  ring

theorem privacyInformationScale_pos {n : ℕ} (hn : n ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < privacyInformationScale n ρ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hd := privacyContractionFactor_pos hρ
  unfold privacyInformationScale
  positivity

/-- Exact inverse scale factorization; the equality also holds at zero budget. -/
theorem privacyInformationScale_inv (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (privacyInformationScale n ρ)⁻¹ = privacyRiskFactor ρ * (privacyLocalRate n ρ)⁻¹ ^ 2 := by
  rw [privacyInformationScale_eq_rate n hρ]
  simp only [privacyRiskFactor, mul_inv, inv_pow]
  ring

/-- Exact τ²/s identity on the positive-rate terms where the manuscript divides by s. -/
theorem privacyRate_sq_div_informationScale {n : ℕ} (hn : n ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    privacyLocalRate n ρ ^ 2 / privacyInformationScale n ρ = privacyRiskFactor ρ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have ht : privacyLocalRate n ρ ≠ 0 := mul_ne_zero hn' (Real.sqrt_pos.mpr hρ).ne'
  rw [div_eq_mul_inv, privacyInformationScale_inv n hρ.le]
  field_simp

theorem privacyRiskFactor_nonneg (ρ : ℝ) : 0 ≤ privacyRiskFactor ρ := by
  unfold privacyRiskFactor
  positivity

/-- The actual finite-budget prefactor converges to one half from positive budgets. -/
theorem privacyRiskFactor_tendsto :
    Tendsto privacyRiskFactor (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have h := (tendsto_const_nhds.mul (privacyContractionFactor_tendsto.pow 2)).inv₀
    (by norm_num : (2 : ℝ) * 1^2 ≠ 0)
  change Tendsto (fun ρ => (2 * privacyContractionFactor ρ ^ 2)⁻¹) _ _
  simpa using h

/-- Sequence version with no positive-budget assumption on the initial terms. -/
theorem privacyRiskFactor_sequence_tendsto (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (ht : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop) :
    Tendsto (fun n => privacyRiskFactor (ρ n)) atTop (𝓝 (1 / 2 : ℝ)) :=
  privacyRiskFactor_tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hρ, privacyBudget_eventually_positive ρ ht⟩)

/-- The actual local prior Fisher divided by the exact private information scale tends to zero. -/
theorem SmoothPrior.privateNormalized_fisher_tendsto {p : ℕ} (π : SmoothPrior p) (hp : p ≠ 0)
    (θ₀ : E p) (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (ht : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop) :
    Tendsto (fun n => (privacyInformationScale n (ρ n))⁻¹ •
      operatorMatrix p (fisherInformation
        (π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).score)) atTop (𝓝 0) := by
  have hprior := π.localSequence_fisher_tendsto hp θ₀ R (fun n => privacyPriorRate n (ρ n)) hR ht
  have hfactor := privacyRiskFactor_sequence_tendsto ρ hρ ht
  have hlim := hfactor.smul hprior
  have hz : (1 / 2 : ℝ) • (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := smul_zero _
  rw [hz] at hlim
  apply hlim.congr'
  filter_upwards [privacyBudget_eventually_positive ρ ht] with n hn
  rw [smul_smul, privacyInformationScale_inv n hn.le]
  rfl
end FormalDP
end

end

section

/-! The actual local-prior Bayes lower-bound limit with the manuscript's budget scale.
The finite inverse bound and actual average-information region matching remain explicit
inputs, to be discharged by the private experiment and van Trees. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
variable {p : ℕ}

/-- Exact normalization of the finite van Trees bound, with positive definiteness derived
from the prior rather than imposed on the averaged experiment information. -/
theorem scaled_finiteInverse_bound (W P J : Matrix (Fin p) (Fin p) ℝ)
    (hP : P.PosDef) (hJ : J.PosSemidef) {s : ℝ} (hs : 0 < s) (τ : ℝ)
    (risk : ℝ≥0∞) (hb : ENNReal.ofReal (finiteInverseLoss W (P + s • J)) ≤ risk) :
    ENNReal.ofReal ((τ^2 / s) * finiteInverseLoss W (J + s⁻¹ • P)) ≤
      ENNReal.ofReal (τ^2) * risk := by
  have hA : (J + s⁻¹ • P).PosDef := Matrix.PosDef.posSemidef_add hJ (hP.smul (inv_pos.mpr hs))
  have heq : s • (J + s⁻¹ • P) = P + s • J := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_comm]
  have hid : finiteInverseLoss W (P + s • J) = s⁻¹ * finiteInverseLoss W (J + s⁻¹ • P) := by
    rw [← heq, finiteInverseLoss_smul_information W hA hs]
  calc
    _ = ENNReal.ofReal (τ^2) * ENNReal.ofReal (finiteInverseLoss W (P + s • J)) := by
      rw [hid, ← ENNReal.ofReal_mul (sq_nonneg τ)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul' le_rfl hb

/-- Complete asymptotic Bayes-risk step for the constructed prior and the exact private
information scale. It preserves singular limiting information, infinite risks, and zero weights. -/
theorem SmoothPrior.privateBayesRisk_liminf {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (π : SmoothPrior p) (hp : p ≠ 0) (s₀ : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosSemidef)
    (θ₀ : E p) (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (J : ℕ → E p →L[ℝ] E p)
    (hJ : ∀ᶠ n in atTop, (operatorMatrix p (J n)).PosSemidef)
    (hmatch : ∀ ε > 0, ∀ᶠ n in atTop, ∃ K ∈ diameterInformationRegion s₀,
      hilbertSchmidtNorm (J n - K) ≤ ε)
    (risk : ℕ → ℝ≥0∞)
    (hb : ∀ᶠ n in atTop, ENNReal.ofReal (finiteInverseLoss W
      (operatorMatrix p (fisherInformation
        (π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).score) +
        privacyInformationScale n (ρ n) • operatorMatrix p (J n))) ≤ risk n) :
    privateEfficiencyConstant s₀ W ≤
      liminf (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2) * risk n) atTop := by
  let P := fun n => operatorMatrix p (fisherInformation
    (π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).score)
  have hP : ∀ n, (P n).PosDef := fun n =>
    (π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).fisher_posDef
  have hbudget : ∀ᶠ n in atTop, n ≠ 0 ∧ 0 < ρ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), privacyBudget_eventually_positive ρ hτ] with n hn hρn
    exact ⟨hn.ne', hρn⟩
  have hpos : ∀ᶠ n in atTop,
      (operatorMatrix p (J n) + (privacyInformationScale n (ρ n))⁻¹ • P n).PosDef := by
    filter_upwards [hbudget, hJ] with n hn hJn
    exact Matrix.PosDef.posSemidef_add hJn ((hP n).smul (inv_pos.mpr (privacyInformationScale_pos hn.1 hn.2)))
  apply privateEfficiencyConstant_le_risk_liminf s₀ W hW J hmatch
    (fun n => (privacyInformationScale n (ρ n))⁻¹ • P n)
    (π.privateNormalized_fisher_tendsto hp θ₀ R ρ hR hρ hτ) hpos
    (fun n => privacyRiskFactor (ρ n)) (privacyRiskFactor_sequence_tendsto ρ hρ hτ)
    (Eventually.of_forall fun n => privacyRiskFactor_nonneg (ρ n))
    (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2) * risk n)
  filter_upwards [hbudget, hJ, hb] with n hn hJn hbn
  rw [← privacyRate_sq_div_informationScale hn.1 hn.2]
  exact scaled_finiteInverse_bound W (P n) (operatorMatrix p (J n)) (hP n) hJn
    (privacyInformationScale_pos hn.1 hn.2) (privacyLocalRate n (ρ n)) (risk n) hbn
end FormalDP
end

end

section

/-! The local minimax outer quantifiers in `subsec:matrix-local-lower`.
The finite private-experiment information bounds remain explicit inputs. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
namespace SmoothPrior
variable {p : ℕ}

/-- The constructed prior assigns full mass to the manuscript's local parameter window. -/
theorem localSequence_ae_mem_window (π : SmoothPrior p) (hp : p ≠ 0)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (θ₀ : E p) (R τ : ℕ → ℝ≥0)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hτ : Tendsto (fun n => (τ n : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, ∀ᵐ θ ∂(π.localSequence θ₀ R τ n).law,
      θ ∈ localParameterWindow θ₀ (R n) (τ n) := by
  filter_upwards [π.localSequence_support_window hp hs θ₀ R τ hR hτ] with n hn
  exact prior_ae_mem_of_tsupport_subset (π.localSequence θ₀ R τ n).density
    (π.localSequence θ₀ R τ n).measurable hn

/-- From finite inverse Bayes bounds for every private estimator sequence to the actual
local minimax liminf. The information sequence may depend on the estimator sequence;
no uniform convergence or attainment of the minimax infimum is assumed. -/
theorem privateMinimax_liminf {X : Type*} [MeasurableSpace X]
    (P : E p → Measure X) {μ : Measure X} [IsProbabilityMeasure μ]
    (π : SmoothPrior p) (hp : p ≠ 0)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (s₀ : Score μ p) (W : E p →L[ℝ] E p) (hW : (operatorMatrix p W).PosSemidef)
    (θ₀ : E p) (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρnonneg : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hExperiment : ∀ K : ∀ n, {K : EstimatorKernel X n p // IsZCDP K (ρ n)},
      ∃ J : ℕ → E p →L[ℝ] E p,
        (∀ᶠ n in atTop, (operatorMatrix p (J n)).PosSemidef) ∧
        (∀ ε > 0, ∀ᶠ n in atTop, ∃ A ∈ diameterInformationRegion s₀,
          hilbertSchmidtNorm (J n - A) ≤ ε) ∧
        (∀ᶠ n in atTop, ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
          (operatorMatrix p (fisherInformation
            (π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).score) +
            privacyInformationScale n (ρ n) • operatorMatrix p (J n))) ≤
          ∫⁻ θ, iidQuadraticRisk P id (K n).val W θ
            ∂(π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).law)) :
    privateEfficiencyConstant s₀ (operatorMatrix p W) ≤ liminf (fun n =>
      ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
        privateMinimaxRisk P id n (ρ n) W
          (localParameterWindow θ₀ (R n) (privacyPriorRate n (ρ n)))) atTop := by
  apply privateMinimax_liminf_of_bayes_sequences P id ρ hρnonneg W
    (fun n => localParameterWindow θ₀ (R n) (privacyPriorRate n (ρ n)))
    (fun n => privacyLocalRate n (ρ n)^2)
    (fun n => (π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).law)
    (π.localSequence_ae_mem_window hp hs θ₀ R _ hR hτ)
  intro K
  obtain ⟨J, hJ, hm, hb⟩ := hExperiment K
  exact π.privateBayesRisk_liminf hp s₀ (operatorMatrix p W) hW θ₀ R ρ hR hρ hτ
    J hJ hm (fun n => ∫⁻ θ, iidQuadraticRisk P id (K n).val W θ
      ∂(π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).law) hb
end SmoothPrior
end FormalDP
end

end

section

/-! Actual kernel experiments: pointwise private Fisher contraction, local information
stability and support DQM imply the Bayes risk limit. No average information field,
finite Bayes inequality or measurable selection is supplied as an assumption. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
namespace SmoothPrior
variable {p : ℕ}

/-- The complete actual-experiment Bayes limit, allowing sample-size-dependent output spaces.
Joint score measurability and support DQM remain model obligations; the normalized field,
its integrability, its average, and the finite inverse bound are derived here. -/
theorem privateExperiment_bayesRisk_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (π : SmoothPrior p) (hp : p ≠ 0)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (s₀ : Score μ p) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (θ₀ : E p) (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0))
    (S : E p → Set (E p →L[ℝ] E p)) (hbase : S θ₀ = diameterInformationRegion s₀)
    (hstability : ∀ ε > 0, ∃ δ > 0, ∀ θ, dist θ θ₀ ≤ δ → ∀ J ∈ S θ,
      ∃ A ∈ S θ₀, hilbertSchmidtNorm (J - A) < ε)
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
    privateEfficiencyConstant s₀ (operatorMatrix p W) ≤ liminf (fun n =>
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
  have hcompact : IsCompact (S θ₀) := by rw [hbase]; exact diameterInformationRegion_isCompact s₀
  have hconv : Convex ℝ (S θ₀) := by rw [hbase]; exact diameterInformationRegion_convex s₀
  have havg := local_averageInformation_eventually_matching S θ₀ hcompact hconv hstability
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
  apply π.privateBayesRisk_liminf hp s₀ (operatorMatrix p W)
    ((operatorMatrix_posSemidef_iff W).mpr hW) θ₀ R ρ hR hρ hτ
    (fun n => ∫ θ, J n θ ∂(πn n).law) hPSD
  · intro ε hε
    exact (havg ε hε).mono fun n hn => by simpa only [hbase] using hn.2
  · filter_upwards [hscale, hD] with n hn hd
    have hb := (πn n).vanTrees_weighted (K n) (s n) (hm n).aestronglyMeasurable
      hn.1 hd (T n) (hT n) W hW
    change ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation (πn n).score) +
        c n • operatorMatrix p (∫ θ, J n θ ∂(πn n).law))) ≤ _
    rw [← hn.2]
    exact hb

/-- Actual iid release laws turn the kernel-experiment limit into the defined private minimax
bound. It suffices to construct jointly measurable support-DQM experiments for each sequence
of private estimators; no finite risk, Bayes inequality or optimizer is required. -/
theorem privateExperiments_minimax_liminf
    {X : Type*} [MeasurableSpace X] (P : E p → Measure X) (θ₀ : E p)
    [IsProbabilityMeasure (P θ₀)] (s₀ : Score (P θ₀) p)
    (π : SmoothPrior p) (hp : p ≠ 0)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρnonneg : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0))
    (S : E p → Set (E p →L[ℝ] E p)) (hbase : S θ₀ = diameterInformationRegion s₀)
    (hstability : ∀ ε > 0, ∃ δ > 0, ∀ θ, dist θ θ₀ ≤ δ → ∀ J ∈ S θ,
      ∃ B ∈ S θ₀, hilbertSchmidtNorm (J - B) < ε)
    (hExperiment : ∀ A : ∀ n, {A : EstimatorKernel X n p // IsZCDP A (ρ n)},
      ∃ K : ℕ → Kernel (E p) (E p), (∀ n, IsMarkovKernel (K n)) ∧
      ∃ s : ∀ n θ, Score (K n θ) p,
        (∀ n, Measurable (fun z : E p × E p => (s n z.1).toFun z.2)) ∧
        (∃ ν : ℕ → Measure (E p), ∀ᶠ n in atTop, ∀ θ ∈ tsupport
          (fun θ => ((π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).density θ : ℝ)),
          Nonempty (KernelDQMAt (ν n) (K n) (s n θ).toFun θ)) ∧
        (∀ᶠ n in atTop,
          ∀ᵐ θ ∂(π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).law,
          ∃ J ∈ S θ, fisherInformation (s n θ) = privacyInformationScale n (ρ n) • J) ∧
        (∀ᶠ n in atTop,
          ∀ᵐ θ ∂(π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).law,
          K n θ = (A n).val.kernel ∘ₘ iidLaw (P θ) n)) :
    privateEfficiencyConstant s₀ (operatorMatrix p W) ≤ liminf (fun n =>
      ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
        privateMinimaxRisk P id n (ρ n) W
          (localParameterWindow θ₀ (R n) (privacyPriorRate n (ρ n)))) atTop := by
  apply privateMinimax_liminf_of_bayes_sequences P id ρ hρnonneg W
    (fun n => localParameterWindow θ₀ (R n) (privacyPriorRate n (ρ n)))
    (fun n => privacyLocalRate n (ρ n)^2)
    (fun n => (π.localSequence θ₀ R (fun n => privacyPriorRate n (ρ n)) n).law)
    (π.localSequence_ae_mem_window hp hs θ₀ R _ hR hτ)
  intro A
  obtain ⟨K, hK, s, hm, ⟨ν, hD⟩, hr, hl⟩ := hExperiment A
  letI : ∀ n, IsMarkovKernel (K n) := hK
  have hb := π.privateExperiment_bayesRisk_liminf hp hs s₀ W hW θ₀ R ρ hR hρ hτ
    hlocal S hbase hstability K s hm ν hD hr (fun _ => id) (fun _ => measurable_id)
  apply hb.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hl] with n hn
  apply le_of_eq
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hn] with θ hθ
  rw [iidQuadraticRisk_output, hθ]
  rfl
end SmoothPrior
end FormalDP
end

end

section

/-! Privacy-dominated local minimax lower bound from a dominated DQM model and
L¹-continuity of the density-weighted score. Manuscript: `thm:matrix-local-lower`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The actual local minimax lower bound, with all priors, private output models, jointly
measurable scores, information averages and finite Bayes bounds constructed internally.
Only base-point L¹ score-density continuity is needed; no Fisher invertibility is imposed. -/
theorem privateLocal_minimax_lower (hp : p ≠ 0) (θ₀ : U)
    (hL1 : ContinuousAt (fun θ : U =>
      (densityWeightedScore_integrable (M.density θ.val) (M.measurable_density θ) (M.score θ)).toL1
        (densityWeightedScore (M.density θ.val) (M.score θ))) θ₀)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρnonneg : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    privateEfficiencyConstant (M.score θ₀) (operatorMatrix p W) ≤ liminf (fun n =>
      ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
        privateMinimaxRisk (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id
          n (ρ n) W (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop := by
  classical
  obtain ⟨π, hs⟩ := exists_smoothPrior_unitCube p
  let S := fun θ => diameterInformationRegion (M.score (domainRetraction U θ₀ θ))
  have hbase : S θ₀.val = diameterInformationRegion (M.score θ₀) := by
    exact congrArg (fun θ : U => diameterInformationRegion (M.score θ))
      (domainRetraction_coe θ₀ θ₀)
  have hstable : ∀ ε > 0, ∃ δ > 0, ∀ θ, dist θ θ₀.val ≤ δ → ∀ J ∈ S θ,
      ∃ B ∈ S θ₀.val, hilbertSchmidtNorm (J - B) < ε := by
    letI : Nonempty X := nonempty_of_isProbabilityMeasure
      (μ.withDensity (fun x => (M.density θ₀.val x : ℝ≥0∞)))
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := density_diameterInformationRegion_closedBall_matching
      (fun θ : U => M.density θ.val) M.measurable_density M.score hL1
      (Classical.choice (inferInstance : Nonempty X)) hε
    refine ⟨δ, hδ, ?_⟩
    intro θ hθ J hJ
    rw [hbase]
    by_cases ht : θ ∈ U
    · have he : domainRetraction U θ₀ θ = ⟨θ, ht⟩ := domainRetraction_coe θ₀ ⟨θ, ht⟩
      change J ∈ diameterInformationRegion (M.score (domainRetraction U θ₀ θ)) at hJ
      rw [he] at hJ
      exact hd ⟨θ, ht⟩ hθ J hJ
    · have he : domainRetraction U θ₀ θ = θ₀ := by simp [domainRetraction, ht]
      change J ∈ diameterInformationRegion (M.score (domainRetraction U θ₀ θ)) at hJ
      rw [he] at hJ
      exact ⟨J, hJ, by simpa using hε⟩
  apply π.privateExperiments_minimax_liminf
    (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) θ₀.val (M.score θ₀)
    hp hs W hW R ρ hρnonneg hR hρ hτ hlocal S hbase hstable
  intro A
  let ν := fun n => (((iidLaw μ n).toFinite ⊗ₘ (A n).val.kernel).map Prod.snd)
  have hex (n : ℕ) := M.exists_privateIIDOutput_information (A n).val θ₀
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
  refine ⟨fun n => (N n).extendedKernel θ₀, fun n => inferInstance,
    fun n => (N n).extendedScore θ₀, fun n => (N n).extendedScore_measurable θ₀ (hm n),
    ⟨ν, ?_⟩, ?_, ?_⟩
  · filter_upwards [hsupport] with n hn
    intro θ hθ
    exact (N n).extendedKernel_dqmAt_exists θ₀ ⟨θ, hn hθ⟩
  · exact Eventually.of_forall fun n => Eventually.of_forall fun θ =>
      (hInfo n (ρ n) (hρnonneg n) (A n).property (domainRetraction U θ₀ θ)).1
  · filter_upwards [hsupport] with n hn
    filter_upwards [prior_ae_mem_of_tsupport_subset
      (π.localSequence θ₀.val R (fun n => privacyPriorRate n (ρ n)) n).density
      (π.localSequence θ₀.val R (fun n => privacyPriorRate n (ρ n)) n).measurable hn] with θ hθ
    rw [(N n).extendedKernel_law θ₀ ⟨θ, hθ⟩]
    exact hl n ⟨θ, hθ⟩

/-- Manuscript `thm:matrix-local-lower` under the actual dominated DQM and L¹-C¹ model
assumptions. Local score-density continuity and information stability are derived. -/
theorem privateLocal_minimax_lower_of_C1 (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρnonneg : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    privateEfficiencyConstant (M.score θ₀) (operatorMatrix p W) ≤ liminf (fun n =>
      ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
        privateMinimaxRisk (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id
          n (ρ n) W (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop := by
  by_cases hp : p = 0
  · subst p
    have hzero : operatorMatrix 0 W = 0 := by
      ext i
      exact Fin.elim0 i
    rw [hzero, privateEfficiencyConstant_zero_weight]
    exact bot_le
  · exact M.privateLocal_minimax_lower hp θ₀ (M.continuous_densityScore_of_C1 hC1).continuousAt
      W hW R ρ hρnonneg hR hρ hτ hlocal
end FormalDP.DQMDensityModel
end

end

namespace FormalDP.DQMDensityModel
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)
/-- Manuscript `cor:euclidean-trace-lower`, with the original local window and
all nonnegative budget terms retained. -/
theorem privateLocal_minimax_trace_lower_of_C1 (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (hΓ : 0 < traceInformationEnvelope (M.score θ₀))
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρnonneg : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    ENNReal.ofReal ((p : ℝ)^2 / (2 * traceInformationEnvelope (M.score θ₀))) ≤
      liminf (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
        privateMinimaxRisk (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id
          n (ρ n) (ContinuousLinearMap.id ℝ (E p))
          (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop := by
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := by
    change LinearMap.toMatrix _ _ LinearMap.id = _
    exact LinearMap.toMatrix_id _
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E p)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hl := M.privateLocal_minimax_lower_of_C1 θ₀ hC1 _ hW R ρ hρnonneg hR hρ hτ hlocal
  rw [hid] at hl
  exact (privateEfficiencyConstant_one_lower_of_trace (M.score θ₀) hΓ).trans hl
end FormalDP.DQMDensityModel
