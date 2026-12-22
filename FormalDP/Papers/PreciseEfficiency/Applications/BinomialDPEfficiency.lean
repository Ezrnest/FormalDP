import FormalDP.PrivateStatistics.Risk.ProfileSliceReduction
import FormalDP.Papers.PreciseEfficiency.Applications.BinomialDPRisk
import FormalDP.Papers.PreciseEfficiency.Applications.BinomialDPGaussian
import FormalDP.Papers.PreciseEfficiency.Applications.BinomialDPConditional
import FormalDP.Papers.PreciseEfficiency.Applications.ScalarDP
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.AllRegime
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CountPartitionRisk

/-!
# The actual Binomial model and its canonical DP minimax constant

The center score norm, original parameter windows, and both endpoint values
are derived from the actual Binomial DQM model. A recoverable four-cell
observation identifies the canonical constant with the original full Gaussian
count experiment (`eq:conditional-count-risk`, `prop:binomial-transition`).
Actual minimax attainment, full-input slice averaging, and the Gaussian
residual-risk obstruction prove the strict positive-finite-regime lower bound.
The query-class optimum remains an upper bound on the full constant.
The full conditional-noise class has an attained residual-risk minimum,
giving the exact source formula `eq:binomial-residual-risk`.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP

/-- The actual Binomial model at success probability one half. -/
def binomialDPCentral : CentralL1DensityModel (Measure.count : Measure ℕ) binomialThreeDomain :=
  binomialThreeDQM.toCentralL1 binomialThreeCenter

theorem binomialDPCentral_law (θ : binomialThreeDomain) :
    binomialDPCentral.modelLaw θ = binomialThreeLaw (binomialThreeRealParameter θ) :=
  binomialThreeDQM_law θ

theorem binomialDPCentral_centerLaw : binomialDPCentral.centerLaw = binomialThreeCenterLaw :=
  binomialThreeDQM_law binomialThreeCenter

theorem binomialDPCentral_score (x : ℕ) :
    binomialDPCentral.score x = binomialThreeScore.toFun x :=
  binomialThreeParametricScore_center x

theorem binomialDPCentral_identifiable :
    Function.Injective (dpAmbientScoreMap binomialDPCentral.centerLaw binomialDPCentral.score
      (binomialDPCentral.score_integrable.integrable (by norm_num)) binomialDPCentral.score_centered) :=
  dpAmbientScoreMap_injective_of_fisher_pos _ (binomialThreeDQM.score binomialThreeCenter)
    ((operatorMatrix_posDef_iff _).mp (binomialThreeDQM_fisher_posDef _))

/-- The manuscript norm in the original success-probability units. -/
theorem binomialDPCentral_score_norm (h : E 1) :
    ‖binomialDPCentral.scoreHalfTangentCoordinate h‖ = (3/2)*|h 0| := by
  rw [CentralL1DensityModel.oneDimensional_score_norm]
  have hunit : ‖binomialDPCentral.scoreHalfTangentCoordinate (scalarE1 1)‖ = 3/2 := by
    rw [CentralL1DensityModel.scoreHalfTangentCoordinate_norm]
    change (∫ x, |⟪binomialDPCentral.score x, scalarE1 1⟫| ∂binomialDPCentral.centerLaw) / 2 = _
    rw [binomialDPCentral_centerLaw]
    simp_rw [binomialDPCentral_score]
    have he (x : ℕ) : |⟪binomialThreeScore.toFun x, scalarE1 1⟫| = ‖binomialThreeScore.toFun x‖ := by
      simp [binomialThreeScore, scalarE1, inner_smul_left, norm_smul, Real.norm_eq_abs]
    simp_rw [he]
    rw [binomialThreeScore_normMean]
  rw [hunit]
  ring

/-- Minimum global sensitivity at the center, with arbitrary scalar target derivative. -/
theorem binomialDPCentral_sensitivity (a : E 1 →L[ℝ] ℝ) :
    binomialDPCentral.scalarDPSensitivity a = (2/3)*|a (scalarE1 1)| := by
  rw [CentralL1DensityModel.scalarDPSensitivity_oneDimensional _ binomialDPCentral_identifiable a,
    binomialDPCentral_score_norm]
  simp [scalarE1, EuclideanSpace.basisFun_apply]
  ring

/-- The canonical full-mechanism DP constant of the actual Binomial model. -/
def binomialDPModelConstant (κ : ℝ) (lam : ℝ≥0∞) : ℝ≥0∞ :=
  binomialThreeDQM.allRegimeEfficiencyConstant binomialThreeCenter κ lam
    (ContinuousLinearMap.id ℝ (E 1)) (ContinuousLinearMap.id ℝ (E 1))

private theorem binomialDP_unitWeight_pos : PositiveDefinite (ContinuousLinearMap.id ℝ (E 1)) := by
  refine ⟨by simp, fun h hh => ?_⟩
  exact real_inner_self_pos.mpr hh

/-- The full canonical privacy endpoint, not merely the query-class endpoint. -/
theorem binomialDPModelConstant_zero {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) :
    binomialDPModelConstant κ 0 = ENNReal.ofReal (4*scalarProfileMoment κ/9) := by
  rw [binomialDPModelConstant, DQMDensityModel.allRegimeEfficiencyConstant_zero _ _
    ((operatorMatrix_posDef_iff _).mp (binomialThreeDQM_fisher_posDef _)) _ _
    binomialDP_unitWeight_pos hk0 hk1]
  let a : E 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he : (fun h : E 1 => scalarE1 (a h)) = ⇑(ContinuousLinearMap.id ℝ (E 1)) := by
    funext h
    apply PiLp.ext
    intro i
    fin_cases i
    simp [a, scalarE1, EuclideanSpace.basisFun_apply]
  have hh := binomialDPCentral.scalarDP_ambient_constant binomialDPCentral_identifiable a hk0 hk1
  rw [he, binomialDPCentral_sensitivity] at hh
  have ha : a (scalarE1 1) = 1 := by simp [a, scalarE1, EuclideanSpace.basisFun_apply]
  rw [ha] at hh
  norm_num at hh
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4/9)] at hh
  convert hh using 1 <;> try rfl
  congr 1
  ring

/-- Actual Fisher information at the Binomial center. -/
theorem binomialDP_fisher_center :
    operatorMatrix 1 (fisherInformation (binomialThreeDQM.score binomialThreeCenter)) =
      (12 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [binomialThreeDQM_fisher, binomialThreeParametricScore_fisher, map_smul]
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  rw [hid]
  norm_num [binomialThreeRealParameter, binomialThreeCenter]

/-- The full canonical sampling endpoint equals inverse Fisher information. -/
theorem binomialDPModelConstant_top (κ : ℝ) :
    binomialDPModelConstant κ ∞ = ENNReal.ofReal (1/12) := by
  rw [binomialDPModelConstant, DQMDensityModel.allRegimeEfficiencyConstant_top, binomialDP_fisher_center]
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  have hj : rectangularOperatorMatrix (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  norm_num [hid, hj, Matrix.inv_smul, Matrix.trace_smul]

/-- Infinity is the actual limit of the finite canonical constants. -/
theorem binomialDPModelConstant_sampling_tendsto {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) :
    Tendsto (fun lam : ℝ≥0 => binomialDPModelConstant κ lam) atTop
      (𝓝 (ENNReal.ofReal (1/12))) := by
  have hh := binomialThreeDQM.allRegimeEfficiencyConstant_sampling_tendsto binomialThreeCenter
    ((operatorMatrix_posDef_iff _).mp (binomialThreeDQM_fisher_posDef _))
    (ContinuousLinearMap.id ℝ (E 1)) (ContinuousLinearMap.id ℝ (E 1))
    binomialDP_unitWeight_pos hk0 hk1
  change Tendsto (fun lam : ℝ≥0 => binomialDPModelConstant κ lam) atTop
    (𝓝 (binomialDPModelConstant κ ∞)) at hh
  simpa only [binomialDPModelConstant_top] using hh

/-- The original physical window on the actual open Binomial model. -/
def binomialDPModelWindow (r : ℝ) : Set binomialThreeDomain :=
  {θ | |θ.val 0-1/2| ≤ r}

/-- The model's q₀ window is exactly the stated success-probability interval. -/
theorem binomialDPModelWindow_eq_scoreWindow (R σ : ℝ) (hσ : 0 < σ) :
    {θ : binomialThreeDomain | θ.val ∈
      (fun h => binomialThreeCenter.val + σ • h) ''
        {h | ‖binomialDPCentral.scoreHalfTangentCoordinate h‖ ≤ (3/2)*R}} =
    binomialDPModelWindow (R*σ) := by
  ext θ
  constructor
  · rintro ⟨h, hh, he⟩
    simp only [mem_setOf_eq, binomialDPCentral_score_norm] at hh
    have hc := congrArg (fun z : E 1 => z 0) he
    change 1/2+σ*(h 0) = θ.val 0 at hc
    change |θ.val 0-1/2| ≤ R*σ
    rw [← hc, add_sub_cancel_left, abs_mul, abs_of_pos hσ]
    nlinarith
  · intro hθ
    have hθ' : |θ.val 0-1/2| ≤ R*σ := hθ
    refine ⟨scalarE1 ((θ.val 0-1/2)/σ), ?_, ?_⟩
    · simp only [mem_setOf_eq, binomialDPCentral_score_norm]
      have hc : (scalarE1 ((θ.val 0-1/2)/σ)) 0 = (θ.val 0-1/2)/σ := by
        simp [scalarE1, EuclideanSpace.basisFun_apply]
      rw [hc]
      rw [abs_div, abs_of_pos hσ]
      have hb := (div_le_iff₀ hσ).mpr hθ'
      linarith
    · apply PiLp.ext
      intro i
      fin_cases i
      simp [binomialThreeCenter, scalarE1, EuclideanSpace.basisFun_apply]
      field_simp
      ring

/-- The canonical full-class constant is a lower bound on every diverging
physical window for every original-budget private estimator sequence. -/
theorem binomialDPModelConstant_le_sequence_liminf
    (N : ∀ n, EstimatorKernel ℕ n 1) (ε δ R : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hN : ∀ n, IsApproxDP (N n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hl : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hR : Tendsto R atTop atTop) :
    binomialDPModelConstant κ lam ≤ liminf (fun n =>
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ => binomialThreeLaw (binomialThreeRealParameter θ))
          Subtype.val (N n) (ContinuousLinearMap.id ℝ (E 1))
          (binomialDPModelWindow (R n*Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop := by
  have hR' : Tendsto (fun n => (3/2 : ℝ)*R n) atTop atTop :=
    hR.const_mul_atTop (by norm_num)
  have hh := binomialThreeDQM.allRegime_q0_sequence_liminf binomialThreeCenter
    ((operatorMatrix_posDef_iff _).mp (binomialThreeDQM_fisher_posDef _)) N
    id (ContinuousLinearMap.id ℝ (E 1)) (hasFDerivAt_id _) _ binomialDP_unitWeight_pos
    ε δ hε hδ hN hτ lam hl hk _ hR'
  change binomialDPModelConstant κ lam ≤ liminf (fun n =>
    ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk binomialDPCentral.modelLaw Subtype.val (N n)
        (ContinuousLinearMap.id ℝ (E 1))
        {θ : binomialThreeDomain | θ.val ∈
          (fun h => binomialThreeCenter.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
            {h | ‖binomialDPCentral.scoreHalfTangentCoordinate h‖ ≤ (3/2)*R n}}) atTop at hh
  apply hh.trans_eq
  apply Filter.liminf_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hs : 0 < dpSigmaSq n (ε n) (δ n) := by
    unfold dpSigmaSq
    exact add_pos_of_pos_of_nonneg (inv_pos.mpr (by exact_mod_cast hn)) (sq_nonneg _)
  rw [binomialDPModelWindow_eq_scoreWindow _ _ (Real.sqrt_pos.mpr hs)]
  congr 2
  exact funext binomialDPCentral_law

/-- The estimator infimum remains inside each finite-sample risk. -/
theorem binomialDPModelConstant_le_minimax_liminf
    (ε δ R : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hl : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hR : Tendsto R atTop atTop) :
    binomialDPModelConstant κ lam ≤ liminf (fun n =>
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk (fun θ => binomialThreeLaw (binomialThreeRealParameter θ))
          Subtype.val n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          (binomialDPModelWindow (R n*Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop := by
  apply (approxDPMinimax_liminf_iff_sequences _ _ ε δ hε hδ _ _ _ _).mpr
  intro N
  exact binomialDPModelConstant_le_sequence_liminf (fun n => (N n).val) ε δ R hε hδ
    (fun n => (N n).property) hτ lam hl hk hR

/-- The same projected release evaluated on the open model is bounded by its
already proved risk on the full closed parameter interval. -/
theorem binomialDPMechanism_modelRisk_le
    (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2)) (r : ℝ) (n : ℕ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    worstCaseQuadraticRisk (fun θ => binomialThreeLaw (binomialThreeRealParameter θ))
      Subtype.val (binomialDPMechanism a ha n ε δ hε hδ)
      (ContinuousLinearMap.id ℝ (E 1)) (binomialDPModelWindow r) ≤
      binomialDPWindowRisk a ha r n ε δ hε hδ := by
  apply iSup_le
  intro θ
  let p : Icc (0 : ℝ) 1 := ⟨θ.val.val 0, θ.val.property.1.le, θ.val.property.2.le⟩
  have hp : p ∈ binomialDPWindow r := θ.property
  apply le_iSup_of_le (⟨p, hp⟩ : binomialDPWindow r)
  have he : θ.val.val = scalarE1 p.val := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [p, scalarE1, EuclideanSpace.basisFun_apply]
  change mechanismRisk _ (iidLaw (binomialThreeLaw _) n)
    (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) θ.val.val) ≤ _
  rw [he]
  apply le_of_eq
  congr 1
  funext z
  simp [quadraticLoss]

/-- A cubic-bias-admissible window exists for every consistent common scale.
Its selection is used only to identify a numerical constant, not to weaken
any of the arbitrary-window risk statements. -/
theorem binomialDP_exists_admissible_window (ε δ : ℕ → ℝ)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n => dpSigmaSq n (ε n) (δ n)*R n^3) atTop (𝓝 0) := by
  have hs := dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ
  have hQ (j : ℕ) : ∀ᶠ n in atTop,
      dpSigmaSq n (ε n) (δ n)*((j : ℝ)+1)^3 ≤ 1/((j : ℝ)+1) := by
    have hz : Tendsto (fun n => dpSigmaSq n (ε n) (δ n)*((j : ℝ)+1)^3) atTop (𝓝 0) := by
      simpa using hs.mul_const (((j : ℝ)+1)^3)
    exact (hz.eventually_lt_const (by positivity : (0 : ℝ) < 1/((j : ℝ)+1))).mono (fun _ h => h.le)
  obtain ⟨k, hk, hd⟩ := exists_eventual_diagonal _ hQ
  refine ⟨fun n => (k n : ℝ)+1, (tendsto_natCast_atTop_atTop.comp hk).atTop_add tendsto_const_nhds, ?_⟩
  apply squeeze_zero' (Eventually.of_forall (fun n => by unfold dpSigmaSq; positivity)) hd
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk

/-- The optimal scalar query bounds the actual canonical full-mechanism
constant at every finite λ, including zero and both privacy-share endpoints. -/
theorem binomialDPModelConstant_le_queryBound {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (lam : ℝ≥0) :
    binomialDPModelConstant κ lam ≤ ENNReal.ofReal (binomialDPQueryBound lam (scalarProfileMoment κ)) := by
  by_cases hz : lam = 0
  · subst lam
    simp only [ENNReal.coe_zero, binomialDPModelConstant_zero hk0 hk1,
      NNReal.coe_zero, binomialDPQueryBound_zero (scalarProfileMoment_pos hk0 hk1), le_refl]
  have hl0 : 0 < (lam : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hz : 0 < lam)
  obtain ⟨ε, δ, hε, hδ, _, hg, ht, hk, hl⟩ := exists_finite_transition_budget_sequence hk0 hk1 hl0
  obtain ⟨R, hR, hB⟩ := binomialDP_exists_admissible_window ε δ ht
  have hε0 := ((dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hg).1
  let a := binomialDPOptimalQueryScale lam (scalarProfileMoment κ)
  have ha := binomialDPOptimalQueryScale_mem lam.property (scalarProfileMoment_pos hk0 hk1)
  let N := fun n => binomialDPOptimalMechanism lam κ lam.property hk0 hk1 n (ε n) (δ n) (hε n) (hδ n)
  have hN : ∀ n, IsApproxDP (N n) (ε n) (δ n) := fun n =>
    binomialDPOptimalMechanism_isApproxDP _ _ _ _ _ _ (hε n) (hδ n)
  have hlim := binomialDPOptimalMechanism_windowRisk_tendsto ε δ R lam.property hk0 hk1
    hε hδ hε0 hk hl ht hR hB
  have hlow := binomialDPModelConstant_le_sequence_liminf N ε δ R hε hδ hN ht lam
    (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.tendsto_ofReal hl) hk hR
  apply hlow.trans
  apply (liminf_le_liminf (Eventually.of_forall (fun n => mul_le_mul' le_rfl
    (binomialDPMechanism_modelRisk_le a ha _ n (hε n) (hδ n))))
    (by isBoundedDefault) (by isBoundedDefault)).trans_eq
  exact hlim.liminf_eq

/-- The actual original-budget minimax risk is bounded above by the same
prescribed query on every cubic-bias-admissible expanding window. -/
theorem binomialDPModel_minimax_limsup_le_queryBound
    (ε δ R : ℕ → ℝ) {κ l : ℝ} (hl0 : 0 ≤ l) (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hbias : Tendsto (fun n => dpSigmaSq n (ε n) (δ n)*R n^3) atTop (𝓝 0)) :
    limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ => binomialThreeLaw (binomialThreeRealParameter θ))
        Subtype.val n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
        (binomialDPModelWindow (R n*Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop ≤
      ENNReal.ofReal (binomialDPQueryBound l (scalarProfileMoment κ)) := by
  have hlim := binomialDPOptimalMechanism_windowRisk_tendsto ε δ R hl0 hk0 hk1
    hε hδ hε0 hk hl hτ hR hbias
  rw [← hlim.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  apply Eventually.of_forall
  intro n
  apply mul_le_mul' le_rfl
  exact (approxDPMinimaxRisk_le _ _ _
    (binomialDPOptimalMechanism_isApproxDP l κ hl0 hk0 hk1 n (hε n) (hδ n)) _ _).trans
    (binomialDPMechanism_modelRisk_le _ _ _ n (hε n) (hδ n))

/-- Exact privacy-endpoint minimax for the actual model, on every stated
cubic-bias window. The infimum ranges over all globally DP estimators. -/
theorem binomialDPModel_private_minimax_tendsto
    (ε δ R : ℕ → ℝ) {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hbias : Tendsto (fun n => dpSigmaSq n (ε n) (δ n)*R n^3) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ => binomialThreeLaw (binomialThreeRealParameter θ))
        Subtype.val n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
        (binomialDPModelWindow (R n*Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop
      (𝓝 (ENNReal.ofReal (4*scalarProfileMoment κ/9))) := by
  have hlow := binomialDPModelConstant_le_minimax_liminf ε δ R hε hδ hτ 0
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hl) hk hR
  rw [binomialDPModelConstant_zero hk0 hk1] at hlow
  have hu := binomialDPModel_minimax_limsup_le_queryBound ε δ R (le_refl 0) hk0 hk1
    hε hδ hε0 hk hl hτ hR hbias
  rw [binomialDPQueryBound_zero (scalarProfileMoment_pos hk0 hk1)] at hu
  exact tendsto_of_le_liminf_of_limsup_le hlow hu (by isBoundedDefault) (by isBoundedDefault)

/-- The same prescribed sign-query release attains the full privacy-endpoint
minimax value on the actual open Binomial model. -/
theorem binomialDPOptimalMechanism_private_modelRisk_tendsto
    (ε δ R : ℕ → ℝ) {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hbias : Tendsto (fun n => dpSigmaSq n (ε n) (δ n)*R n^3) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk (fun θ => binomialThreeLaw (binomialThreeRealParameter θ))
        Subtype.val (binomialDPOptimalMechanism 0 κ (le_refl 0) hk0 hk1 n
          (ε n) (δ n) (hε n) (hδ n)) (ContinuousLinearMap.id ℝ (E 1))
        (binomialDPModelWindow (R n*Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop
      (𝓝 (ENNReal.ofReal (4*scalarProfileMoment κ/9))) := by
  have hmin := binomialDPModel_private_minimax_tendsto ε δ R hk0 hk1 hε hδ hε0 hk hl hτ hR hbias
  have hmax := binomialDPOptimalMechanism_windowRisk_tendsto ε δ R (le_refl 0) hk0 hk1
    hε hδ hε0 hk hl hτ hR hbias
  rw [binomialDPQueryBound_zero (scalarProfileMoment_pos hk0 hk1)] at hmax
  apply tendsto_of_le_liminf_of_limsup_le _ _ (by isBoundedDefault) (by isBoundedDefault)
  · rw [← hmin.liminf_eq]
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    exact Eventually.of_forall (fun n => mul_le_mul' le_rfl (approxDPMinimaxRisk_le _ _ _
      (binomialDPOptimalMechanism_isApproxDP 0 κ (le_refl 0) hk0 hk1 n (hε n) (hδ n)) _ _))
  · rw [← hmax.limsup_eq]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    exact Eventually.of_forall (fun n => mul_le_mul' le_rfl
      (binomialDPMechanism_modelRisk_le _ _ _ n (hε n) (hδ n)))

/-- The statistical part of the full-class lower bound. This is not the
source's sharper, strict sampling-plus-privacy lower bound. -/
theorem binomialDPModelConstant_fisher_lower {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (lam : ℝ≥0) (hl : 0 < lam) :
    ENNReal.ofReal ((lam : ℝ)/(12*(1+(lam : ℝ)))) ≤ binomialDPModelConstant κ lam := by
  have hh := binomialThreeDQM.canonicalProjective_fisher_lower binomialThreeCenter
    ((operatorMatrix_posDef_iff _).mp (binomialThreeDQM_fisher_posDef _))
    (ContinuousLinearMap.id ℝ (E 1)) (ContinuousLinearMap.id ℝ (E 1))
    binomialDP_unitWeight_pos hk0 hk1 lam hl
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  have hj : rectangularOperatorMatrix (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  dsimp only at hh
  unfold binomialDPModelConstant
  rw [DQMDensityModel.allRegimeEfficiencyConstant_coe]
  rw [binomialDP_fisher_center] at hh
  norm_num [hid, hj, Matrix.inv_smul, Matrix.trace_smul] at hh
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (lam : ℝ)/(1+(lam : ℝ)))] at hh
  convert hh using 1 <;> try rfl
  congr 1
  field_simp

/-- Finite canonical values are positive throughout the privacy shares. -/
theorem binomialDPModelConstant_pos {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (lam : ℝ≥0) : 0 < binomialDPModelConstant κ lam := by
  by_cases hz : lam = 0
  · subst lam
    rw [ENNReal.coe_zero, binomialDPModelConstant_zero hk0 hk1]
    exact ENNReal.ofReal_pos.mpr (by positivity [scalarProfileMoment_pos hk0 hk1])
  have hl : 0 < lam := pos_iff_ne_zero.mpr hz
  have hlR : 0 < (lam : ℝ) := by exact_mod_cast hl
  exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < (lam : ℝ)/(12*(1+(lam : ℝ))))).trans_le
    (binomialDPModelConstant_fisher_lower hk0 hk1 lam hl)

/-- Finiteness comes from the actual query release, not an assumption that
all feasible kernels have finite risk. -/
theorem binomialDPModelConstant_ne_top {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (lam : ℝ≥0) : binomialDPModelConstant κ lam ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (binomialDPModelConstant_le_queryBound hk0 hk1 lam)

/-- The actual center derivative of the complete four-cell observation, in
the three nonbaseline coordinates. -/
theorem binomialDPCentral_countDerivative :
    binomialDPCentral.partitionDerivative binomialThreeCell binomialThreeCell_measurable =
      binomialThreeCountDerivative := by
  classical
  apply ContinuousLinearMap.ext
  intro h
  apply PiLp.ext
  intro i
  rw [CentralL1DensityModel.partitionDerivative_apply, binomialDPCentral_centerLaw,
    ← integral_indicator (binomialThreeCell_measurable (measurableSet_singleton _)),
    binomialThreeCenter_integral]
  simp only [binomialDPCentral_score, binomialThreeScore, inner_smul_left,
    EuclideanSpace.basisFun_inner, binomialThreeScoreValue,
    binomialThreeCountDerivative_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> norm_num [binomialThreeCell, Set.indicator, Fin.ext_iff] <;> simp <;> ring

/-- Restoring the baseline gives exactly the source column
`(3/4) (-1,-1,1,1)`, in the category order 0,1,2,3. -/
theorem binomialDPCountDerivative_full (h : E 1) (a : Option (Fin 3)) :
    (countStateCenteredEmbedding (binomialThreeCountDerivative h)).val a =
      (3/4) * (if binomialThreeCellDecode a ≤ 1 then -1 else 1) * h 0 := by
  cases a with
  | none =>
      simp [countStateCenteredEmbedding, binomialThreeCountDerivative_apply,
        binomialThreeCellDecode, Fin.sum_univ_succ]
      ring
  | some i =>
      fin_cases i <;> norm_num [countStateCenteredEmbedding, binomialThreeCountDerivative_apply,
        binomialThreeCellDecode] <;> ring

/-- The literal Gaussian count input in the manuscript: all four coordinates
sum to zero, with the half-L¹ replacement metric. No ancillary direction is
discarded. -/
def binomialDPCountInput (lam : ℝ≥0) (h : E 1) :
    ProbabilityMeasure (CountChannelCentered (Option (Fin 3))) :=
  (countStateLimitLaw (categoricalCountCovarianceFactor binomialThreeCategoricalCenter)
    lam (Real.sqrt (1 + (lam : ℝ))) (binomialThreeCountDerivative h)).map
      countStateCenteredEmbedding_measurable.aemeasurable

/-- The full Gaussian count experiment is a location family along the
original model line, in the normalized parameter units of the minimax value. -/
theorem binomialDPCountInput_eq_map_center (lam : ℝ≥0) (h : E 1) :
    (binomialDPCountInput lam h : Measure (CountChannelCentered (Option (Fin 3)))) =
      (binomialDPCountInput lam 0 : Measure (CountChannelCentered (Option (Fin 3)))).map
        (fun x => (Real.sqrt (1+(lam : ℝ)) • binomialDPCountModelLine) (h 0) + x) := by
  have hh : scalarE1 (h 0) = h := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [scalarE1, EuclideanSpace.basisFun_apply]
  simp only [binomialDPCountInput, ProbabilityMeasure.toMeasure_map, countStateLimitLaw,
    translatedCategoricalGaussianLaw_coe, map_zero, smul_zero, zero_add, Measure.map_id']
  rw [Measure.map_map countStateCenteredEmbedding_measurable (by fun_prop),
    Measure.map_map (by fun_prop) countStateCenteredEmbedding_measurable]
  congr 1
  funext x
  simp only [Function.comp_def, countStateCenteredEmbedding_add,
    countStateCenteredEmbedding_smul, smul_apply,
    binomialDPCountModelLine_apply, hh]

/-- The full finite Gaussian configuration value `C^{bin}_{κ,λ}`, with all
globally feasible profile kernels and all local parameter directions. -/
def binomialDPCountConstant (κ : ℝ) (lam : ℝ≥0) : ℝ≥0∞ :=
  dpExpandingWindowValue κ (binomialDPCountInput lam)
    (fun h z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h z) Set.univ

/-- The original finite Gaussian configuration and the actual-model canonical
constant coincide, including λ=0 and κ=0,1. -/
theorem binomialDPCountConstant_eq_model {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (lam : ℝ≥0) : binomialDPCountConstant κ lam = binomialDPModelConstant κ lam := by
  have hdecode : ∀ᵐ x ∂binomialDPCentral.centerLaw,
      binomialThreeCellDecode (binomialThreeCell x) = x := by
    rw [binomialDPCentral_centerLaw]
    exact binomialThreeCellDecode_ae
  have hlaw : binomialDPCentral.centerLaw.map binomialThreeCell =
      categoricalLaw binomialThreeCategoricalCenter := by
    rw [binomialDPCentral_centerLaw]
    exact binomialThreeCell_centerLaw
  let A := dpAmbientScoreMap binomialDPCentral.centerLaw binomialDPCentral.score
    (binomialDPCentral.score_integrable.integrable (by norm_num)) binomialDPCentral.score_centered
  have he := binomialDPCentral.canonicalProjectiveConstant_eq_countValue_of_recoverable
    binomialThreeCell binomialThreeCell_measurable binomialThreeCellDecode hdecode
    binomialThreeCategoricalCenter hlaw A hk0 hk1 lam
    (ContinuousLinearMap.id ℝ (E 1)) (ContinuousLinearMap.id ℝ (E 1)) binomialDP_unitWeight_pos
  rw [binomialDPCentral_countDerivative] at he
  unfold binomialDPModelConstant
  rw [DQMDensityModel.allRegimeEfficiencyConstant_coe]
  exact he.symm

/-- The privacy endpoint in the original finite-configuration representation. -/
theorem binomialDPCountConstant_zero {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) :
    binomialDPCountConstant κ 0 = ENNReal.ofReal (4*scalarProfileMoment κ/9) := by
  rw [binomialDPCountConstant_eq_model hk0 hk1]
  exact binomialDPModelConstant_zero hk0 hk1

/-- The finite configuration values genuinely converge to inverse Fisher
information as the sampling share tends to one. -/
theorem binomialDPCountConstant_sampling_tendsto {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) :
    Tendsto (binomialDPCountConstant κ) atTop (𝓝 (ENNReal.ofReal (1/12))) := by
  simp_rw [show binomialDPCountConstant κ =
    (fun lam : ℝ≥0 => binomialDPModelConstant κ lam) from
      funext (binomialDPCountConstant_eq_model hk0 hk1)]
  exact binomialDPModelConstant_sampling_tendsto hk0 hk1

/-- The previously verified original query release bounds the unrestricted
finite Gaussian configuration value. -/
theorem binomialDPCountConstant_le_queryBound {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (lam : ℝ≥0) :
    binomialDPCountConstant κ lam ≤ ENNReal.ofReal (binomialDPQueryBound lam (scalarProfileMoment κ)) := by
  rw [binomialDPCountConstant_eq_model hk0 hk1]
  exact binomialDPModelConstant_le_queryBound hk0 hk1 lam

/-- The unrestricted original finite count configuration has an actual
minimizing profile kernel. This does not yet assert equivariance of that
minimizer; no kernel or attainment certificate is supplied by the caller. -/
theorem binomialDPCountConstant_attained {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (lam : ℝ≥0) :
    ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) (E 1),
      dpExpandingWindowRisk κ K (binomialDPCountInput lam)
        (fun h z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h z) Set.univ =
          binomialDPCountConstant κ lam := by
  have hf : binomialDPCountConstant κ lam ≠ ∞ := by
    rw [binomialDPCountConstant_eq_model hk0 hk1]
    exact binomialDPModelConstant_ne_top hk0 hk1 lam
  exact dpExpandingWindow_value_attained_quadratic κ hk0 hk1 (fun h : E 1 => h)
    (ContinuousLinearMap.id ℝ (E 1)) binomialDP_unitWeight_pos (binomialDPCountInput lam) hf

/-- The original normalized input is exactly the product Gaussian experiment
in efficient/ancillary coordinates, restored to the full count space. -/
theorem binomialDPCountInput_gaussianLaw (lam : ℝ≥0) (h : E 1) :
    (binomialDPCountInput lam h : Measure (CountChannelCentered (Option (Fin 3)))) =
      (binomialDPCountGaussianLaw lam (Real.sqrt (1+(lam : ℝ))*h 0)).map
        binomialDPCountCoordinateEquiv.symm := by
  change (countStateLimitLaw (categoricalCountCovarianceFactor binomialThreeCategoricalCenter)
    lam (Real.sqrt (1+(lam : ℝ))) (binomialThreeCountDerivative h) : Measure (E 3)).map
      countStateCenteredEmbedding = _
  exact binomialDPCount_gaussianLaw lam _ h

/-- At positive λ the original count input has full support in the original
half-L¹ topology; both ancillary directions remain in this support. -/
theorem binomialDPCountInput_isOpenPosMeasure {lam : ℝ≥0} (hlam : 0 < lam) (h : E 1) :
    (binomialDPCountInput lam h : Measure (CountChannelCentered (Option (Fin 3)))).IsOpenPosMeasure := by
  rw [binomialDPCountInput_gaussianLaw]
  letI := binomialDPCountGaussianLaw_isOpenPosMeasure hlam (Real.sqrt (1+(lam : ℝ))*h 0)
  exact binomialDPCountCoordinateEquiv.symm.continuous.isOpenPosMeasure_map
    binomialDPCountCoordinateEquiv.symm.surjective

/-- The source's rescaled action has the exact sampling-plus-residual risk
under the same original count input used in the canonical constant. -/
theorem binomialDPCountInput_equivariantRisk
    {κ : ℝ} (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (hK : BinomialDPCountEquivariant K) (lam : ℝ≥0) (h : E 1) :
    (∫⁻ x, ∫⁻ z : ℝ, ENNReal.ofReal ((z-Real.sqrt (1+(lam : ℝ))*h 0)^2)
      ∂K.kernel x ∂(binomialDPCountInput lam h : Measure (CountChannelCentered (Option (Fin 3))))) =
      ((lam/12 : ℝ≥0) : ℝ≥0∞) +
        ∫⁻ r : E 2, ∫⁻ z : ℝ, ENNReal.ofReal (z^2)
          ∂binomialDPCountResidualLaw K r ∂binomialDPAncillaryGaussianLaw lam := by
  rw [binomialDPCountInput_gaussianLaw]
  exact binomialDPCount_equivariantGaussianRisk K hK lam _

/-- Strictness now applies to the actual Gaussian count input, at every
parameter, for any equivariant feasible kernel. -/
theorem binomialDPCountInput_equivariantRisk_strict
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (hK : BinomialDPCountEquivariant K) {lam : ℝ≥0} (hlam : 0 < lam) (h : E 1) :
    ENNReal.ofReal ((lam : ℝ)/12+4*scalarProfileMoment κ/9) <
      ∫⁻ x, ∫⁻ z : ℝ, ENNReal.ofReal ((z-Real.sqrt (1+(lam : ℝ))*h 0)^2)
        ∂K.kernel x ∂(binomialDPCountInput lam h : Measure (CountChannelCentered (Option (Fin 3)))) := by
  rw [binomialDPCountInput_gaussianLaw]
  exact binomialDPCount_equivariantGaussianRisk_strict hκ hκ1 K hK hlam _

/-- Projection to the scalar action preserves the exact normalized point risk,
including the full Gaussian input and its ancillary coordinates. -/
theorem binomialDPCount_scalarSliceRisk {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) (E 1))
    (lam : ℝ≥0) (t : ℝ) :
    ProfileKernel.sliceLocationRisk
      (K.postprocess (fun z : E 1 => z 0) (by fun_prop))
      (Real.sqrt (1+(lam : ℝ)) • binomialDPCountModelLine)
      (binomialDPCountInput lam 0 : Measure (CountChannelCentered (Option (Fin 3)))) t
      (fun z => ENNReal.ofReal (z^2)) =
    dpExpandingWindowPointRisk κ K (binomialDPCountInput lam)
      (fun h z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h z) (scalarE1 t) := by
  have hq (z : E 1) :
      quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 t) z =
        ENNReal.ofReal ((z 0-t)^2) := by
    simp [quadraticLoss, EuclideanSpace.norm_sq_eq, scalarE1, EuclideanSpace.basisFun_apply]
  have hmeas : Measurable (fun x => ∫⁻ z, ENNReal.ofReal ((z 0-t)^2) ∂K.kernel x) :=
    Measurable.lintegral_kernel (by fun_prop)
  unfold dpExpandingWindowPointRisk
  simp_rw [hq]
  rw [Measure.lintegral_bind K.kernel.aemeasurable (by fun_prop),
    binomialDPCountInput_eq_map_center lam (scalarE1 t), lintegral_map hmeas (by fun_prop)]
  rw [show scalarE1 t 0 = t by simp [scalarE1, EuclideanSpace.basisFun_apply]]
  unfold ProfileKernel.sliceLocationRisk
  apply lintegral_congr
  intro x
  rw [ProfileKernel.postprocess_kernel, lintegral_map
    (show Measurable (fun z : ℝ => ENNReal.ofReal ((z-t)^2)) by fun_prop) (by fun_prop)]


/-- An actual equivariant full-count kernel attains a center risk no greater
than the rescaled unrestricted minimax value. No equivariant minimizer is
assumed: it is constructed from attainment and slice averaging. -/
theorem binomialDPCountConstant_equivariantRisk_le {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    ∃ A : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ,
      BinomialDPCountEquivariant A ∧
      (∫⁻ x, ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂A.kernel x
        ∂(binomialDPCountInput lam 0 : Measure (CountChannelCentered (Option (Fin 3))))) ≤
          ENNReal.ofReal (1+(lam : ℝ)) * binomialDPCountConstant κ lam := by
  obtain ⟨K, hK⟩ := binomialDPCountConstant_attained hκ hκ1 lam
  let L : ℝ := Real.sqrt (1+(lam : ℝ))
  have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hLs : L^2 = 1+(lam : ℝ) := Real.sq_sqrt (by positivity)
  let P := binomialDPCountInput lam 0
  letI : Measure.IsOpenPosMeasure (P : Measure (CountChannelCentered (Option (Fin 3)))) :=
    binomialDPCountInput_isOpenPosMeasure hlam 0
  let Kscalar := K.postprocess (fun z : E 1 => z 0) (by fun_prop)
  have hc : binomialDPCountConstant κ lam ≠ ∞ := by
    rw [binomialDPCountConstant_eq_model hκ hκ1]
    exact binomialDPModelConstant_ne_top hκ hκ1 lam
  have hbound : (⨆ t : ℝ, ProfileKernel.sliceLocationRisk Kscalar
      (L • binomialDPCountModelLine) (P : Measure (CountChannelCentered (Option (Fin 3)))) t
      (fun z => ENNReal.ofReal (z^2))) ≤ binomialDPCountConstant κ lam := by
    apply iSup_le
    intro t
    rw [binomialDPCount_scalarSliceRisk]
    rw [← hK]
    exact dpExpandingWindowPointRisk_le_risk (Set.mem_univ (scalarE1 t))
  obtain ⟨A, heq, hrisk⟩ := ProfileKernel.exists_equivariant_of_finite_sliceRisk
    Kscalar (L • binomialDPCountModelLine) P hκ hκ1 _ hc hbound
  let R := A.postprocess (fun z : ℝ => L*z) (by fun_prop)
  refine ⟨R, binomialDPCountEquivariant_of_scaled_slice A hL.ne' heq, ?_⟩
  have hzero := (le_iSup (fun t => ProfileKernel.sliceLocationRisk A
    (L • binomialDPCountModelLine) (P : Measure (CountChannelCentered (Option (Fin 3)))) t
    (fun z => ENNReal.ofReal (z^2))) 0).trans hrisk
  simp only [ProfileKernel.sliceLocationRisk, map_zero, zero_add, sub_zero] at hzero
  have hmoment :
      (∫⁻ x, ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂R.kernel x ∂(P : Measure _)) =
        ENNReal.ofReal (L^2) *
          ∫⁻ x, ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂A.kernel x ∂(P : Measure _) := by
    simp only [R, ProfileKernel.postprocess_kernel]
    simp_rw [lintegral_map (show Measurable (fun z : ℝ => ENNReal.ofReal (z^2)) by fun_prop)
      (show Measurable (fun z : ℝ => L*z) by fun_prop), mul_pow,
      ENNReal.ofReal_mul (sq_nonneg L)]
    simp_rw [lintegral_const_mul _ (show Measurable (fun z : ℝ => ENNReal.ofReal (z^2)) by fun_prop)]
    exact lintegral_const_mul _ (Measurable.lintegral_kernel (by fun_prop))
  rw [hmoment, hLs]
  exact mul_le_mul_right hzero _


/-- The manuscript's strict sampling-plus-privacy lower bound for the full
Binomial configuration value, including both privacy-share endpoints. -/
theorem binomialDPCountConstant_strict_lower {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    ENNReal.ofReal (((lam : ℝ)/12+4*scalarProfileMoment κ/9)/(1+(lam : ℝ))) <
      binomialDPCountConstant κ lam := by
  obtain ⟨A, heq, hbound⟩ := binomialDPCountConstant_equivariantRisk_le hκ hκ1 hlam
  have hs : ENNReal.ofReal ((lam : ℝ)/12+4*scalarProfileMoment κ/9) <
      ∫⁻ x, ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂A.kernel x
        ∂(binomialDPCountInput lam 0 : Measure (CountChannelCentered (Option (Fin 3)))) := by
    simpa using binomialDPCountInput_equivariantRisk_strict hκ hκ1 A heq hlam 0
  have hpos : 0 < 1+(lam : ℝ) := by positivity
  rw [ENNReal.ofReal_div_of_pos hpos]
  apply (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2
  simpa only [mul_comm] using hs.trans_le hbound

/-- Strictness holds for the canonical constant of the actual Binomial model,
not just for a selected query class or an assumed equivariant competitor. -/
theorem binomialDPModelConstant_strict_lower {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    ENNReal.ofReal (((lam : ℝ)/12+4*scalarProfileMoment κ/9)/(1+(lam : ℝ))) <
      binomialDPModelConstant κ lam := by
  rw [← binomialDPCountConstant_eq_model hκ hκ1]
  exact binomialDPCountConstant_strict_lower hκ hκ1 hlam

/-- Both bounds in `eq:binomial-strict-bounds` for the unrestricted actual
model: the lower bound is strict and the explicit query value is an upper bound. -/
theorem binomialDPModelConstant_strict_bounds {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    ENNReal.ofReal (((lam : ℝ)/12+4*scalarProfileMoment κ/9)/(1+(lam : ℝ))) <
      binomialDPModelConstant κ lam ∧
    binomialDPModelConstant κ lam ≤
      ENNReal.ofReal (binomialDPQueryBound lam (scalarProfileMoment κ)) :=
  ⟨binomialDPModelConstant_strict_lower hκ hκ1 hlam,
    binomialDPModelConstant_le_queryBound hκ hκ1 lam⟩


/-- Return an unscaled effective-coordinate action to the normalized E1 action
space used in the original complete minimax value. -/
def binomialDPCountNormalizedKernel {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ) (lam : ℝ≥0) :
    ProfileKernel κ (CountChannelCentered (Option (Fin 3))) (E 1) :=
  K.postprocess (fun z : ℝ => scalarE1 (z / Real.sqrt (1+(lam : ℝ))))
    (scalarE1_measurable.comp (by fun_prop))

/-- Exact reverse action normalization, valid for arbitrary feasible kernels
and infinite quadratic risks. -/
theorem binomialDPCountNormalizedKernel_pointRisk {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (lam : ℝ≥0) (h : E 1) :
    dpExpandingWindowPointRisk κ (binomialDPCountNormalizedKernel K lam)
      (binomialDPCountInput lam)
      (fun h z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h z) h =
    (∫⁻ x, ∫⁻ z : ℝ, ENNReal.ofReal ((z-Real.sqrt (1+(lam : ℝ))*h 0)^2)
      ∂K.kernel x ∂(binomialDPCountInput lam h : Measure (CountChannelCentered (Option (Fin 3))))) /
        ENNReal.ofReal (1+(lam : ℝ)) := by
  let L : ℝ := Real.sqrt (1+(lam : ℝ))
  have hpos : 0 < 1+(lam : ℝ) := by positivity
  have hL : L ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hLs : L^2 = 1+(lam : ℝ) := Real.sq_sqrt hpos.le
  have hh : scalarE1 (h 0) = h := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [scalarE1, EuclideanSpace.basisFun_apply]
  have hq (z : ℝ) :
      quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h (scalarE1 (z/L)) =
        ENNReal.ofReal ((z-L*h 0)^2) / ENNReal.ofReal (1+(lam : ℝ)) := by
    conv_lhs => rw [← hh, quadraticLoss_scalarE1]
    rw [← ENNReal.ofReal_div_of_pos hpos]
    congr 1
    rw [← hLs]
    field_simp
  unfold dpExpandingWindowPointRisk
  rw [Measure.lintegral_bind (binomialDPCountNormalizedKernel K lam).kernel.aemeasurable
    (show AEMeasurable (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h z) _ from
      (show Measurable (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h z) by
        unfold quadraticLoss; fun_prop).aemeasurable)]
  simp only [binomialDPCountNormalizedKernel, ProfileKernel.postprocess_kernel]
  change (∫⁻ x, ∫⁻ z : E 1, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h z
    ∂((K.kernel x).map (fun z : ℝ => scalarE1 (z/L)))
    ∂(binomialDPCountInput lam h : Measure (CountChannelCentered (Option (Fin 3))))) = _
  have hi (x : CountChannelCentered (Option (Fin 3))) :
      (∫⁻ z : E 1, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h z
        ∂((K.kernel x).map (fun z : ℝ => scalarE1 (z/L)))) =
      (ENNReal.ofReal (1+(lam : ℝ)))⁻¹ *
        ∫⁻ z : ℝ, ENNReal.ofReal ((z-L*h 0)^2) ∂K.kernel x := by
    rw [lintegral_map
      (show Measurable (fun z : E 1 => quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h z) by
        unfold quadraticLoss; fun_prop)
      (show Measurable (fun z : ℝ => scalarE1 (z/L)) from
        scalarE1_measurable.comp (show Measurable (fun z : ℝ => z/L) by fun_prop))]
    simp_rw [hq, ENNReal.div_eq_inv_mul]
    exact lintegral_const_mul _ (by fun_prop)
  rw [lintegral_congr hi, lintegral_const_mul _
    (Measurable.lintegral_kernel (show Measurable (fun z : ℝ =>
      ENNReal.ofReal ((z-L*h 0)^2)) by fun_prop)), ENNReal.div_eq_inv_mul]

/-- Every equivariant kernel bounds the unrestricted value from above after
returning its action to the original scale. -/
theorem binomialDPCountConstant_le_equivariantRisk {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (hK : BinomialDPCountEquivariant K) (lam : ℝ≥0) :
    ENNReal.ofReal (1+(lam : ℝ)) * binomialDPCountConstant κ lam ≤
      ((lam/12 : ℝ≥0) : ℝ≥0∞) +
        ∫⁻ r : E 2, ∫⁻ z : ℝ, ENNReal.ofReal (z^2)
          ∂binomialDPCountResidualLaw K r ∂binomialDPAncillaryGaussianLaw lam := by
  have hpos : 0 < 1+(lam : ℝ) := by positivity
  have hu : binomialDPCountConstant κ lam ≤
      (((lam/12 : ℝ≥0) : ℝ≥0∞) +
        ∫⁻ r : E 2, ∫⁻ z : ℝ, ENNReal.ofReal (z^2)
          ∂binomialDPCountResidualLaw K r ∂binomialDPAncillaryGaussianLaw lam) /
        ENNReal.ofReal (1+(lam : ℝ)) := by
    apply (iInf_le (fun K => dpExpandingWindowRisk κ K (binomialDPCountInput lam)
      (fun h z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) h z) Set.univ)
      (binomialDPCountNormalizedKernel K lam)).trans
    apply iSup_le
    intro h
    apply iSup_le
    intro hh
    rw [binomialDPCountNormalizedKernel_pointRisk, binomialDPCountInput_equivariantRisk K hK]
  have he := (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne') (Or.inl ENNReal.ofReal_ne_top)).mp hu
  simpa only [mul_comm] using he

/-- The actual equivariant kernel has exactly the rescaled unrestricted value,
so the minimum is achieved within the full conditional-noise class. -/
theorem binomialDPCountConstant_equivariantRisk_attained {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ,
      BinomialDPCountEquivariant K ∧
      ENNReal.ofReal (1+(lam : ℝ)) * binomialDPCountConstant κ lam =
        ((lam/12 : ℝ≥0) : ℝ≥0∞) +
          ∫⁻ r : E 2, ∫⁻ z : ℝ, ENNReal.ofReal (z^2)
            ∂binomialDPCountResidualLaw K r ∂binomialDPAncillaryGaussianLaw lam := by
  obtain ⟨K, hK, hle⟩ := binomialDPCountConstant_equivariantRisk_le hκ hκ1 hlam
  have he := binomialDPCountInput_equivariantRisk K hK lam 0
  simp only [PiLp.zero_apply, mul_zero, sub_zero] at he
  rw [he] at hle
  exact ⟨K, hK, le_antisymm (binomialDPCountConstant_le_equivariantRisk K hK lam) hle⟩

/-- Integrated residual second moment of an arbitrary feasible Borel family.
Infinite moments remain admissible competitors. -/
def binomialDPConditionalNoiseRisk {κ : ℝ} (N : BinomialDPConditionalNoise κ)
    (lam : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ r : E 2, ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂N.kernel r
    ∂binomialDPAncillaryGaussianLaw lam

/-- The variational value over every family satisfying
`eq:binomial-conditional-profile`, with both ancillary coordinates retained. -/
def binomialDPConditionalNoiseValue (κ : ℝ) (lam : ℝ≥0) : ℝ≥0∞ :=
  ⨅ N : BinomialDPConditionalNoise κ, binomialDPConditionalNoiseRisk N lam

/-- The source residual-risk optimization has a genuine minimizer. Its risk
plus the independent sampling variance is exactly the rescaled full minimax
value, without centering, symmetry, or moment restrictions on competitors. -/
theorem binomialDPConditionalNoiseRisk_minimizer {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    ∃ N : BinomialDPConditionalNoise κ,
      (∀ M : BinomialDPConditionalNoise κ,
        binomialDPConditionalNoiseRisk N lam ≤ binomialDPConditionalNoiseRisk M lam) ∧
      ENNReal.ofReal (1+(lam : ℝ)) * binomialDPCountConstant κ lam =
        ((lam/12 : ℝ≥0) : ℝ≥0∞) + binomialDPConditionalNoiseRisk N lam := by
  obtain ⟨K, hK, he⟩ := binomialDPCountConstant_equivariantRisk_attained hκ hκ1 hlam
  let N := binomialDPCountConditionalNoise K hK
  have hN : ENNReal.ofReal (1+(lam : ℝ)) * binomialDPCountConstant κ lam =
      ((lam/12 : ℝ≥0) : ℝ≥0∞) + binomialDPConditionalNoiseRisk N lam := by
    simpa only [binomialDPConditionalNoiseRisk, N, binomialDPCountConditionalNoise_apply] using he
  refine ⟨N, ?_, hN⟩
  intro M
  have hM : ENNReal.ofReal (1+(lam : ℝ)) * binomialDPCountConstant κ lam ≤
      ((lam/12 : ℝ≥0) : ℝ≥0∞) + binomialDPConditionalNoiseRisk M lam := by
    simpa only [binomialDPConditionalNoiseRisk, BinomialDPConditionalNoise.residualLaw] using
      binomialDPCountConstant_le_equivariantRisk M.toProfile M.equivariant lam
  rw [hN] at hM
  exact ENNReal.le_of_add_le_add_left ENNReal.coe_ne_top hM

/-- The infimum in the conditional formulation is attained. -/
theorem binomialDPConditionalNoiseValue_attained {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    ∃ N : BinomialDPConditionalNoise κ,
      binomialDPConditionalNoiseRisk N lam = binomialDPConditionalNoiseValue κ lam := by
  obtain ⟨N, hmin, _⟩ := binomialDPConditionalNoiseRisk_minimizer hκ hκ1 hlam
  exact ⟨N, le_antisymm (le_iInf hmin) (iInf_le _ N)⟩

/-- `eq:binomial-residual-risk` for the original full count experiment. -/
theorem binomialDPCountConstant_residualValue {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    ENNReal.ofReal (1+(lam : ℝ)) * binomialDPCountConstant κ lam =
      ((lam/12 : ℝ≥0) : ℝ≥0∞) + binomialDPConditionalNoiseValue κ lam := by
  obtain ⟨N, hmin, he⟩ := binomialDPConditionalNoiseRisk_minimizer hκ hκ1 hlam
  have hv : binomialDPConditionalNoiseValue κ lam = binomialDPConditionalNoiseRisk N lam :=
    le_antisymm (iInf_le _ N) (le_iInf hmin)
  rw [hv]
  exact he

/-- The same variational identity uses the actual model's canonical constant. -/
theorem binomialDPModelConstant_residualValue {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    ENNReal.ofReal (1+(lam : ℝ)) * binomialDPModelConstant κ lam =
      ((lam/12 : ℝ≥0) : ℝ≥0∞) + binomialDPConditionalNoiseValue κ lam := by
  rw [← binomialDPCountConstant_eq_model hκ hκ1]
  exact binomialDPCountConstant_residualValue hκ hκ1 hlam

/-- Finiteness is a consequence for the minimum, not an assumption restricting
the conditional family class. -/
theorem binomialDPConditionalNoiseValue_ne_top {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ≥0} (hlam : 0 < lam) :
    binomialDPConditionalNoiseValue κ lam ≠ ∞ := by
  have hf : ((lam/12 : ℝ≥0) : ℝ≥0∞) + binomialDPConditionalNoiseValue κ lam ≠ ∞ := by
    rw [← binomialDPModelConstant_residualValue hκ hκ1 hlam]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (binomialDPModelConstant_ne_top hκ hκ1 lam)
  exact (ENNReal.add_ne_top.mp hf).2


end FormalDP
