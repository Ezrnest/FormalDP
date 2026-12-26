import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetRelease
import FormalDP.PrivateStatistics.Risk.ProfileNoise

/-!
# Actual finite-budget empirical-mean release

The statistic is chosen independently of the unknown population law. Its
empirical mean receives the raw finite-budget noise divided by the sample
size: the normalized noise is therefore scaled by `dpTau` inverse. Zero sample
size and zero total budget use a fixed entire release.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X]

/-- The scalar query in [-1/2,1/2], in the one-dimensional action coordinates. -/
def dpUnitScalarStatistic (f : X → ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1 / 2) : UnitDiameterStatistic X (E 1) where
  toFun := fun x => scalarE1 (f x)
  measurable_toFun := scalarE1_measurable.comp hf
  diameter_le := by
    intro x y
    change ‖f x • EuclideanSpace.basisFun (Fin 1) ℝ 0 -
      f y • EuclideanSpace.basisFun (Fin 1) ℝ 0‖ ≤ 1
    rw [← sub_smul, norm_smul,
      (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0,
      Real.norm_eq_abs, mul_one]
    linarith [(abs_sub (f x) (f y)).trans (add_le_add (hb x) (hb y))]

theorem dpUnitScalarStatistic_mean (f : X → ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1 / 2) (P : Measure X) :
    (∫ x, (dpUnitScalarStatistic f hf hb).toFun x ∂P) = scalarE1 (∫ x, f x ∂P) := by
  exact integral_smul_const _ _

theorem dpUnitScalarStatistic_trace (f : X → ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1 / 2) (P : Measure X) [IsProbabilityMeasure P] :
    Matrix.trace (statisticCovarianceMatrix (dpUnitScalarStatistic f hf hb) P) =
      variance f P := by
  unfold Matrix.trace Matrix.diag statisticCovarianceMatrix
  simp only [operatorMatrix_apply, statisticCovariance_quadratic_eq_variance,
    EuclideanSpace.inner_basisFun_real]
  simp [dpUnitScalarStatistic, scalarE1, EuclideanSpace.basisFun_apply]

theorem dpUnitScalarStatistic_variance_le (f : X → ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1 / 2) (P : Measure X) [IsProbabilityMeasure P] :
    variance f P ≤ 1 / 4 := by
  have h := variance_le_sq_of_bounded
    (ae_of_all P (fun x => abs_le.mp (hb x))) hf.aemeasurable
  norm_num at h ⊢
  exact h

/-- Add the actual finite-budget noise divided by `n` to an empirical mean.
The noise object is gamma-normalized, so its output scale is `1/(n*gamma)`. -/
def dpFiniteBudgetMeanMechanism (Φ : UnitDiameterStatistic X (E 1))
    (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Mechanism X (E 1) n :=
  if n = 0 ∨ dpGamma ε δ = 0 then
    Mechanism.deterministic (fun _ => 0) measurable_const
  else ((dpFiniteBudgetNormalizedNoise ε δ hε hδ).scaledNoise
    (dpTau n ε δ)⁻¹).mechanism (empiricalMean Φ n) (empiricalMean_measurable Φ n)

theorem dpFiniteBudgetMeanMechanism_of_positive_scale
    (Φ : UnitDiameterStatistic X (E 1)) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ =
      ((dpFiniteBudgetNormalizedNoise ε δ hε hδ).scaledNoise
        (dpTau n ε δ)⁻¹).mechanism (empiricalMean Φ n) (empiricalMean_measurable Φ n) := by
  simp [dpFiniteBudgetMeanMechanism, hn.ne', hγ]

/-- The raw mean release is a rescaling of the gamma-normalized scalar
release. This identifies the actual mechanism used in privacy and risk. -/
theorem dpFiniteBudgetMeanMechanism_eq_postprocess
    (Φ : UnitDiameterStatistic X (E 1)) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ =
      ((dpFiniteBudgetNormalizedNoise ε δ hε hδ).mechanism
        (fun S => dpTau n ε δ • empiricalMean Φ n S)
        ((empiricalMean_measurable Φ n).const_smul (dpTau n ε δ))).postprocess
          (fun z : E 1 => (dpTau n ε δ)⁻¹ • z) (by fun_prop) := by
  have hτ : dpTau n ε δ ≠ 0 := (dpTau_pos_of_pos hn hε hδ hγ).ne'
  rw [← FiniteDimensionalCenteredNoise.scaledNoise_mechanism_eq_postprocess]
  have he : (fun S : Dataset X n => (dpTau n ε δ)⁻¹ •
      (dpTau n ε δ • empiricalMean Φ n S)) = empiricalMean Φ n := by
    funext S
    rw [smul_smul, inv_mul_cancel₀ hτ, one_smul]
  simpa only [he] using dpFiniteBudgetMeanMechanism_of_positive_scale Φ hn hε hδ hγ


/-- The actual empirical-mean mechanism satisfies its original privacy budgets
at every sample size, including the empty sample and the doubly zero budget. -/
theorem dpFiniteBudgetMeanMechanism_isApproxDP
    (Φ : UnitDiameterStatistic X (E 1)) (n : ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ) ε δ := by
  by_cases hz : n = 0 ∨ dpGamma ε δ = 0
  · simp only [dpFiniteBudgetMeanMechanism, ite_eq_left hz]
    exact isApproxDP_constant 0 ε δ hε hδ
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => hz (Or.inl h))
  have hγ : dpGamma ε δ ≠ 0 := fun h => hz (Or.inr h)
  rw [dpFiniteBudgetMeanMechanism_eq_postprocess Φ hn hε hδ hγ]
  apply IsApproxDP.postprocess
  let q : Dataset X n → ℝ := fun S => dpTau n ε δ * (empiricalMean Φ n S) 0
  have hq : Measurable q := by
    have heval : Measurable (fun z : E 1 => z 0) := by fun_prop
    exact (heval.comp (empiricalMean_measurable Φ n)).const_mul (dpTau n ε δ)
  have hid : (fun S => scalarE1 (q S)) =
      (fun S => dpTau n ε δ • empiricalMean Φ n S) := by
    funext S
    apply PiLp.ext
    intro i
    fin_cases i
    simp [q, scalarE1, EuclideanSpace.basisFun_apply]
  have hτ : 0 < dpTau n ε δ := dpTau_pos_of_pos hn hε hδ hγ
  have hsens : ∀ S T, Adjacent S T → |q S - q T| ≤ dpGamma ε δ := by
    intro S T hST
    have hcoord : |(empiricalMean Φ n S) 0 - (empiricalMean Φ n T) 0| ≤ (n : ℝ)⁻¹ := by
      have hh := PiLp.norm_apply_le (empiricalMean Φ n S - empiricalMean Φ n T) 0
      have hh' : |(empiricalMean Φ n S) 0 - (empiricalMean Φ n T) 0| ≤
          ‖empiricalMean Φ n S - empiricalMean Φ n T‖ := by
        simpa [Real.norm_eq_abs] using hh
      exact hh'.trans (empiricalMean_adjacent_sensitivity Φ hST)
    dsimp [q]
    rw [← mul_sub, abs_mul, abs_of_pos hτ]
    calc
      _ ≤ dpTau n ε δ * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hcoord hτ.le
      _ = dpGamma ε δ := by
        unfold dpTau
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
  have hp := dpFiniteBudgetNormalizedNoise_isApproxDP_of_gamma_sensitivity hε hδ hγ q hq hsens
  simpa only [hid] using hp

/-- The same actual mechanism has an exact sampling-plus-noise risk. -/
theorem dpFiniteBudgetMeanMechanism_squaredRisk
    (Φ : UnitDiameterStatistic X (E 1)) (P : Measure X) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 2)) =
      ENNReal.ofReal (Matrix.trace (statisticCovarianceMatrix Φ P) / n +
        (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2) := by
  rw [dpFiniteBudgetMeanMechanism_of_positive_scale Φ hn hε hδ hγ,
    FiniteDimensionalCenteredNoise.empiricalMean_noise_squaredRisk _ _ _ _ hn]
  simp [div_eq_mul_inv, inv_pow, mul_comm]

/-- A fixed affine readout of the original finite-budget empirical-mean release. -/
def dpFiniteBudgetAffineMeanMechanism (Φ : UnitDiameterStatistic X (E 1))
    (center : E 1) (c : ℝ) (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    Mechanism X (E 1) n :=
  (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ).postprocess
    (fun z => center + c • z) (by fun_prop)

theorem dpFiniteBudgetAffineMeanMechanism_isApproxDP
    (Φ : UnitDiameterStatistic X (E 1)) (center : E 1) (c : ℝ)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (dpFiniteBudgetAffineMeanMechanism Φ center c n ε δ hε hδ) ε δ :=
  IsApproxDP.postprocess _ (dpFiniteBudgetMeanMechanism_isApproxDP Φ n hε hδ) _ _

/-- The same affine release has the exact three-term risk at every positive
sample size and nonzero total budget; the affine slope may be zero. -/
theorem dpFiniteBudgetAffineMeanMechanism_squaredRisk
    (Φ : UnitDiameterStatistic X (E 1)) (center a : E 1) (c : ℝ)
    (P : Measure X) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (dpFiniteBudgetAffineMeanMechanism Φ center c n ε δ hε hδ)
      (iidLaw P n) (fun z => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      ENNReal.ofReal (c ^ 2 * Matrix.trace (statisticCovarianceMatrix Φ P) / n +
        c ^ 2 * (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2 +
        ‖a - center - c • (∫ x, Φ.toFun x ∂P)‖ ^ 2) := by
  rw [dpFiniteBudgetAffineMeanMechanism, mechanismRisk_postprocess _ _ _ _ _ (by fun_prop)]
  rw [dpFiniteBudgetMeanMechanism_of_positive_scale Φ hn hε hδ hγ]
  simpa only [Function.comp_def, mul_pow, inv_pow, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using
    (dpFiniteBudgetNormalizedNoise ε δ hε hδ).empiricalMean_affine_noise_squaredRisk
      (dpTau n ε δ)⁻¹ c P Φ hn center a

/-- The interval-projected version of the actual noisy empirical mean. -/
def dpFiniteBudgetProjectedMeanMechanism (Φ : UnitDiameterStatistic X (E 1))
    (l r : ℝ) (hlr : l ≤ r) (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    Mechanism X (E 1) n :=
  (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ).postprocess
    (scalarIntervalProjection l r hlr) (scalarIntervalProjection_measurable l r hlr)

theorem dpFiniteBudgetProjectedMeanMechanism_isApproxDP
    (Φ : UnitDiameterStatistic X (E 1)) (l r : ℝ) (hlr : l ≤ r)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (dpFiniteBudgetProjectedMeanMechanism Φ l r hlr n ε δ hε hδ) ε δ :=
  IsApproxDP.postprocess _ (dpFiniteBudgetMeanMechanism_isApproxDP Φ n hε hδ) _ _

/-- Projection keeps the original privacy budgets and cannot increase risk
when the true mean lies in the target interval. -/
theorem dpFiniteBudgetProjectedMeanMechanism_squaredRisk_le
    (Φ : UnitDiameterStatistic X (E 1)) (P : Measure X) [IsProbabilityMeasure P]
    (l r : ℝ) (hlr : l ≤ r) (hmean : (∫ x, Φ.toFun x ∂P) 0 ∈ Set.Icc l r)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (dpFiniteBudgetProjectedMeanMechanism Φ l r hlr n ε δ hε hδ)
      (iidLaw P n) (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 2)) ≤
      ENNReal.ofReal (Matrix.trace (statisticCovarianceMatrix Φ P) / n +
        (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2) := by
  have hcoord : scalarE1 ((∫ x, Φ.toFun x ∂P) 0) = ∫ x, Φ.toFun x ∂P := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [scalarE1, EuclideanSpace.basisFun_apply]
  have h := mechanismRisk_scalarIntervalProjection_le
    (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ) (iidLaw P n)
    l r ((∫ x, Φ.toFun x ∂P) 0) hlr hmean
  rw [hcoord, dpFiniteBudgetMeanMechanism_squaredRisk Φ P hn hε hδ hγ] at h
  exact h

/-- The manuscript normalization splits exact risk into its sampling and
privacy-noise weights. -/
theorem dpFiniteBudgetMeanMechanism_normalized_squaredRisk
    (Φ : UnitDiameterStatistic X (E 1)) (P : Measure X) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    (dpSigmaSq n ε δ)⁻¹ * (mechanismRisk
      (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 2))).toReal =
    dpSamplingShare n ε δ * Matrix.trace (statisticCovarianceMatrix Φ P) +
      (1 - dpSamplingShare n ε δ) *
        (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment := by
  rw [dpFiniteBudgetMeanMechanism_squaredRisk Φ P hn hε hδ hγ,
    ENNReal.toReal_ofReal (add_nonneg
      (div_nonneg (statisticCovarianceMatrix_posSemidef Φ).trace_nonneg (Nat.cast_nonneg n))
      (div_nonneg (FiniteDimensionalCenteredNoise.secondMoment_nonneg _) (sq_nonneg _)))]
  rw [← dpNoiseWeight_eq_one_sub_dpSamplingShare hn hγ]
  unfold dpSamplingShare
  ring

/-- Exact normalized squared risk along arbitrary population sequences whose
sampling variance converges. Finite transition scales include lambda zero. -/
theorem dpFiniteBudgetMeanMechanism_normalized_squaredRisk_tendsto
    (Φ : UnitDiameterStatistic X (E 1))
    (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)] {V : ℝ}
    (hV : Tendsto (fun n => Matrix.trace (statisticCovarianceMatrix Φ (P n))) atTop (𝓝 V))
    (ε δ : ℕ → ℝ) {κ l : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    Tendsto (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹ * (mechanismRisk
      (dpFiniteBudgetMeanMechanism Φ n (ε n) (δ n) (hε n) (hδ n)) (iidLaw (P n) n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P n‖ ^ 2))).toReal) atTop
      (𝓝 ((l * V + scalarProfileMoment κ) / (1 + l))) := by
  have hs := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hl
  have hw := dpNoiseWeight_tendsto_of_lambda ε δ hε hδ hγ hl
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto
    ε δ hε hδ hγ hε0 hshare hκ hκ1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hN
  have hlim := (hs.mul hV).add (hw.mul hN)
  have ht : l / (1 + l) * V + 1 / (1 + l) *
      scalarProfileMoment κ =
      (l * V + scalarProfileMoment κ) / (1 + l) := by ring
  rw [ht] at hlim
  apply hlim.congr'
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  rw [dpFiniteBudgetMeanMechanism_normalized_squaredRisk Φ (P n) hn (hε n) (hδ n) hgn,
    dpNoiseWeight_eq_one_sub_dpSamplingShare hn hgn]

/-- At the sampling endpoint the normalized noise contribution vanishes, for
the very same estimator and budget family. -/
theorem dpFiniteBudgetMeanMechanism_normalized_squaredRisk_tendsto_sampling
    (Φ : UnitDiameterStatistic X (E 1))
    (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)] {V : ℝ}
    (hV : Tendsto (fun n => Matrix.trace (statisticCovarianceMatrix Φ (P n))) atTop (𝓝 V))
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹ * (mechanismRisk
      (dpFiniteBudgetMeanMechanism Φ n (ε n) (δ n) (hε n) (hδ n)) (iidLaw (P n) n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P n‖ ^ 2))).toReal) atTop (𝓝 V) := by
  have hgp : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) :=
    hγ.mono (fun n hn => dpGamma_pos_of_ne_zero (hε n) (hδ n) hn)
  have hs := dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ hgp hl
  have hw := dpNoiseWeight_tendsto_zero_of_lambda_atTop ε δ hε hδ hgp hl
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto
    ε δ hε hδ hγ hε0 hshare hκ hκ1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hN
  have hlim := (hs.mul hV).add (hw.mul hN)
  simp only [one_mul, zero_mul, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  rw [dpFiniteBudgetMeanMechanism_normalized_squaredRisk Φ (P n) hn (hε n) (hδ n) hgn,
    dpNoiseWeight_eq_one_sub_dpSamplingShare hn hgn]

end FormalDP
