import FormalDP.Papers.PreciseEfficiency.Setup.DPCountChannelVector
import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration
import FormalDP.Privacy.LinearProfileNoise
import FormalDP.PrivateStatistics.Risk.FinitePartitionInfluence
import FormalDP.PrivateStatistics.Risk.Minimax

/-!
# Calibrated private finite-partition influences

The actual mechanism in `lem:influence-estimator-attainment` and
`eq:sampling-influence-estimator`. Its profile channel uses the original
half-L¹ count norm. Its normalized release is identified with the actual
independent-noise estimator whose three-term risk has already been proved.
Every degenerate scale uses an explicit data-independent output.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Matrix Topology
namespace FormalDP

attribute [local instance] Classical.propDecidable

variable {X C : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {P : Measure X} {p m : ℕ}

/-- The original centered cell-count query on the whole observation space. -/
def dpPartitionInfluenceQuery (P : Measure X) (f : X → C) (n : ℕ) (η : ℝ) :
    Dataset X n → CountChannelVector C :=
  fun S => countChannelQuery η (fun b => P.real (f ⁻¹' {b})) (fun i => f (S i))

omit [Fintype C] in
theorem dpPartitionInfluenceQuery_measurable (P : Measure X) (f : X → C)
    (hf : Measurable f) (n : ℕ) (η : ℝ) :
    Measurable (dpPartitionInfluenceQuery P f n η) := by
  exact (measurable_countChannelQuery η _).comp
    (Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i)))

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Exact original-norm sensitivity, including replacements collapsed by
the cell map. -/
theorem dpPartitionInfluenceQuery_sensitivity (P : Measure X) (f : X → C)
    {n : ℕ} (η : ℝ) {S R : Dataset X n} (hSR : Adjacent S R) :
    dist (dpPartitionInfluenceQuery P f n η S)
      (dpPartitionInfluenceQuery P f n η R) ≤ |η| :=
  dist_countChannelQuery_comp_le_of_adjacent η _ f hSR

/-- The actual finite-moment profile noise for the efficient count readout. -/
def dpPartitionInfluenceNoise (s : Score P p) (f : X → C)
    (J : Matrix (Fin m) (Fin p) ℝ) (κ : ℝ) : FiniteDimensionalCenteredNoise m :=
  linearProfileNoise (CountChannelVector.readout (finitePartitionReadout s f J)) κ

/-- Feed the calibrated count query to the actual linear profile channel. -/
def dpPartitionInfluenceRaw (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (κ ε δ : ℝ) : EstimatorKernel X n m :=
  (dpPartitionInfluenceNoise s f J κ).mechanism
    (fun S => CountChannelVector.readout (finitePartitionReadout s f J)
      (dpPartitionInfluenceQuery P f n (dpCalibratedEta κ ε δ) S))
    ((CountChannelVector.readout (finitePartitionReadout s f J)).measurable.comp
      (dpPartitionInfluenceQuery_measurable P f hf n (dpCalibratedEta κ ε δ)))

/-- The raw release satisfies the original budgets on every dataset. No
positive information matrix, positive budget, or full-rank target is needed. -/
theorem dpPartitionInfluenceRaw_isApproxDP (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (dpPartitionInfluenceRaw s f hf J n κ ε δ) ε δ := by
  unfold dpPartitionInfluenceRaw dpPartitionInfluenceNoise
  rw [← linearProfileKernel_mechanism_eq_noise _ κ hκ _
    (dpPartitionInfluenceQuery_measurable P f hf n (dpCalibratedEta κ ε δ))]
  apply isApproxDP_of_profileKernel_of_calibration _ _
    (dpPartitionInfluenceQuery_measurable P f hf n (dpCalibratedEta κ ε δ)) hκ hκ1 hε hδ
  intro S R hSR
  exact (dpPartitionInfluenceQuery_sensitivity P f _ hSR).trans
    (le_of_eq (abs_of_nonneg (dpCalibratedEta_nonneg hκ hε hδ hκ1)))

/-- Normalize the actual private channel. Degenerate sample size, calibration,
or risk scale uses the constant zero output instead of a division convention. -/
def dpPartitionInfluenceNormalized (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (κ ε δ σ : ℝ) : EstimatorKernel X n m :=
  if (n : ℝ) * dpCalibratedEta κ ε δ * σ = 0 then
    Mechanism.deterministic (fun _ => 0) measurable_const
  else
    (dpPartitionInfluenceRaw s f hf J n κ ε δ).postprocess
      (fun z => ((n : ℝ) * dpCalibratedEta κ ε δ * σ)⁻¹ • z)
      (measurable_id.const_smul (((n : ℝ) * dpCalibratedEta κ ε δ * σ)⁻¹))

theorem dpPartitionInfluenceNormalized_eq_constant (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (κ ε δ σ : ℝ)
    (hzero : (n : ℝ) * dpCalibratedEta κ ε δ * σ = 0) :
    dpPartitionInfluenceNormalized s f hf J n κ ε δ σ =
      Mechanism.deterministic (fun _ => 0) measurable_const := by
  simp [dpPartitionInfluenceNormalized, hzero]

/-- All indices and all budget endpoints are covered by the same mechanism. -/
theorem dpPartitionInfluenceNormalized_isApproxDP (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (σ : ℝ)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (dpPartitionInfluenceNormalized s f hf J n κ ε δ σ) ε δ := by
  unfold dpPartitionInfluenceNormalized
  split_ifs
  · exact isApproxDP_constant 0 ε δ hε hδ
  · exact (dpPartitionInfluenceRaw_isApproxDP s f hf J n hκ hκ1 hε hδ).postprocess _ _ _

/-- Restore the original target coordinates using the same normalized release. -/
def dpPartitionInfluenceEstimator (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (κ ε δ σ : ℝ) (b : E m) :
    EstimatorKernel X n m :=
  (dpPartitionInfluenceNormalized s f hf J n κ ε δ σ).postprocess
    (fun z => b + σ • z) (by fun_prop)

theorem dpPartitionInfluenceEstimator_isApproxDP (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (σ : ℝ) (b : E m)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (dpPartitionInfluenceEstimator s f hf J n κ ε δ σ b) ε δ :=
  (dpPartitionInfluenceNormalized_isApproxDP s f hf J n σ hκ hκ1 hε hδ).postprocess _ _ _

/-- On every dataset, the original count readout equals the sum of the
efficient influences times the actual finite calibration. -/
theorem dpPartitionInfluenceQuery_readout [IsProbabilityMeasure P]
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ b, P (f ⁻¹' {b}) ≠ 0)
    (n : ℕ) (η : ℝ) (S : Dataset X n) :
    CountChannelVector.readout (finitePartitionReadout s f J)
      (dpPartitionInfluenceQuery P f n η S) =
        η • ∑ i, finitePartitionInfluence s f J (S i) := by
  rw [CountChannelVector.readout_apply]
  apply WithLp.ofLp_injective 2
  change finitePartitionReadout s f J *ᵥ
    (η • (fun b => (datasetCounts (fun i => f (S i)) b : ℝ) - n * P.real (f ⁻¹' {b}))) = _
  rw [Matrix.mulVec_smul, finitePartitionInfluence_centered_counts s f hf J hp]
  rfl

/-- The private normalized mechanism is precisely the actual independent-noise
influence release used by the finite-sample risk theorem. -/
theorem dpPartitionInfluenceNormalized_eq_release [IsProbabilityMeasure P]
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ b, P (f ⁻¹' {b}) ≠ 0)
    (n : ℕ) (κ ε δ σ : ℝ)
    (hscale : (n : ℝ) * dpCalibratedEta κ ε δ * σ ≠ 0) :
    dpPartitionInfluenceNormalized s f hf J n κ ε δ σ =
      finitePartitionInfluenceRelease s f hf J n (dpPartitionInfluenceNoise s f J κ)
        σ⁻¹ ((n : ℝ) * dpCalibratedEta κ ε δ * σ)⁻¹ := by
  have hn : (n : ℝ) ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hscale).1).1
  have hη : dpCalibratedEta κ ε δ ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hscale).1).2
  have hσ : σ ≠ 0 := (mul_ne_zero_iff.mp hscale).2
  rw [dpPartitionInfluenceNormalized, ite_eq_right hscale, dpPartitionInfluenceRaw,
    ← FiniteDimensionalCenteredNoise.scaledNoise_mechanism_eq_postprocess]
  have he : (fun S : Dataset X n => ((n : ℝ) * dpCalibratedEta κ ε δ * σ)⁻¹ •
      CountChannelVector.readout (finitePartitionReadout s f J)
        (dpPartitionInfluenceQuery P f n (dpCalibratedEta κ ε δ) S)) =
      fun S => σ⁻¹ • finitePartitionEmpiricalInfluence s f J n S := by
    funext S
    rw [dpPartitionInfluenceQuery_readout s f hf J hp, finitePartitionEmpiricalInfluence,
      smul_smul, smul_smul]
    congr 1
    field_simp
  unfold finitePartitionInfluenceRelease
  congr 1

/-- The normalized private estimator has the exact three-term finite-sample
risk under every alternative law. No covariance or risk equality is supplied. -/
theorem dpPartitionInfluenceNormalized_risk [IsProbabilityMeasure P]
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ b, P (f ⁻¹' {b}) ≠ 0)
    (Q : Measure X) [IsProbabilityMeasure Q] (n : ℕ) (κ ε δ σ : ℝ)
    (hscale : (n : ℝ) * dpCalibratedEta κ ε δ * σ ≠ 0)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (a : E m) :
    let T := finitePartitionReadout s f J
    let π := fun b => Q.real (f ⁻¹' {b})
    let π₀ := fun b => P.real (f ⁻¹' {b})
    mechanismRisk (dpPartitionInfluenceNormalized s f hf J n κ ε δ σ)
        (iidLaw Q n) (quadraticLoss W a) =
      ENNReal.ofReal ((σ⁻¹) ^ 2 * (n : ℝ)⁻¹ *
          Matrix.trace (operatorMatrix m W * (T *
            (Matrix.diagonal π - Matrix.vecMulVec π π) * T.transpose)) +
        (((n : ℝ) * dpCalibratedEta κ ε δ * σ)⁻¹) ^ 2 *
          (dpPartitionInfluenceNoise s f J κ).weightedSecondMoment W +
        ⟪a - σ⁻¹ • WithLp.toLp 2 (T *ᵥ (π - π₀)),
          W (a - σ⁻¹ • WithLp.toLp 2 (T *ᵥ (π - π₀)))⟫) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro hn; subst n; simp at hscale)
  rw [dpPartitionInfluenceNormalized_eq_release s f hf J hp n κ ε δ σ hscale]
  exact finitePartitionInfluenceRelease_risk_centered_counts s f hf J hp Q hn
    (dpPartitionInfluenceNoise s f J κ) σ⁻¹ _ W hW a

/-- The degenerate branch has the actual constant-output risk; the main
three-term formula is not extrapolated through division by zero. -/
theorem dpPartitionInfluenceNormalized_risk_of_zero
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (Q : Measure X) [IsProbabilityMeasure Q]
    (n : ℕ) (κ ε δ σ : ℝ) (hzero : (n : ℝ) * dpCalibratedEta κ ε δ * σ = 0)
    (W : E m →L[ℝ] E m) (a : E m) :
    mechanismRisk (dpPartitionInfluenceNormalized s f hf J n κ ε δ σ)
        (iidLaw Q n) (quadraticLoss W a) = ENNReal.ofReal ⟪a, W a⟫ := by
  rw [dpPartitionInfluenceNormalized_eq_constant s f hf J n κ ε δ σ hzero,
    mechanismRisk_deterministic _ _ _ _ (measurable_quadraticLoss W a)]
  simp [quadraticLoss]

/-- In the degenerate branch the original estimator really outputs its
fixed center on every dataset. -/
theorem dpPartitionInfluenceEstimator_kernel_of_zero
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (κ ε δ σ : ℝ) (b : E m)
    (hzero : (n : ℝ) * dpCalibratedEta κ ε δ * σ = 0) (S : Dataset X n) :
    (dpPartitionInfluenceEstimator s f hf J n κ ε δ σ b).kernel S = Measure.dirac b := by
  rw [dpPartitionInfluenceEstimator, Mechanism.postprocess_apply,
    dpPartitionInfluenceNormalized_eq_constant s f hf J n κ ε δ σ hzero,
    Mechanism.deterministic_apply]
  rw [Measure.map_dirac' (by fun_prop : Measurable (fun z : E m => b + σ • z)) (0 : E m)]
  simp

/-- Original-scale and normalized risk belong to exactly the same estimator,
including constant fallback indices. Extended risks are preserved. -/
theorem dpPartitionInfluenceEstimator_normalizedRisk
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (κ ε δ σ : ℝ) (hσ : σ ≠ 0)
    (b a : E m) (Q : Measure (Dataset X n)) (W : E m →L[ℝ] E m) :
    ENNReal.ofReal ((σ⁻¹) ^ 2) *
        mechanismRisk (dpPartitionInfluenceEstimator s f hf J n κ ε δ σ b)
          Q (quadraticLoss W a) =
      mechanismRisk (dpPartitionInfluenceNormalized s f hf J n κ ε δ σ)
        Q (quadraticLoss W (σ⁻¹ • (a - b))) := by
  rw [dpPartitionInfluenceEstimator, mechanismRisk_postprocess _ _ _ _ _
    (measurable_quadraticLoss W a)]
  rw [← mechanismRisk_const_mul _ Q _
    ((measurable_quadraticLoss W a).comp (by fun_prop)) (ENNReal.ofReal ((σ⁻¹) ^ 2))]
  congr 1
  funext z
  have hi := centeredScaledReadout_quadraticLoss b a (b + σ • z) σ⁻¹ W
  simpa only [Function.comp_apply, centeredScaledReadout, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ hσ, one_smul] using hi.symm

/-- At the original common budget scale the sampling coefficient is precisely
λ/(1+λ), with the calibrated noise and actual cell-probability bias unchanged. -/
theorem dpPartitionInfluenceNormalized_budget_risk [IsProbabilityMeasure P]
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ b, P (f ⁻¹' {b}) ≠ 0)
    (Q : Measure X) [IsProbabilityMeasure Q] (n : ℕ) {κ ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hscale : (n : ℝ) * dpCalibratedEta κ ε δ * Real.sqrt (dpSigmaSq n ε δ) ≠ 0)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (a : E m) :
    let σ := Real.sqrt (dpSigmaSq n ε δ)
    let T := finitePartitionReadout s f J
    let π := fun b => Q.real (f ⁻¹' {b})
    let π₀ := fun b => P.real (f ⁻¹' {b})
    mechanismRisk (dpPartitionInfluenceNormalized s f hf J n κ ε δ σ)
        (iidLaw Q n) (quadraticLoss W a) =
      ENNReal.ofReal (dpLambda n ε δ / (1 + dpLambda n ε δ) *
          Matrix.trace (operatorMatrix m W * (T *
            (Matrix.diagonal π - Matrix.vecMulVec π π) * T.transpose)) +
        (((n : ℝ) * dpCalibratedEta κ ε δ * σ)⁻¹) ^ 2 *
          (dpPartitionInfluenceNoise s f J κ).weightedSecondMoment W +
        ⟪a - σ⁻¹ • WithLp.toLp 2 (T *ᵥ (π - π₀)),
          W (a - σ⁻¹ • WithLp.toLp 2 (T *ᵥ (π - π₀)))⟫) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro hn; subst n; simp at hscale)
  have hγ : dpGamma ε δ ≠ 0 := by
    intro hγ
    have hη := dpCalibratedEta_eq_ratio_mul_gamma_of_nonneg hκ hκ1 hε hδ
    rw [hγ, mul_zero] at hη
    simp [hη] at hscale
  have hσ := (dpSigmaSq_pos_of_pos hn hε hδ hγ).le
  have hcoeff : (Real.sqrt (dpSigmaSq n ε δ))⁻¹ ^ 2 * (n : ℝ)⁻¹ =
      dpLambda n ε δ / (1 + dpLambda n ε δ) := by
    rw [inv_pow, Real.sq_sqrt hσ]
    exact dpSamplingShare_eq_lambda_div_one_add hn hε hδ hγ
  dsimp only
  rw [dpPartitionInfluenceNormalized_risk s f hf J hp Q n κ ε δ _ hscale W hW a, hcoeff]

/-- The fallback is confined to a finite prefix under the manuscript's
budget assumptions. The surviving kernel is the same actual influence release. -/
theorem dpPartitionInfluenceNormalized_eventually_eq_release [IsProbabilityMeasure P]
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ b, P (f ⁻¹' {b}) ≠ 0)
    (ε δ : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∀ᶠ n : ℕ in atTop,
      dpPartitionInfluenceNormalized s f hf J n κ (ε n) (δ n)
          (Real.sqrt (dpSigmaSq n (ε n) (δ n))) =
        finitePartitionInfluenceRelease s f hf J n (dpPartitionInfluenceNoise s f J κ)
          (Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹
          ((n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
            Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹ := by
  filter_upwards [dpCalibratedScale_eventually_pos ε δ hκ hκ1 hε hδ hγ0 hτ hshare]
    with n hn
  exact dpPartitionInfluenceNormalized_eq_release s f hf J hp n κ (ε n) (δ n) _ hn.ne'

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- For each fixed partition, the actual constructed noise contributes
vanishing normalized risk in the sampling regime, at both profile endpoints. -/
theorem dpPartitionInfluenceNoise_weightedTerm_tendsto_zero
    (s : Score P p) (f : X → C) (J : Matrix (Fin m) (Fin p) ℝ)
    (W : E m →L[ℝ] E m) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n : ℕ =>
      (((n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
          Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹) ^ 2 *
        (dpPartitionInfluenceNoise s f J κ).weightedSecondMoment W) atTop (𝓝 0) := by
  simpa only [zero_mul] using
    (dpCalibratedNoiseWeight_tendsto_zero ε δ hκ hκ1 hε hδ hγ0 hτ hshare hlam).mul_const
      ((dpPartitionInfluenceNoise s f J κ).weightedSecondMoment W)

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The same actual influence noise at a finite transition limit contributes
its fixed weighted second moment divided by `1 + lam`. -/
theorem dpPartitionInfluenceNoise_weightedTerm_tendsto_of_lambda
    (s : Score P p) (f : X → C) (J : Matrix (Fin m) (Fin p) ℝ)
    (W : E m →L[ℝ] E m) (ε δ : ℕ → ℝ) {κ lam : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ =>
      (((n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
          Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹) ^ 2 *
        (dpPartitionInfluenceNoise s f J κ).weightedSecondMoment W) atTop
      (𝓝 ((1 / (1 + lam)) * (dpPartitionInfluenceNoise s f J κ).weightedSecondMoment W)) := by
  exact (dpCalibratedNoiseWeight_tendsto_of_lambda ε δ hκ hκ1 hε hδ hγ0 hτ
    hshare hlam).mul_const _


/-- Project the same normalized influence release in the loss-weighted ball,
then restore the original target coordinates. -/
def dpPartitionInfluenceProjectedEstimator (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (κ ε δ σ : ℝ) (b : E m)
    (W : E m →L[ℝ] E m) (ρ : ℝ) : EstimatorKernel X n m :=
  (dpPartitionInfluenceNormalized s f hf J n κ ε δ σ).postprocess
    (fun z => b + σ • weightedRadialClip W 0 ρ z)
    (measurable_const.add ((weightedRadialClip_measurable W 0 ρ).const_smul σ))

/-- Projection preserves the original privacy budget at every sample size. -/
theorem dpPartitionInfluenceProjectedEstimator_isApproxDP
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (σ : ℝ) (b : E m)
    (W : E m →L[ℝ] E m) (ρ : ℝ)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (dpPartitionInfluenceProjectedEstimator s f hf J n κ ε δ σ b W ρ) ε δ :=
  (dpPartitionInfluenceNormalized_isApproxDP s f hf J n σ hκ hκ1 hε hδ).postprocess _ _ _

/-- Exact normalized risk for the same projected output, including infinite
risks. Only the external coordinate scale must be nonzero. -/
theorem dpPartitionInfluenceProjectedEstimator_normalizedRisk
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (κ ε δ σ : ℝ) (hσ : σ ≠ 0)
    (b a : E m) (Q : Measure (Dataset X n)) (W : E m →L[ℝ] E m) (ρ : ℝ) :
    ENNReal.ofReal ((σ⁻¹) ^ 2) *
        mechanismRisk (dpPartitionInfluenceProjectedEstimator s f hf J n κ ε δ σ b W ρ)
          Q (quadraticLoss W a) =
      mechanismRisk (dpPartitionInfluenceNormalized s f hf J n κ ε δ σ)
        Q (fun z => quadraticLoss W (σ⁻¹ • (a - b)) (weightedRadialClip W 0 ρ z)) := by
  rw [dpPartitionInfluenceProjectedEstimator, mechanismRisk_postprocess _ _ _ _ _
    (measurable_quadraticLoss W a)]
  have hm : Measurable (fun z : E m => b + σ • weightedRadialClip W 0 ρ z) :=
    measurable_const.add ((weightedRadialClip_measurable W 0 ρ).const_smul σ)
  rw [← mechanismRisk_const_mul _ Q _ ((measurable_quadraticLoss W a).comp hm)
    (ENNReal.ofReal ((σ⁻¹) ^ 2))]
  congr 1
  funext z
  have hi := centeredScaledReadout_quadraticLoss b a
    (b + σ • weightedRadialClip W 0 ρ z) σ⁻¹ W
  simpa only [Function.comp_apply, centeredScaledReadout, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ hσ, one_smul] using hi.symm

/-- If the normalized target is in the projection ball, the actual projected
risk is no larger than that of the same unprojected release. -/
theorem dpPartitionInfluenceProjectedEstimator_normalizedRisk_le
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (κ ε δ σ : ℝ) (hσ : σ ≠ 0)
    (b a : E m) (Q : Measure (Dataset X n)) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (ha : weightedNorm W (σ⁻¹ • (a - b)) ≤ ρ) :
    ENNReal.ofReal ((σ⁻¹) ^ 2) *
        mechanismRisk (dpPartitionInfluenceProjectedEstimator s f hf J n κ ε δ σ b W ρ)
          Q (quadraticLoss W a) ≤
      ENNReal.ofReal ((σ⁻¹) ^ 2) *
        mechanismRisk (dpPartitionInfluenceEstimator s f hf J n κ ε δ σ b)
          Q (quadraticLoss W a) := by
  rw [dpPartitionInfluenceProjectedEstimator_normalizedRisk s f hf J n κ ε δ σ hσ,
    dpPartitionInfluenceEstimator_normalizedRisk s f hf J n κ ε δ σ hσ]
  unfold mechanismRisk
  apply lintegral_mono
  intro S
  apply lintegral_mono
  intro z
  exact quadraticLoss_weightedRadialClip_le W hW 0 ρ hρ _ (by simpa using ha) z

/-- The original-scale calibrated count mechanism is precisely the empirical
efficient influence plus independent profile noise from the main text. -/
theorem dpPartitionInfluenceEstimator_kernel_eq_influence
    {X C : Type*} [MeasurableSpace X] [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {P : Measure X} [IsProbabilityMeasure P] {p m : ℕ}
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0)
    (n : ℕ) (κ ε δ σ : ℝ) (b : E m)
    (hscale : (n : ℝ) * dpCalibratedEta κ ε δ * σ ≠ 0) (S : Dataset X n) :
    (dpPartitionInfluenceEstimator s f hf J n κ ε δ σ b).kernel S =
      (dpPartitionInfluenceNoise s f J κ).law.map
        (fun z => b + finitePartitionEmpiricalInfluence s f J n S +
          ((n : ℝ) * dpCalibratedEta κ ε δ)⁻¹ • z) := by
  have hσ : σ ≠ 0 := (mul_ne_zero_iff.mp hscale).2
  rw [dpPartitionInfluenceEstimator, Mechanism.postprocess_apply,
    dpPartitionInfluenceNormalized_eq_release s f hf J hp n κ ε δ σ hscale,
    finitePartitionInfluenceRelease, FiniteDimensionalCenteredNoise.mechanism_apply,
    FiniteDimensionalCenteredNoise.noiseKernel_apply,
    FiniteDimensionalCenteredNoise.translatedLaw,
    FiniteDimensionalCenteredNoise.scaledNoise_law,
    FiniteDimensionalCenteredNoise.scaledLaw,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, smul_add, smul_smul]
  have hleft : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ
  have hright : σ * ((n : ℝ) * dpCalibratedEta κ ε δ * σ)⁻¹ =
      ((n : ℝ) * dpCalibratedEta κ ε δ)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]
  rw [hleft, hright, one_smul, add_assoc]

/-- A single selected sequence of positive refining score partitions, the
common diverging block index, and the exact original influence mechanism.
The finite prefix and the radius-zero prefix use the same threshold. -/
def IsDPInfluenceSequence (s : Score P p) (J : Matrix (Fin m) (Fin p) ℝ)
    (κ : ℝ) (ε δ : ℕ → ℝ) (b : E m) (R : ℕ → ℝ)
    (N : ∀ n, EstimatorKernel X n m) : Prop :=
  ∃ (d : ℕ → ℕ) (f : (j : ℕ) → X → Option (Fin (d j)))
    (hf : ∀ j, Measurable (f j)) (_hp : ∀ j c, P (f j ⁻¹' {c}) ≠ 0),
    (∀ j, (finitePartitionInformationMatrix s (f j)).PosDef) ∧
    (∀ j k, j ≤ k → ∃ r : Option (Fin (d k)) → Option (Fin (d j)),
      f j =ᵐ[P] r ∘ f k) ∧
    Tendsto (fun j => ∫ x, ‖finiteCellMean P (f j) s.toFun (f j x) - s.toFun x‖^2 ∂P)
      atTop (𝓝 0) ∧
    Tendsto (fun j => finitePartitionInformationMatrix s (f j)) atTop
      (𝓝 (operatorMatrix p (fisherInformation s))) ∧
    ∃ (k : ℕ → ℕ), Tendsto k atTop atTop ∧ ∃ n₀ : ℕ,
      (∀ n, R n = if n₀ ≤ n then (k n : ℝ) + 1 else 0) ∧
      (∀ n, N n = if n₀ ≤ n then
        dpPartitionInfluenceEstimator s (f (k n)) (hf (k n)) J n κ
          (ε n) (δ n) (Real.sqrt (dpSigmaSq n (ε n) (δ n))) b
        else Mechanism.deterministic (fun _ => b) measurable_const)

end FormalDP
