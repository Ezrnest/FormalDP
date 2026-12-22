import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.TransitionEquality
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.SamplingEquality

/-!
# Sampling endpoint of the actual DP projective constant

`eq:projective-fisher-lower-bound` and `eq:projective-sampling-endpoint`.
Actual finite-transition budgets connect the canonical partition constant
to the original-model risk. The statistical lower bound applies to its
attaining sequence, while actual fixed-partition influence estimators supply
the upper bound. Positive refining partitions then recover full Fisher risk.
No identification with a zCDP information constant is used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP.CentralDQMDensityModel

/-- The actual canonical DP projective constant dominates its sampling-share
Fisher bound at every finite positive λ. The proof realizes (κ,λ) by real
budgets and compares the same attained risk with the statistical lower bound;
it does not exchange the window supremum and the partition infimum. -/
theorem canonicalProjective_fisher_lower
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (J : E p →L[ℝ] E m)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0) (hlam : 0 < lam) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ENNReal.ofReal ((lam : ℝ) / (1 + (lam : ℝ))) *
      ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
        (operatorMatrix p (fisherInformation M.score))⁻¹ *
          (rectangularOperatorMatrix J).transpose)) ≤
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W := by
  intro M₀ A
  have hlamR : 0 < (lam : ℝ) := by exact_mod_cast hlam
  obtain ⟨ε, δ, hε, hδ, _, _, hτ, hshare, hlimit⟩ :=
    exists_finite_transition_budget_sequence hκ hκ1 hlamR
  obtain ⟨R, N, _, hR, _, _, _, hactual, _⟩ :=
    M.exists_transition_efficiency_attaining_sequence  hI J J J.hasFDerivAt W hW
      ε δ hε hδ hτ lam hlam hlimit hshare
  have hWpsd : PositiveSemidefinite W := by
    refine ⟨hW.1, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (hW.2 x hx).le
  have hβ := dpSamplingShare_tendsto_of_lambda ε δ hε hδ
    (dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ) hlimit
  have hlow := M.q0_sequence_fisher_liminf_of_samplingShare  hI J J J.hasFDerivAt W hWpsd
    ε δ hε hδ hτ (div_pos hlamR (by positivity)) hβ R hR N
  exact hlow.trans_eq hactual.liminf_eq

/-- A fixed positive-mass partition gives the actual canonical constant an
upper bound with the partition Fisher risk and a finite constructed noise
moment. The proof compares the original constant with an actual private
influence sequence; no interchange of partition infima and radii is used. -/
theorem canonicalProjective_partition_upper
    {X C : Type*} [MeasurableSpace X] [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (f : X → C) (hf : Measurable f)
    (hp : ∀ c, (M.toCentralL1).centerLaw (f ⁻¹' {c}) ≠ 0)
    (hpart : (finitePartitionInformationMatrix M.score f).PosDef)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0) (hlam : 0 < lam) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W ≤
      ENNReal.ofReal ((lam : ℝ) / (1 + (lam : ℝ)) *
        Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
          (finitePartitionInformationMatrix M.score f)⁻¹ *
            (rectangularOperatorMatrix J).transpose) +
        (1 / (1 + (lam : ℝ))) *
          (dpPartitionInfluenceNoise M.score f (rectangularOperatorMatrix J) κ).weightedSecondMoment W) := by
  classical
  intro M₀ A
  have hlamR : 0 < (lam : ℝ) := by exact_mod_cast hlam
  obtain ⟨ε, δ, hε, hδ, _, hγ0, hτ, hshare, hlimit⟩ :=
    exists_finite_transition_budget_sequence hκ hκ1 hlamR
  have hWpsd : PositiveSemidefinite W := by
    refine ⟨hW.1, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (hW.2 x hx).le
  have hJ : (rectangularOperatorMatrix J).toEuclideanLin.toContinuousLinearMap = J := by
    apply ContinuousLinearMap.coe_injective
    change Matrix.toEuclideanLin (rectangularOperatorMatrix J) = J.toLinearMap
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, rectangularOperatorMatrix,
      Matrix.toLin_toMatrix]
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let window := fun j : ℕ => {h : E p | ‖A h‖ ≤ (j : ℝ) + 1}
  let N := fun n => dpPartitionInfluenceEstimator M.score f hf
    (rectangularOperatorMatrix J) n κ (ε n) (δ n) (σ n) (J M₀.center)
  let V := (lam : ℝ) / (1 + (lam : ℝ)) *
    Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (finitePartitionInformationMatrix M.score f)⁻¹ *
        (rectangularOperatorMatrix J).transpose) +
    (1 / (1 + (lam : ℝ))) *
      (dpPartitionInfluenceNoise M.score f (rectangularOperatorMatrix J) κ).weightedSecondMoment W
  let risk := fun j n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => J θ.val) (N n) W
      {θ : U | θ.val ∈ (fun h => M₀.center + σ n • h) '' window j}
  have hbounded (j : ℕ) : ∃ C : ℝ, ∀ h ∈ window j, ‖h‖ ≤ C :=
    (dpAmbientScoreMap_isCompact_ball_of_fisher_pos _ M.score hI
      ((j : ℝ) + 1)).isBounded.exists_norm_le
  have hQ (j : ℕ) : ∀ᶠ n in atTop,
      risk j n ≤ ENNReal.ofReal (V + 1 / ((j : ℝ) + 1)) := by
    have hr := M₀.dpPartitionInfluenceEstimator_uniform_normalizedRisk_finiteLambda
      M.score rfl f hf (rectangularOperatorMatrix J) hp hpart J
      (by simpa only [hJ] using J.hasFDerivAt (x := M₀.center)) W hWpsd
      ε δ hκ hκ1 hε hδ hγ0 hτ hshare hlimit (hbounded j)
      (1 / ((j : ℝ) + 1)) (by positivity)
    filter_upwards [hr] with n hn
    dsimp only [risk]
    rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
    refine iSup_le fun θ => ?_
    obtain ⟨h, hh, hθ⟩ := θ.property
    have hb := (hn h hh).2
    have hscale : (σ n)⁻¹ ^ 2 = (dpSigmaSq n (ε n) (δ n))⁻¹ := by
      dsimp only [σ]
      rw [inv_pow, Real.sq_sqrt (show 0 ≤ dpSigmaSq n (ε n) (δ n) by
        unfold dpSigmaSq; positivity)]
    change ENNReal.ofReal ((σ n)⁻¹ ^ 2) * _ ≤ _ at hb
    change M₀.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h = θ.val.val at hθ
    rw [hscale, hθ, M₀.modelProbability_coe_of_mem θ.val.property] at hb
    simp only [iidQuadraticRisk, quadraticRisk, N, σ, V, Matrix.mul_assoc] at hb ⊢
    convert hb using 1 <;> rfl
  obtain ⟨k, hk, hd⟩ := exists_eventual_diagonal _ hQ
  let R := fun n => (k n : ℝ) + 1
  have hR : Tendsto R atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_add tendsto_const_nhds
  have hv : Tendsto (fun n => ENNReal.ofReal (V + 1 / ((k n : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal V)) := by
    have ht := (tendsto_const_nhds (x := V)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk)
    simpa only [add_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hup : limsup (fun n => risk (k n) n) atTop ≤ ENNReal.ofReal V :=
    (limsup_le_limsup hd (by isBoundedDefault) (by isBoundedDefault)).trans_eq hv.limsup_eq
  have hlow := M.canonicalProjective_le_q0_sequence_liminf hI N J J J.hasFDerivAt
    W hW ε δ hε hδ
    (fun n => dpPartitionInfluenceEstimator_isApproxDP M.score f hf
      (rectangularOperatorMatrix J) n (σ n) (J M₀.center) hκ hκ1 (hε n) (hδ n))
    hτ lam hlam hlimit hshare R hR
  exact hlow.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hup)

/-- The liminf side of the DP projective sampling endpoint, with λ varying
in the same canonical partition constant and the original infimum order. -/
theorem canonicalProjective_sampling_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation M.score))⁻¹ *
        (rectangularOperatorMatrix J).transpose)) ≤
      liminf (fun lam : ℝ≥0 => dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W) atTop := by
  intro M₀ A
  let C := ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
    (operatorMatrix p (fisherInformation M.score))⁻¹ *
      (rectangularOperatorMatrix J).transpose))
  have hshare : Tendsto (fun lam : ℝ≥0 => ENNReal.ofReal (lambdaWeight lam))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp lambdaWeight_tendsto_one
  have ht : Tendsto (fun lam : ℝ≥0 => ENNReal.ofReal (lambdaWeight lam) * C)
      atTop (𝓝 C) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul hshare (Or.inl one_ne_zero)
      (tendsto_const_nhds (x := C)) (Or.inr ENNReal.one_ne_top)
  have hb := liminf_le_liminf ((eventually_gt_atTop (0 : ℝ≥0)).mono fun lam hlam =>
    M.canonicalProjective_fisher_lower  hI J W hW hκ hκ1 lam hlam)
    (by isBoundedDefault) (by isBoundedDefault)
  exact ht.liminf_eq.symm.trans_le hb

/-- `eq:projective-sampling-endpoint`: the canonical DP partition constant,
with its original `sup_R inf_partition` order, converges to the target Fisher
risk. Fixed-partition noise vanishes first; the positive refining partitions
then recover the full Fisher matrix. -/
theorem canonicalProjective_sampling_tendsto
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    Tendsto (fun lam : ℝ≥0 => dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W) atTop
      (𝓝 (ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
        (operatorMatrix p (fisherInformation M.score))⁻¹ *
          (rectangularOperatorMatrix J).transpose)))) := by
  intro M₀ A
  let C := fun lam : ℝ≥0 => dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
    (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W
  obtain ⟨d, f, hf, hp, hpart, _, _, _, _, _, htrace⟩ :=
    exists_nonsingular_score_partitions M.score hI
  let V := fun j => Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
    (finitePartitionInformationMatrix M.score (f j))⁻¹ *
      (rectangularOperatorMatrix J).transpose)
  have hbound (j : ℕ) : limsup C atTop ≤ ENNReal.ofReal (V j) := by
    let c := (dpPartitionInfluenceNoise M.score (f j) (rectangularOperatorMatrix J) κ).weightedSecondMoment W
    have ht : Tendsto (fun lam : ℝ≥0 =>
        ENNReal.ofReal (lambdaWeight lam * V j + privacyWeight lam * c)) atTop
        (𝓝 (ENNReal.ofReal (V j))) := by
      have hreal := (lambdaWeight_tendsto_one.mul_const (V j)).add
        (privacyWeight_tendsto_zero.mul_const c)
      simpa only [one_mul, zero_mul, add_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have he : ∀ᶠ lam : ℝ≥0 in atTop,
        C lam ≤ ENNReal.ofReal (lambdaWeight lam * V j + privacyWeight lam * c) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with lam hlam
      exact M.canonicalProjective_partition_upper  hI (f j) (hf j) (hp j)
        (hpart j) J W hW hκ hκ1 lam hlam
    exact (limsup_le_limsup he (by isBoundedDefault) (by isBoundedDefault)).trans_eq ht.limsup_eq
  have hv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (htrace m (rectangularOperatorMatrix J) (operatorMatrix m W))
  exact tendsto_of_le_liminf_of_limsup_le
    (M.canonicalProjective_sampling_liminf hI J W hW hκ hκ1)
    (ge_of_tendsto hv (Eventually.of_forall hbound))

end FormalDP.CentralDQMDensityModel

namespace FormalDP.DQMDensityModel

/-- The actual canonical DP projective constant dominates its sampling-share
Fisher bound at every finite positive λ. The proof realizes (κ,λ) by real
budgets and compares the same attained risk with the statistical lower bound;
it does not exchange the window supremum and the partition infimum. -/
theorem canonicalProjective_fisher_lower
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (J : E p →L[ℝ] E m)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0) (hlam : 0 < lam) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ENNReal.ofReal ((lam : ℝ) / (1 + (lam : ℝ))) *
      ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
        (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
          (rectangularOperatorMatrix J).transpose)) ≤
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W := by
  exact CentralDQMDensityModel.canonicalProjective_fisher_lower
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (J := J) (W := W)
    (hW := hW) (κ := κ) (hκ := hκ) (hκ1 := hκ1) (lam := lam) (hlam := hlam)

/-- A fixed positive-mass partition gives the actual canonical constant an
upper bound with the partition Fisher risk and a finite constructed noise
moment. The proof compares the original constant with an actual private
influence sequence; no interchange of partition infima and radii is used. -/
theorem canonicalProjective_partition_upper
    {X C : Type*} [MeasurableSpace X] [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (f : X → C) (hf : Measurable f)
    (hp : ∀ c, (M.toCentralL1 θ₀).centerLaw (f ⁻¹' {c}) ≠ 0)
    (hpart : (finitePartitionInformationMatrix (M.score θ₀) f).PosDef)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0) (hlam : 0 < lam) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W ≤
      ENNReal.ofReal ((lam : ℝ) / (1 + (lam : ℝ)) *
        Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
          (finitePartitionInformationMatrix (M.score θ₀) f)⁻¹ *
            (rectangularOperatorMatrix J).transpose) +
        (1 / (1 + (lam : ℝ))) *
          (dpPartitionInfluenceNoise (M.score θ₀) f (rectangularOperatorMatrix J) κ).weightedSecondMoment W) := by
  exact CentralDQMDensityModel.canonicalProjective_partition_upper
    (M := M.toCentralDQM θ₀) (X := X) (C := C) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (f := f)
    (hf := hf) (hp := hp) (hpart := hpart) (J := J) (W := W) (hW := hW) (κ := κ) (hκ := hκ) (hκ1 := hκ1)
    (lam := lam) (hlam := hlam)

/-- The liminf side of the DP projective sampling endpoint, with λ varying
in the same canonical partition constant and the original infimum order. -/
theorem canonicalProjective_sampling_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
        (rectangularOperatorMatrix J).transpose)) ≤
      liminf (fun lam : ℝ≥0 => dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W) atTop := by
  exact CentralDQMDensityModel.canonicalProjective_sampling_liminf
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (J := J) (W := W)
    (hW := hW) (κ := κ) (hκ := hκ) (hκ1 := hκ1)

/-- `eq:projective-sampling-endpoint`: the canonical DP partition constant,
with its original `sup_R inf_partition` order, converges to the target Fisher
risk. Fixed-partition noise vanishes first; the positive refining partitions
then recover the full Fisher matrix. -/
theorem canonicalProjective_sampling_tendsto
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    Tendsto (fun lam : ℝ≥0 => dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W) atTop
      (𝓝 (ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
        (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
          (rectangularOperatorMatrix J).transpose)))) := by
  exact CentralDQMDensityModel.canonicalProjective_sampling_tendsto
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (J := J) (W := W)
    (hW := hW) (κ := κ) (hκ := hκ) (hκ1 := hκ1)

end FormalDP.DQMDensityModel
