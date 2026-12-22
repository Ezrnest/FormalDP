import FormalDP.Papers.PreciseEfficiency.Applications.StratifiedBinaryTransfer
import FormalDP.Papers.PreciseEfficiency.LowerBounds.Sampling

/-!
# Sampling lower bound for the original stratified binary experiment

Source: the sampling branch of `thm:stratified-binary-efficiency`.
The Fisher bound is transported through the complete record equivalence,
on every diverging original weighted L¹ window and the common σ scale.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
namespace FormalDP.StratifiedBinaryDesign
variable {m : ℕ} (D : StratifiedBinaryDesign m)

/-- Every estimator sequence obeys the sampling lower bound on the original
weighted window. Privacy and moment bounds on the competitor are unnecessary. -/
theorem sequence_sampling_liminf
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (M : ∀ n, EstimatorKernel (StratifiedBinaryRecord m) n m) :
    ENNReal.ofReal (∑ i, w i / (4 * D.weight i)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector (M n)
          (coordinateWeightOperator w)
          {θ | stratifiedBinaryParameterVector θ ∈
            (fun h => (stratifiedBinaryInteriorCenter m).val +
              Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | weightedCoordinateNorm D.weight h ≤ R n}}) atTop := by
  let e := D.recordEquiv
  let N := fun n => (M n).mapRecords e.symm (measurable_of_finite _)
  let θ₀ := stratifiedBinaryInteriorCenter m
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let A := (weightedL1CoordinateEquiv D.weight D.positive).toContinuousLinearMap
  let C := ‖A‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let r := fun n => σ n * R n / C
  let T := fun n => {θ : StratifiedBinaryParameter m | stratifiedBinaryParameterVector θ ∈
    (fun h => θ₀.val + σ n • h) '' {h | weightedCoordinateNorm D.weight h ≤ R n}}
  let risk := fun n => worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
    (M n) (coordinateWeightOperator w) (T n)
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * σ n) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_one, σ] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_mul_nat_tendsto_one_of_lambda_atTop ε δ hγ hlam)
  have hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop := by
    have ht := (hroot.div_const C).pos_mul_atTop (div_pos zero_lt_one hC) hR
    convert ht using 1
    funext n
    dsimp only [r]
    ring
  have hW : PositiveSemidefinite (coordinateWeightOperator w) := by
    refine ⟨(coordinateWeightOperator_positiveDefinite w hw).1, ?_⟩
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact ((coordinateWeightOperator_positiveDefinite w hw).2 x hx).le
  have hraw := (D.categoricalDQM e).sampling_expandingWindow_target_risk_liminf θ₀
    id (ContinuousLinearMap.id ℝ (E m)) (hasFDerivAt_id _)
    (coordinateWeightOperator w) hW
    (D.categoricalDQM_fisher_posDef e θ₀) r hr N
  simp only [finiteInverseLoss, pullbackWeight, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    coordinateWeightOperator, ContinuousLinearEquiv.apply_symm_apply] at hraw
  rw [D.categoricalDQM_inverse_trace_center] at hraw
  have hcompare : ∀ᶠ n in atTop,
      worstCaseQuadraticRisk (fun θ : E m => Measure.count.withDensity
        fun x => (D.categoricalDQM e).density θ x) id (N n) (coordinateWeightOperator w)
        {θ | θ ∈ stratifiedBinaryDomain m ∧ ‖θ - θ₀.val‖ ≤ r n} ≤ risk n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hγ, hR.eventually_ge_atTop 0]
      with n hn hγn hRn
    have hσ : 0 < σ n := Real.sqrt_pos.mpr
      (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγn.ne')
    apply iSup_le
    intro t
    let θ : stratifiedBinaryDomain m := ⟨t.val, t.property.1⟩
    let h := (σ n)⁻¹ • (θ.val - θ₀.val)
    have hh : ‖h‖ ≤ R n / C := by
      dsimp only [h]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ)]
      apply (mul_le_mul_of_nonneg_left t.property.2 (inv_nonneg.mpr hσ.le)).trans_eq
      dsimp only [r]
      field_simp
    have hmem : stratifiedBinaryInteriorParameter θ ∈ T n := by
      refine ⟨h, ?_, ?_⟩
      · change weightedCoordinateNorm D.weight h ≤ R n
        rw [← weightedL1CoordinateEquiv_norm D.weight D.positive]
        change ‖A h‖ ≤ R n
        calc
          _ ≤ ‖A‖ * ‖h‖ := A.le_opNorm h
          _ ≤ ‖A‖ * (R n / C) := mul_le_mul_of_nonneg_left hh (norm_nonneg A)
          _ ≤ C * (R n / C) := mul_le_mul_of_nonneg_right
            (by dsimp [C]; linarith) (div_nonneg hRn hC.le)
          _ = R n := by field_simp
      · change θ₀.val + σ n • h = θ.val
        dsimp only [h]
        rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
        abel
    change iidQuadraticRisk (fun t : stratifiedBinaryDomain m =>
        categoricalLaw (D.categoricalParameter e t.val)) (fun t => t.val)
      ((M n).mapRecords e.symm (measurable_of_finite _)) (coordinateWeightOperator w) θ ≤ _
    rw [D.categorical_decode_risk]
    exact le_worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector (M n)
      (coordinateWeightOperator w) (T n) (stratifiedBinaryInteriorParameter θ) hmem
  have hlower := hraw.trans (liminf_le_liminf (hcompare.mono fun n hn =>
    mul_le_mul_right hn (ENNReal.ofReal (n : ℝ))) (by isBoundedDefault) (by isBoundedDefault))
  have hshare := dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ hγ hlam
  have hβlim : Tendsto (fun n => ENNReal.ofReal (dpSamplingShare n (ε n) (δ n)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hshare
  have hmul := ENNReal.le_liminf_mul
    (u := fun n => ENNReal.ofReal (dpSamplingShare n (ε n) (δ n)))
    (v := fun n => ENNReal.ofReal (n : ℝ) * risk n) (f := atTop)
  rw [hβlim.liminf_eq, one_mul] at hmul
  apply (hlower.trans hmul).trans_eq
  apply liminf_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hβnn : 0 ≤ dpSamplingShare n (ε n) (δ n) := by
    unfold dpSamplingShare dpSigmaSq
    positivity
  have hcancel : dpSamplingShare n (ε n) (δ n) * (n : ℝ) =
      (dpSigmaSq n (ε n) (δ n))⁻¹ := by
    unfold dpSamplingShare
    field_simp
  change ENNReal.ofReal (dpSamplingShare n (ε n) (δ n)) *
    (ENNReal.ofReal (n : ℝ) * risk n) = _
  rw [← mul_assoc, ← ENNReal.ofReal_mul hβnn, hcancel]

/-- The sampling lower bound for the complete raw-record private minimax
class, with a separate infimum at each sample size. -/
theorem local_minimax_sampling_liminf
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    ENNReal.ofReal (∑ i, w i / (4 * D.weight i)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
          (coordinateWeightOperator w)
          {θ | stratifiedBinaryParameterVector θ ∈
            (fun h => (stratifiedBinaryInteriorCenter m).val +
              Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | weightedCoordinateNorm D.weight h ≤ R n}}) atTop := by
  apply (approxDPMinimax_liminf_iff_sequences D.law stratifiedBinaryParameterVector
    ε δ hε hδ (coordinateWeightOperator w) _ _ _).mpr
  intro M
  exact D.sequence_sampling_liminf w hw ε δ hε hδ hτ hlam R hR (fun n => (M n).val)

/-- The sampling lower bound for the complete raw-record private minimax
class, with a separate infimum at each sample size. -/
theorem global_minimax_sampling_liminf
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ENNReal.ofReal (∑ i, w i / (4 * D.weight i)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
          (coordinateWeightOperator w)
          Set.univ) atTop := by
  have hlo := D.local_minimax_sampling_liminf w hw ε δ hε hδ hτ hlam
    (fun n => (n : ℝ)) tendsto_natCast_atTop_atTop
  refine hlo.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_)
    (by isBoundedDefault) (by isBoundedDefault))
  apply mul_le_mul_right
  exact approxDPMinimaxRisk_mono_set D.law stratifiedBinaryParameterVector n (ε n) (δ n)
    (coordinateWeightOperator w) (Set.subset_univ _)

end FormalDP.StratifiedBinaryDesign
