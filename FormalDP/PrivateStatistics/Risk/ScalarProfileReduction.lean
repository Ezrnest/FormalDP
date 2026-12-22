import FormalDP.Analysis.ScalarSliceDuality
import FormalDP.PrivateStatistics.Risk.AmbientProfileConstant
import FormalDP.PrivateStatistics.Risk.ScalarProfileMinimax
import FormalDP.Privacy.ProfilePullback

/-! Exact scalar reduction of the ambient profile minimax functional. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace FormalDP

private theorem scalarE1_coord_reconstruct (z : E 1) : scalarE1 (z 0) = z := by
  ext i
  fin_cases i
  simp [scalarE1, EuclideanSpace.basisFun_apply]

private theorem scalarSlice_loss (t : ℝ) (z : E 1) :
    quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 t) z =
      ENNReal.ofReal ((z 0 - t) ^ 2) := by
  conv_lhs => rw [← scalarE1_coord_reconstruct z]
  rw [quadraticLoss_scalarE1]

private theorem scalarSlice_upper
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : H →L[ℝ] V) (a : H →L[ℝ] ℝ) (L : V →L[ℝ] ℝ)
    (d : ℝ) (hd : 0 < d) (hL : ∀ h, L (A h) = a h) (hLn : ‖L‖ = d) :
    ∃ K : ProfileKernel κ V (E 1),
      ambientScoreSliceRisk K A (fun h => scalarE1 (a h))
        (ContinuousLinearMap.id ℝ (E 1)) ≤
          ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (scalarProfileMoment κ) := by
  obtain ⟨K, hK⟩ := exists_scalarProfileMoment_attaining_kernel hκ hκ1
  have hlip (u v : V) : dist (L u / d) (L v / d) ≤ dist u v := by
    rw [dist_eq_norm, ← sub_div, ← map_sub, norm_div,
      dist_eq_norm]
    simp only [Real.norm_eq_abs, abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (by simpa [hLn, mul_comm] using L.le_opNorm (u - v))
  let Q : ProfileKernel κ V (E 1) :=
    (K.pullback (fun v => L v / d) (by fun_prop) hκ hκ1 hlip).postprocess
      (fun z => scalarE1 (d * z)) (scalarE1_measurable.comp (by fun_prop))
  refine ⟨Q, iSup_le fun h => ?_⟩
  change (∫⁻ z, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (a h)) z
    ∂Q.kernel (A h)) ≤ _
  simp only [Q, ProfileKernel.postprocess_kernel, ProfileKernel.pullback_kernel_apply, hL]
  have hm : Measurable (fun z : ℝ => scalarE1 (d * z)) :=
    scalarE1_measurable.comp (by fun_prop)
  rw [lintegral_map (measurable_quadraticLoss _ _) hm]
  simp_rw [quadraticLoss_scalarE1]
  have he (z : ℝ) : (d * z - a h) ^ 2 = d ^ 2 * (z - a h / d) ^ 2 := by
    field_simp
  simp_rw [he, ENNReal.ofReal_mul (sq_nonneg d)]
  rw [lintegral_const_mul _ (by fun_prop)]
  apply mul_le_mul' le_rfl
  exact (le_iSup (ProfileKernel.scalarCenteredSecondMoment K) (a h / d)).trans hK.le

private theorem scalarSlice_lower
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : H →L[ℝ] V) (a : H →L[ℝ] ℝ) (h : H)
    (d : ℝ) (hd : 0 < d) (hh : ‖A h‖ ≤ 1) (hah : a h = d)
    (K : ProfileKernel κ V (E 1)) :
    ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (scalarProfileMoment κ) ≤
      ambientScoreSliceRisk K A (fun h => scalarE1 (a h))
        (ContinuousLinearMap.id ℝ (E 1)) := by
  have hlip (s t : ℝ) : dist (A (s • h)) (A (t • h)) ≤ dist s t := by
    rw [dist_eq_norm, ← map_sub, ← sub_smul, map_smul, norm_smul, dist_eq_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) hh
  let Q : ProfileKernel κ ℝ ℝ :=
    (K.pullback (fun t : ℝ => A (t • h))
      (show Continuous (fun t : ℝ => A (t • h)) from A.continuous.comp (by fun_prop)).measurable hκ hκ1 hlip).postprocess
      (fun z => z 0 / d) (by fun_prop)
  have hr (t : ℝ) : ENNReal.ofReal (d ^ 2) * ProfileKernel.scalarCenteredSecondMoment Q t =
      ∫⁻ z, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (a (t • h))) z
        ∂K.kernel (A (t • h)) := by
    simp only [ProfileKernel.scalarCenteredSecondMoment, Q,
      ProfileKernel.postprocess_kernel, ProfileKernel.pullback_kernel_apply]
    rw [lintegral_map (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr
    intro z
    rw [scalarSlice_loss, ← ENNReal.ofReal_mul (sq_nonneg d)]
    congr 1
    simp only [map_smul, smul_eq_mul, hah]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (d ^ 2) * ⨆ t, ProfileKernel.scalarCenteredSecondMoment Q t :=
      mul_le_mul' le_rfl (scalarProfile_worstSecondMoment_lower_bound Q hκ hκ1)
    _ = ⨆ t, ∫⁻ z, quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
        (scalarE1 (a (t • h))) z ∂K.kernel (A (t • h)) := by
      rw [ENNReal.mul_iSup]
      exact iSup_congr hr
    _ ≤ _ := by
      unfold ambientScoreSliceRisk
      exact iSup_le fun t => le_iSup
        (fun k : H => ∫⁻ z, quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
          (scalarE1 (a k)) z ∂K.kernel (A k)) (t • h)

/-- The scalar ambient extension problem has the sharp support-function value,
and a single actual ambient profile kernel attains it. This is
`lem:abstract-scalar-reduction` and `eq:abstract-scalar-reduction` from the DP
supplement, retaining the full Markov competition and both profile endpoints. -/
theorem exists_ambientProfileConstant_scalar_attaining
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : H →L[ℝ] V) (a : H →L[ℝ] ℝ) (hA : Function.Injective A) :
    ∃ K : ProfileKernel κ V (E 1),
      ambientScoreSliceRisk K A (fun h => scalarE1 (a h))
        (ContinuousLinearMap.id ℝ (E 1)) =
          ENNReal.ofReal (scalarSliceDualNorm A a ^ 2 * scalarProfileMoment κ) ∧
      ambientProfileConstant κ A (fun h => scalarE1 (a h))
        (ContinuousLinearMap.id ℝ (E 1)) =
          ENNReal.ofReal (scalarSliceDualNorm A a ^ 2 * scalarProfileMoment κ) := by
  obtain ⟨hd, ⟨h, hh, hah⟩, L, hL, hLn⟩ := scalarSliceDualNorm_duality A a hA
  by_cases hd0 : scalarSliceDualNorm A a = 0
  · have hL0 : L = 0 := norm_eq_zero.mp (hLn.trans hd0)
    have ha (k : H) : a k = 0 := by rw [← hL k, hL0]; rfl
    let Q : ProfileKernel κ V (E 1) := ProfileKernel.constant κ (Measure.dirac 0) hκ
    have hQ : ambientScoreSliceRisk Q A (fun h => scalarE1 (a h))
        (ContinuousLinearMap.id ℝ (E 1)) = 0 := by
      simp [ambientScoreSliceRisk, Q, ProfileKernel.constant, ha, scalarE1, quadraticLoss]
    refine ⟨Q, ?_, ?_⟩
    · simpa [hd0] using hQ
    · simp only [hd0, zero_pow (by decide : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero]
      exact le_antisymm (iInf_le_of_le Q hQ.le) bot_le
  · have hpos : 0 < scalarSliceDualNorm A a := lt_of_le_of_ne hd (Ne.symm hd0)
    have hlo (K : ProfileKernel κ V (E 1)) :=
      scalarSlice_lower hκ hκ1 A a h _ hpos hh hah K
    obtain ⟨K, hK⟩ := scalarSlice_upper hκ hκ1 A a L _ hpos hL hLn
    have heq := le_antisymm hK (hlo K)
    rw [← ENNReal.ofReal_mul (sq_nonneg _)] at heq
    refine ⟨K, heq, le_antisymm (iInf_le_of_le K heq.le) ?_⟩
    apply le_iInf
    intro Q
    simpa only [ENNReal.ofReal_mul (sq_nonneg _)] using hlo Q

/-- Exact full-class scalar slice minimax constant, including zero-dimensional
parameter spaces and the zero functional. -/
theorem ambientProfileConstant_scalar_eq
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : H →L[ℝ] V) (a : H →L[ℝ] ℝ) (hA : Function.Injective A) :
    ambientProfileConstant κ A (fun h => scalarE1 (a h))
      (ContinuousLinearMap.id ℝ (E 1)) =
        ENNReal.ofReal (scalarSliceDualNorm A a ^ 2 * scalarProfileMoment κ) := by
  obtain ⟨K, _, hK⟩ := exists_ambientProfileConstant_scalar_attaining hκ hκ1 A a hA
  exact hK

end FormalDP
