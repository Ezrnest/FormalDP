import FormalDP.Statistics.Decision.Minimax
import FormalDP.PrivateStatistics.Risk.ScalarProfileLocation
import FormalDP.PrivateStatistics.ScalarProfileTightness
import FormalDP.PrivateStatistics.Risk.ScalarProfileMixtureLimit
import FormalDP.PrivateStatistics.Risk.ScalarProfileMinimax
import FormalDP.Probability.RealAdditiveMoments

/-! Sharp profile risk for scalar location experiments with centered input noise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP

/-- Minimax risk over all scalar profile kernels in the location experiment. -/
def scalarLocationMinimaxRisk (κ : ℝ) (P : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  Minimax.value (fun K : ProfileKernel κ ℝ ℝ => K.scalarLocationRisk (P : Measure ℝ))

/-- The canonical additive channel has constant sharp location risk. -/
theorem exists_scalarLocationRisk_attaining_additive {κ : ℝ}
    (P : ProbabilityMeasure ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0) :
    ∃ A : ScalarSymmetricAtomlessAdditiveProfile κ,
      A.noiseSecondMoment = ENNReal.ofReal (scalarProfileMoment κ) ∧
      ∀ t : ℝ, A.kernel.scalarLocationRisk (P : Measure ℝ) t =
        probabilityMeasureRealSecondMoment P + ENNReal.ofReal (scalarProfileMoment κ) := by
  obtain ⟨A, hA⟩ := exists_scalarProfileMoment_attaining_additive hκ hκ1
  let Q : ProbabilityMeasure ℝ := ⟨A.noise, A.probability⟩
  have hQ : probabilityMeasureRealSecondMoment Q =
      ENNReal.ofReal (scalarProfileMoment κ) := hA
  have hsum := additiveOutputProbabilityMeasure_realSecondMoment_eq_of_finite P Q
    hP2 (by rw [hQ]; exact ENNReal.ofReal_ne_top) hPmean
  refine ⟨A, hA, fun t => ?_⟩
  rw [A.kernel.scalarLocationRisk_additive P Q A.additive t]
  change probabilityMeasureRealSecondMoment (additiveOutputProbabilityMeasure P Q) = _
  rw [hsum.2, hQ]

private theorem scalarLocationRisk_lower_bound_of_folnerZero_tendsto {κ : ℝ}
    (P : ProbabilityMeasure ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0)
    (K : ProfileKernel κ ℝ ℝ) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (μ : ProbabilityMeasure ℝ)
    (hμ : Tendsto (fun n => K.scalarFolnerZeroLaw (T n) hκ hκ1) atTop (𝓝 μ)) :
    probabilityMeasureRealSecondMoment P + ENNReal.ofReal (scalarProfileMoment κ) ≤
      ⨆ t, K.scalarLocationRisk (P : Measure ℝ) t := by
  let C := ⨆ t, K.scalarLocationRisk (P : Measure ℝ) t
  change _ ≤ C
  by_cases hC : C = ∞
  · rw [hC]; exact le_top
  have hmoment : probabilityMeasureRealSecondMoment (additiveOutputProbabilityMeasure P μ) ≤ C :=
    K.scalarFolnerOutputProbabilityMeasure_secondMoment_le hκ hκ1 T hT μ hμ P C
      (fun n => K.scalarFolnerAverage_mixture_secondMoment_le (P : Measure ℝ)
        (T n) hκ hκ1 le_rfl)
  have hsplit := additiveOutputProbabilityMeasure_realSecondMoment_eq P μ hP2 hPmean
    (ne_top_of_le_ne_top hC hmoment)
  have hweak := K.scalarFolnerAverage_tendsto_additive_of_zero hκ hκ1 T hT μ hμ
  let A := ProfileKernel.additiveOfWeakLimit
    (fun n => K.scalarFolnerAverage (T n) hκ hκ1) μ hweak
  have hA : ∀ x, A.kernel x = (μ : Measure ℝ).map (fun z => x + z) :=
    ProfileKernel.additiveOfWeakLimit_kernel_apply _ μ hweak
  have hnoise := additiveProfile_secondMoment_lower_bound_of_symmetrization
    (μ : Measure ℝ) A hA hκ hκ1
  calc
    _ ≤ probabilityMeasureRealSecondMoment P + probabilityMeasureRealSecondMoment μ :=
      add_le_add le_rfl hnoise
    _ = probabilityMeasureRealSecondMoment (additiveOutputProbabilityMeasure P μ) := hsplit.2.symm
    _ ≤ C := hmoment

/-- Full-class lower bound for centered location noise with positive mass near zero.
The zero-fiber limit is extracted from actual mixed-output risk bounds. -/
theorem scalarLocationRisk_lower_bound {κ : ℝ}
    (P : ProbabilityMeasure ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0)
    (hPball : ∀ r : ℝ, 0 < r → 0 < (P : Measure ℝ) {x : ℝ | |x| ≤ r})
    (K : ProfileKernel κ ℝ ℝ) :
    probabilityMeasureRealSecondMoment P + ENNReal.ofReal (scalarProfileMoment κ) ≤
      ⨆ t, K.scalarLocationRisk (P : Measure ℝ) t := by
  let C := ⨆ t, K.scalarLocationRisk (P : Measure ℝ) t
  by_cases hC : C = ∞
  · change _ ≤ C
    rw [hC]; exact le_top
  let H : ℕ → ProfileKernel κ ℝ ℝ :=
    fun n => K.scalarFolnerAverage ((n + 1 : ℕ) : ℝ) hκ hκ1
  have h2 (n : ℕ) :
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂((P : Measure ℝ).bind (H n).kernel)) ≤
        C := by
    exact K.scalarFolnerAverage_mixture_secondMoment_le (P : Measure ℝ)
      ((n + 1 : ℕ) : ℝ) hκ hκ1 le_rfl
  obtain ⟨u, μ, hu, hμ⟩ :=
    profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_secondMoment_ennreal H P hκ hκ1
      (by simpa only [Real.norm_eq_abs] using hPball) C hC h2
  have hT : Tendsto (fun n => ((u n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hu.tendsto_atTop)
  exact scalarLocationRisk_lower_bound_of_folnerZero_tendsto P hκ hκ1 hP2 hPmean K
    (fun n => ((u n + 1 : ℕ) : ℝ)) hT μ hμ

/-- Sharp minimax value over all scalar profile channels in the location experiment. -/
theorem scalarLocationMinimaxRisk_eq {κ : ℝ}
    (P : ProbabilityMeasure ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0)
    (hPball : ∀ r : ℝ, 0 < r → 0 < (P : Measure ℝ) {x : ℝ | |x| ≤ r}) :
    scalarLocationMinimaxRisk κ P =
      probabilityMeasureRealSecondMoment P + ENNReal.ofReal (scalarProfileMoment κ) := by
  apply le_antisymm
  · obtain ⟨A, _, hA⟩ := exists_scalarLocationRisk_attaining_additive P hκ hκ1 hP2 hPmean
    exact iInf_le_of_le A.kernel (iSup_le (fun t => (hA t).le))
  · exact le_iInf (scalarLocationRisk_lower_bound P hκ hκ1 hP2 hPmean hPball)

/-- The minimax value is achieved by a canonical additive profile channel. -/
theorem scalarLocationMinimaxRisk_attained {κ : ℝ}
    (P : ProbabilityMeasure ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0)
    (hPball : ∀ r : ℝ, 0 < r → 0 < (P : Measure ℝ) {x : ℝ | |x| ≤ r}) :
    ∃ A : ScalarSymmetricAtomlessAdditiveProfile κ,
      (⨆ t, A.kernel.scalarLocationRisk (P : Measure ℝ) t) = scalarLocationMinimaxRisk κ P := by
  obtain ⟨A, _, hA⟩ := exists_scalarLocationRisk_attaining_additive P hκ hκ1 hP2 hPmean
  refine ⟨A, ?_⟩
  rw [scalarLocationMinimaxRisk_eq P hκ hκ1 hP2 hPmean hPball]
  simp_rw [hA]
  exact iSup_const

/- The normalized minimax functional for the experiment
`a * u + X`, where `X` has law `P`. -/
def scalarScaledLocationMinimaxRisk
    (κ : ℝ) (P : ProbabilityMeasure ℝ) (a : ℝ) : ℝ≥0∞ :=
  Minimax.value (fun K : ProfileKernel κ ℝ ℝ => K.scalarScaledLocationRisk (P : Measure ℝ) a)

theorem scalarScaledLocationMinimaxRisk_le
    {κ : ℝ} (P : ProbabilityMeasure ℝ) (a : ℝ)
    (K : ProfileKernel κ ℝ ℝ) :
    scalarScaledLocationMinimaxRisk κ P a ≤
      ⨆ u : ℝ, ProfileKernel.scalarScaledLocationRisk K (P : Measure ℝ) a u :=
  Minimax.value_le _ K

/-- Rescaling the action transports the minimax value for any input law.
Neither attainment nor a moment assumption is needed for this comparison. -/
theorem scalarScaledLocationMinimaxRisk_eq_inv_mul {κ : ℝ}
    (P : ProbabilityMeasure ℝ) (a : ℝ) (ha : a ≠ 0) :
    scalarScaledLocationMinimaxRisk κ P a =
      (ENNReal.ofReal (a ^ 2))⁻¹ * scalarLocationMinimaxRisk κ P := by
  have hq : ENNReal.ofReal (a ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero ha)).ne'
  unfold scalarScaledLocationMinimaxRisk scalarLocationMinimaxRisk
  apply le_antisymm
  · rw [← ENNReal.mul_le_mul_iff_right hq ENNReal.ofReal_ne_top,
      ENNReal.mul_inv_cancel_left hq ENNReal.ofReal_ne_top]
    refine Minimax.mul_compare _ _ _ (fun K => K.postprocess (fun z => z / a) (by fun_prop)) ?_
    intro K u
    refine ⟨a * u, ?_⟩
    rw [ProfileKernel.scalarScaledLocationRisk_postprocess_div _ _ _ _ ha,
      ENNReal.mul_inv_cancel_left hq ENNReal.ofReal_ne_top]
  · refine Minimax.mul_compare _ _ _ (fun K => K.postprocess (fun z => a * z) (by fun_prop)) ?_
    intro K t
    refine ⟨t / a, ?_⟩
    rw [ENNReal.inv_mul_le_iff hq ENNReal.ofReal_ne_top,
      ← ProfileKernel.scalarLocationRisk_postprocess_mul, show a * (t / a) = t by field_simp]

/- Scaling the action gives a normalized minimax identity for every centered
finite-second-moment input law satisfying the local small-ball condition. -/
theorem scalarScaledLocationMinimaxRisk_eq
    {κ : ℝ} (P : ProbabilityMeasure ℝ) (a : ℝ) (ha : a ≠ 0)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0)
    (hPball : ∀ r : ℝ, 0 < r → 0 < (P : Measure ℝ) {x : ℝ | |x| ≤ r}) :
    scalarScaledLocationMinimaxRisk κ P a =
      (ENNReal.ofReal (a ^ 2))⁻¹ *
        (probabilityMeasureRealSecondMoment P +
          ENNReal.ofReal (scalarProfileMoment κ)) := by
  rw [scalarScaledLocationMinimaxRisk_eq_inv_mul P a ha,
    scalarLocationMinimaxRisk_eq P hκ hκ1 hP2 hPmean hPball]

end FormalDP
