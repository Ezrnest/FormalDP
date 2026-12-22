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
  ⨅ K : ProfileKernel κ ℝ ℝ, ⨆ t : ℝ, K.scalarLocationRisk (P : Measure ℝ) t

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
  ⨅ K : ProfileKernel κ ℝ ℝ,
    ⨆ u : ℝ, ProfileKernel.scalarScaledLocationRisk K (P : Measure ℝ) a u

theorem scalarScaledLocationMinimaxRisk_le
    {κ : ℝ} (P : ProbabilityMeasure ℝ) (a : ℝ)
    (K : ProfileKernel κ ℝ ℝ) :
    scalarScaledLocationMinimaxRisk κ P a ≤
      ⨆ u : ℝ, ProfileKernel.scalarScaledLocationRisk K (P : Measure ℝ) a u :=
  iInf_le _ K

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
  let c : ℝ≥0∞ := probabilityMeasureRealSecondMoment P +
    ENNReal.ofReal (scalarProfileMoment κ)
  let q : ℝ≥0∞ := ENNReal.ofReal (a ^ 2)
  have hq0 : q ≠ 0 := by
    dsimp [q]
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero ha)).ne'
  have hqtop : q ≠ ∞ := by
    dsimp [q]
    exact ENNReal.ofReal_ne_top
  obtain ⟨A, hA, hArisk⟩ :=
    exists_scalarLocationRisk_attaining_additive P hκ hκ1 hP2 hPmean
  have hupper : scalarScaledLocationMinimaxRisk κ P a ≤ q⁻¹ * c := by
    refine (iInf_le_of_le
      (A.kernel.postprocess (fun z => z / a) (by fun_prop)) ?_)
    apply iSup_le
    intro u
    rw [ProfileKernel.scalarScaledLocationRisk_postprocess_div
      A.kernel (P : Measure ℝ) a u ha, hArisk]
  have hlower : q⁻¹ * c ≤ scalarScaledLocationMinimaxRisk κ P a := by
    apply le_iInf
    intro K
    have hK := scalarLocationRisk_lower_bound P hκ hκ1 hP2 hPmean hPball
      (K.postprocess (fun z => a * z) (by fun_prop))
    have hscale := ProfileKernel.scalarLocationRisk_postprocess_mul_iSup K
      (P : Measure ℝ) a ha
    have hprod : c ≤ q *
        (⨆ u : ℝ, ProfileKernel.scalarScaledLocationRisk K (P : Measure ℝ) a u) := by
      dsimp [c, q]
      rw [← hscale]
      exact hK
    calc
      q⁻¹ * c ≤ q⁻¹ *
          (q * (⨆ u : ℝ, ProfileKernel.scalarScaledLocationRisk K
            (P : Measure ℝ) a u)) := mul_le_mul_right hprod q⁻¹
      _ = ⨆ u : ℝ, ProfileKernel.scalarScaledLocationRisk K (P : Measure ℝ) a u := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqtop, one_mul]
  dsimp [q, c] at hupper hlower ⊢
  exact le_antisymm hupper hlower

end FormalDP
