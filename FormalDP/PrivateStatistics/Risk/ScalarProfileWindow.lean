import FormalDP.Statistics.Decision.OnePointRisk
import FormalDP.PrivateStatistics.Risk.ScalarProfileLocationMinimax
import FormalDP.PrivateStatistics.Risk.ScalarProfileGaussian
import FormalDP.Probability.KernelWeakConvergence

/-!
# Scalar location minimax over expanding windows

The scalar limit-experiment step in `lem:expanding-window-count-risk`.
Growing finite windows select varying near-optimal kernels. Translation
averaging and compactness identify an additive profile limit and prove the
full-location lower bound. Transfer from actual count experiments is separate.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace FormalDP
namespace ProfileKernel

lemma uniformLocationLaw_ae_mem_Icc_radius (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ a : ℝ ∂uniformLocationLaw 0 (2 * T), a ∈ Set.Icc (-T) T := by
  rw [uniformLocationLaw]
  apply (ae_map_iff (by fun_prop) measurableSet_Icc).2
  filter_upwards [uniformHalfLaw_ae_mem_Icc] with z hz
  constructor <;> nlinarith [hz.1, hz.2]

lemma scalarLocationRisk_average_le_of_window
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (P : Measure ℝ)
    [IsProbabilityMeasure P] (T R t : ℝ) (hT : 0 ≤ T)
    (C : ℝ≥0∞) (hwindow : ∀ s ∈ Set.Icc (-R) R,
      scalarLocationRisk K P s ≤ C) (hreach : |t| + T ≤ R)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    scalarLocationRisk (scalarFolnerAverage K T hκ hκ1) P t ≤ C := by
  rw [scalarFolnerAverage, scalarLocationRisk_scalarProfileAverage]
  calc
    _ ≤ ∫⁻ _ : ℝ, C ∂uniformLocationLaw 0 (2 * T) := by
      apply lintegral_mono_ae
      filter_upwards [uniformLocationLaw_ae_mem_Icc_radius T hT] with a ha
      apply hwindow
      have haa : |a| ≤ T := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      constructor
      · nlinarith [neg_abs_le t, neg_abs_le a]
      · nlinarith [le_abs_self t, le_abs_self a]
    _ = C := by simp

def scalarLocationWindowMinimaxRisk
    (κ : ℝ) (P : ProbabilityMeasure ℝ) (R : ℕ) : ℝ≥0∞ :=
  ⨅ K : ProfileKernel κ ℝ ℝ,
    ⨆ t : ℝ, ⨆ (_ : t ∈ Set.Icc (-(R : ℝ)) R),
      K.scalarLocationRisk (P : Measure ℝ) t

theorem scalarLocationWindowMinimaxRisk_iSup_eq
    {κ : ℝ} (P : ProbabilityMeasure ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0)
    (hPball : ∀ r : ℝ, 0 < r →
      0 < (P : Measure ℝ) {x : ℝ | |x| ≤ r}) :
    (⨆ R : ℕ, scalarLocationWindowMinimaxRisk κ P R) =
      scalarLocationMinimaxRisk κ P := by
  apply le_antisymm
  · apply iSup_le
    intro R
    rw [scalarLocationWindowMinimaxRisk]
    apply le_iInf
    intro K
    calc
      (⨅ K' : ProfileKernel κ ℝ ℝ,
          ⨆ t : ℝ, ⨆ (_ : t ∈ Set.Icc (-(R : ℝ)) R),
            scalarLocationRisk K' (P : Measure ℝ) t) ≤
          ⨆ t : ℝ, ⨆ (_ : t ∈ Set.Icc (-(R : ℝ)) R),
            scalarLocationRisk K (P : Measure ℝ) t := iInf_le _ K
      _ ≤ ⨆ t : ℝ, scalarLocationRisk K (P : Measure ℝ) t := by
        apply iSup_le
        intro t
        apply iSup_le
        intro ht
        exact le_iSup (scalarLocationRisk K (P : Measure ℝ)) t
  · let V : ℝ≥0∞ := scalarLocationMinimaxRisk κ P
    have hVeq : V = probabilityMeasureRealSecondMoment P +
        ENNReal.ofReal (scalarProfileMoment κ) :=
      scalarLocationMinimaxRisk_eq P hκ hκ1 hP2 hPmean hPball
    have hVfinite : V ≠ ∞ := by
      rw [hVeq]
      exact ENNReal.add_ne_top.mpr ⟨hP2, ENNReal.ofReal_ne_top⟩
    have hS : (⨆ R : ℕ, scalarLocationWindowMinimaxRisk κ P R) ≤ V := by
      apply iSup_le
      intro R
      rw [scalarLocationWindowMinimaxRisk]
      apply le_iInf
      intro K
      calc
        (⨅ K' : ProfileKernel κ ℝ ℝ,
            ⨆ t : ℝ, ⨆ (_ : t ∈ Set.Icc (-(R : ℝ)) R),
              scalarLocationRisk K' (P : Measure ℝ) t) ≤
            ⨆ t : ℝ, ⨆ (_ : t ∈ Set.Icc (-(R : ℝ)) R),
              scalarLocationRisk K (P : Measure ℝ) t := iInf_le _ K
        _ ≤ ⨆ t : ℝ, scalarLocationRisk K (P : Measure ℝ) t := by
          apply iSup_le
          intro t
          apply iSup_le
          intro ht
          exact le_iSup (scalarLocationRisk K (P : Measure ℝ)) t
    have hε : ∀ e : NNReal, 0 < e → V ≤
        (⨆ R : ℕ, scalarLocationWindowMinimaxRisk κ P R) + (e : ℝ≥0∞) := by
      intro e he
      let C : ℝ≥0∞ := (⨆ R : ℕ, scalarLocationWindowMinimaxRisk κ P R) + (e : ℝ≥0∞)
      have hCfin : C ≠ ∞ := by
        exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hVfinite hS,
          ENNReal.coe_ne_top⟩
      have hSC : (⨆ R : ℕ, scalarLocationWindowMinimaxRisk κ P R) < C := by
        exact ENNReal.lt_add_right (ne_top_of_le_ne_top hVfinite hS)
          (ENNReal.coe_ne_zero.mpr he.ne')
      let R : ℕ → ℕ := fun n => (n + 1) ^ 2
      have hRlt (n : ℕ) : scalarLocationWindowMinimaxRisk κ P (R n) < C := by
        exact (lt_of_le_of_lt (le_iSup (fun r : ℕ =>
          scalarLocationWindowMinimaxRisk κ P r) (R n)) hSC)
      have hchoose (n : ℕ) : ∃ K : ProfileKernel κ ℝ ℝ,
          (⨆ t : ℝ, ⨆ (_ : t ∈ Set.Icc (-((R n : ℕ) : ℝ)) (R n : ℕ)),
            K.scalarLocationRisk (P : Measure ℝ) t) < C := by
        exact (iInf_lt_iff).mp (hRlt n)
      choose K hK using hchoose
      let T : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)
      have hTpos (n : ℕ) : 0 ≤ T n := by
        dsimp [T]
        positivity
      have hwindow (n : ℕ) (t : ℝ)
          (ht : t ∈ Set.Icc (-((R n : ℕ) : ℝ)) (R n : ℕ)) :
          scalarLocationRisk (K n) (P : Measure ℝ) t ≤ C := by
        have hle1 : scalarLocationRisk (K n) (P : Measure ℝ) t ≤
            ⨆ (_ : t ∈ Set.Icc (-((R n : ℕ) : ℝ)) (R n : ℕ)),
              scalarLocationRisk (K n) (P : Measure ℝ) t :=
          le_iSup (fun (_ : t ∈ Set.Icc (-((R n : ℕ) : ℝ)) (R n : ℕ)) =>
            scalarLocationRisk (K n) (P : Measure ℝ) t) ht
        have hle2 := le_iSup (fun s : ℝ =>
            ⨆ (_ : s ∈ Set.Icc (-((R n : ℕ) : ℝ)) (R n : ℕ)),
              scalarLocationRisk (K n) (P : Measure ℝ) s) t
        have hle := hle1.trans (hle2.trans (le_of_lt (hK n)))
        exact hle
      let H : ℕ → ProfileKernel κ ℝ ℝ := fun n =>
        scalarFolnerAverage (K n) (T n) hκ hκ1
      have hzero (n : ℕ) : scalarLocationRisk (H n) (P : Measure ℝ) 0 ≤ C := by
        dsimp [H]
        apply scalarLocationRisk_average_le_of_window (K n) (P : Measure ℝ)
          (T n) (R n) 0 (hTpos n) C (hwindow n)
        dsimp [T, R]
        norm_num [pow_two]
        exact_mod_cast (Nat.le_mul_self (n + 1))
      have hzeroMoment (n : ℕ) :
          (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂
            ((P : Measure ℝ).bind (H n).kernel)) ≤ C := by
        rw [← scalarLocationRisk_zero_eq_bind]
        exact hzero n
      obtain ⟨u, μ, hu, hμ⟩ :=
        profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_secondMoment_ennreal
          H P hκ hκ1 (by simpa only [Real.norm_eq_abs] using hPball) C hCfin hzeroMoment
      let H' : ℕ → ProfileKernel κ ℝ ℝ := fun n => H (u n)
      have hμ' : Tendsto (fun n => scalarFolnerZeroLaw (K (u n)) (T (u n)) hκ hκ1)
          atTop (𝓝 μ) := by
        simpa only [H, scalarFolnerZeroLaw, profileKernelZeroProbabilityMeasure] using hμ
      have hfiber : ∀ x : ℝ, Tendsto (β := ProbabilityMeasure ℝ)
          (fun n => (⟨(H' n).kernel x, inferInstance⟩ : ProbabilityMeasure ℝ))
          atTop (@nhds (ProbabilityMeasure ℝ) ProbabilityMeasure.instTopologicalSpace
            (translatedProbabilityMeasure x μ)) := by
        intro x
        have htrans := translatedProbabilityMeasure_tendsto x _ μ hμ'
        apply probabilityMeasure_tendsto_of_varying_probabilityTV _ _ _ htrans
        have hbound : Tendsto (fun n => probabilityTV
            (uniformLocationLaw 0 (2 * T (u n)))
            (uniformLocationLaw x (2 * T (u n)))) atTop (𝓝 0) := by
          exact (uniformLocationLaw_probabilityTV_shift_tendsto_zero x).comp
            ((tendsto_natCast_atTop_atTop.comp
              ((tendsto_add_atTop_nat 1).comp hu.tendsto_atTop)))
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ => bot_le)
        intro n
        simpa [H', H] using
          (scalarFolnerAverage_probabilityTV_le (K (u n)) (T (u n)) x hκ hκ1)
      have hfiber' : ∀ᵐ x : ℝ ∂(P : Measure ℝ),
          Tendsto (β := ProbabilityMeasure ℝ)
            (fun n => (⟨(H' n).kernel x, inferInstance⟩ : ProbabilityMeasure ℝ))
            atTop (𝓝 (⟨(additiveNoiseKernel μ) x, by infer_instance⟩ : ProbabilityMeasure ℝ)) := by
        filter_upwards [] with x
        have heq : (⟨(additiveNoiseKernel μ) x, by infer_instance⟩ : ProbabilityMeasure ℝ) =
            translatedProbabilityMeasure x μ := by
          apply Subtype.ext
          exact additiveNoiseKernel_apply μ x
        exact heq ▸ hfiber x
      have hweakOut0 := kernelOutputProbabilityMeasure_tendsto_of_fiberwise
        (fun n => (H' n).kernel) (additiveNoiseKernel μ) P hfiber'
      have hweakOut : Tendsto
          (fun n => kernelOutputProbabilityMeasure (H' n).kernel P) atTop
          (𝓝 (additiveOutputProbabilityMeasure P μ)) := by
        have heq : kernelOutputProbabilityMeasure (additiveNoiseKernel μ) P =
            additiveOutputProbabilityMeasure P μ := by
          apply Subtype.ext
          change (P : Measure ℝ).bind (additiveNoiseKernel μ) = _
          exact additiveNoiseBindProbabilityMeasure_eq_output_measure P μ
        simpa [heq] using hweakOut0
      have hmomentOut :
          (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂
            (additiveOutputProbabilityMeasure P μ : Measure ℝ)) ≤ C := by
        have hlsc := real_secondMoment_le_liminf_of_weak_tendsto
          (fun n => kernelOutputProbabilityMeasure (H' n).kernel P)
          (additiveOutputProbabilityMeasure P μ) hweakOut
        exact hlsc.trans (liminf_le_of_frequently_le'
          (Filter.Frequently.of_forall (fun n => hzeroMoment (u n))))
      have hsplit := additiveOutputProbabilityMeasure_realSecondMoment_eq P μ hP2 hPmean
        (ne_top_of_le_ne_top hCfin hmomentOut)
      let A : ProfileKernel κ ℝ ℝ := ProfileKernel.additiveOfWeakLimit H' μ hfiber
      have hA : ∀ x, A.kernel x = (μ : Measure ℝ).map (fun z => x + z) :=
        ProfileKernel.additiveOfWeakLimit_kernel_apply _ μ hfiber
      have hnoise := additiveProfile_secondMoment_lower_bound_of_symmetrization
        (μ : Measure ℝ) A hA hκ hκ1
      have hVleC : V ≤ C := by
        rw [hVeq]
        calc
          probabilityMeasureRealSecondMoment P + ENNReal.ofReal
              (scalarProfileMoment κ) ≤
              probabilityMeasureRealSecondMoment P +
                probabilityMeasureRealSecondMoment μ :=
            add_le_add le_rfl hnoise
          _ = probabilityMeasureRealSecondMoment
              (additiveOutputProbabilityMeasure P μ) := hsplit.2.symm
          _ ≤ C := hmomentOut
      exact hVleC
    exact ENNReal.le_of_forall_pos_le_add (fun e he _ => hε e he)

theorem gaussianLocationWindowMinimaxRisk_iSup_eq
    {κ : ℝ} (lam v : ℝ≥0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hlam : 0 < lam) :
    (⨆ R : ℕ, scalarLocationWindowMinimaxRisk κ
      (gaussianLocationProbabilityMeasure lam v) R) =
      ENNReal.ofReal ((lam : ℝ) * (v : ℝ)) +
        ENNReal.ofReal (scalarProfileMoment κ) := by
  rw [scalarLocationWindowMinimaxRisk_iSup_eq
    (gaussianLocationProbabilityMeasure lam v) hκ hκ1]
  · exact gaussianLocationMinimaxRisk_eq lam v hκ hκ1 hlam
  · rw [gaussianLocationProbabilityMeasure_secondMoment]
    exact ENNReal.coe_ne_top
  · exact gaussianLocationProbabilityMeasure_mean lam v
  · intro r hr
    exact gaussianLocationProbabilityMeasure_smallBall lam v hr


/-- Finite windows for observation `a*u + X` and target `u`. -/
def scalarScaledLocationWindowMinimaxRisk
    (κ : ℝ) (P : ProbabilityMeasure ℝ) (a : ℝ) (R : ℕ) : ℝ≥0∞ :=
  ⨅ K : ProfileKernel κ ℝ ℝ,
    ⨆ u : ℝ, ⨆ (_ : u ∈ Set.Icc (-(R : ℝ)) R),
      K.scalarScaledLocationRisk (P : Measure ℝ) a u

/-- Scaling actions and using cofinal windows preserves the full-location
minimax value after exhausting all finite normalized windows. -/
theorem scalarScaledLocationWindowMinimaxRisk_iSup_eq
    {κ : ℝ} (P : ProbabilityMeasure ℝ) (a : ℝ) (ha : a ≠ 0)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0)
    (hPball : ∀ r : ℝ, 0 < r → 0 < (P : Measure ℝ) {x : ℝ | |x| ≤ r}) :
    (⨆ R : ℕ, scalarScaledLocationWindowMinimaxRisk κ P a R) =
      scalarScaledLocationMinimaxRisk κ P a := by
  let q : ℝ≥0∞ := ENNReal.ofReal (a ^ 2)
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero ha)).ne'
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  apply le_antisymm
  · apply iSup_le
    intro R
    apply le_iInf
    intro K
    refine (iInf_le_of_le K ?_)
    apply iSup_le
    intro u
    apply iSup_le
    intro hu
    exact le_iSup _ u
  · rw [scalarScaledLocationMinimaxRisk_eq P a ha hκ hκ1 hP2 hPmean hPball]
    rw [← scalarLocationMinimaxRisk_eq P hκ hκ1 hP2 hPmean hPball,
      ← scalarLocationWindowMinimaxRisk_iSup_eq P hκ hκ1 hP2 hPmean hPball]
    change q⁻¹ * (⨆ R : ℕ, scalarLocationWindowMinimaxRisk κ P R) ≤ _
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro R
    obtain ⟨N, hN⟩ := exists_nat_ge ((R : ℝ) / |a|)
    have hcompare : scalarLocationWindowMinimaxRisk κ P R ≤
        q * scalarScaledLocationWindowMinimaxRisk κ P a N := by
      rw [scalarScaledLocationWindowMinimaxRisk, ENNReal.mul_iInf_of_ne hq0 hqtop]
      apply le_iInf
      intro K
      refine (iInf_le_of_le (K.postprocess (fun z => a * z) (by fun_prop)) ?_)
      rw [ENNReal.mul_iSup]
      apply iSup_le
      intro t
      apply iSup_le
      intro ht
      have hu : t / a ∈ Set.Icc (-(N : ℝ)) N := by
        have hnorm : |t / a| ≤ (N : ℝ) := by
          rw [abs_div]
          exact (div_le_div_of_nonneg_right (abs_le.mpr ht) (abs_nonneg a)).trans hN
        exact abs_le.mp hnorm
      have heq : a * (t / a) = t := by field_simp
      apply le_iSup_of_le (t / a)
      rw [ENNReal.mul_iSup]
      apply le_iSup_of_le hu
      rw [← scalarLocationRisk_postprocess_mul, heq]
    calc
      q⁻¹ * scalarLocationWindowMinimaxRisk κ P R ≤
          q⁻¹ * (q * scalarScaledLocationWindowMinimaxRisk κ P a N) :=
        mul_le_mul_right hcompare _
      _ = scalarScaledLocationWindowMinimaxRisk κ P a N := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqtop, one_mul]
      _ ≤ ⨆ R : ℕ, scalarScaledLocationWindowMinimaxRisk κ P a R := le_iSup _ N

/-- The normalized Gaussian window constant, including zero sampling variance. -/
theorem gaussianScaledWindowMinimaxRisk_iSup_eq
    {κ : ℝ} (lam v : ℝ≥0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (⨆ R : ℕ, scalarScaledLocationWindowMinimaxRisk κ
      (gaussianLocationProbabilityMeasure lam v) (Real.sqrt (1 + (lam : ℝ))) R) =
      (ENNReal.ofReal ((lam : ℝ) * (v : ℝ)) +
        ENNReal.ofReal (scalarProfileMoment κ)) / ENNReal.ofReal (1 + (lam : ℝ)) := by
  have ha : Real.sqrt (1 + (lam : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hP2 : probabilityMeasureRealSecondMoment
      (gaussianLocationProbabilityMeasure lam v) ≠ ∞ := by
    rw [gaussianLocationProbabilityMeasure_secondMoment]
    exact ENNReal.coe_ne_top
  rw [scalarScaledLocationWindowMinimaxRisk_iSup_eq
    _ _ ha hκ hκ1 hP2 (gaussianLocationProbabilityMeasure_mean lam v)
    (fun r hr => gaussianLocationProbabilityMeasure_smallBall lam v hr)]
  rw [scalarScaledLocationMinimaxRisk_eq _ _ ha hκ hκ1 hP2
    (gaussianLocationProbabilityMeasure_mean lam v)
    (fun r hr => gaussianLocationProbabilityMeasure_smallBall lam v hr)]
  rw [gaussianLocationProbabilityMeasure_secondMoment,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (lam : ℝ)), ENNReal.div_eq_inv_mul]
  congr 1
  congr 1
  simp only [ENNReal.ofReal_mul lam.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end ProfileKernel
end FormalDP

namespace FormalDP

/-! A common restored profile converts actual compact output limits into
finite-window minimax bounds without moment convergence assumptions. -/

def onePointScalarReadout (z : OnePoint (Fin 1 → ℝ)) : ℝ :=
  (onePointRestore 0 z) 0

lemma measurable_onePointScalarReadout : Measurable onePointScalarReadout :=
  (measurable_pi_apply 0).comp (measurable_onePointRestore 0)

theorem scalarScaledLocationRisk_le_liminf_of_compactified_output
    {κ : ℝ} (K : ProfileKernel κ ℝ (OnePoint (Fin 1 → ℝ)))
    (P : ProbabilityMeasure ℝ) (a h : ℝ)
    (μ : ℕ → ProbabilityMeasure (Fin 1 → ℝ))
    (hμ : Tendsto (fun n => onePointMap (μ n)) atTop
      (𝓝 (kernelOutputProbabilityMeasure K.kernel
        (P.map (by fun_prop : AEMeasurable (fun x : ℝ => a * h + x) P))))) :
    (K.postprocess onePointScalarReadout measurable_onePointScalarReadout).scalarScaledLocationRisk
      (P : Measure ℝ) a h ≤
      liminf (fun n => ∫⁻ z, ENNReal.ofReal (‖z - (fun _ : Fin 1 => h)‖ ^ 2)
        ∂(μ n : Measure (Fin 1 → ℝ))) atTop := by
  let Q := kernelOutputProbabilityMeasure K.kernel
    (P.map (by fun_prop : AEMeasurable (fun x : ℝ => a * h + x) P))
  have hpoint (z : OnePoint (Fin 1 → ℝ)) :
      ENNReal.ofReal ((onePointScalarReadout z - h)^2) ≤
        onePointSquaredLoss (fun _ : Fin 1 => h) z := by
    induction z using OnePoint.rec with
    | infty => exact le_top
    | coe z =>
      simp only [onePointScalarReadout, onePointRestore_coe, onePointSquaredLoss_coe]
      apply ENNReal.ofReal_le_ofReal
      have hb := norm_le_pi_norm (z - (fun _ : Fin 1 => h)) 0
      simp only [Pi.sub_apply, Real.norm_eq_abs] at hb
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hb
  have hmeas : Measurable (fun z => ENNReal.ofReal ((onePointScalarReadout z - h)^2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_onePointScalarReadout.sub_const h).pow_const 2)
  have hrisk :
      (K.postprocess onePointScalarReadout measurable_onePointScalarReadout).scalarScaledLocationRisk
        (P : Measure ℝ) a h =
        ∫⁻ z, ENNReal.ofReal ((onePointScalarReadout z - h)^2) ∂(Q : Measure _) := by
    dsimp [Q, kernelOutputProbabilityMeasure]
    rw [Measure.lintegral_bind K.kernel.aemeasurable hmeas.aemeasurable]
    rw [lintegral_map (Measurable.lintegral_kernel hmeas) (by fun_prop)]
    simp only [ProfileKernel.scalarScaledLocationRisk, ProfileKernel.postprocess_kernel]
    apply lintegral_congr
    intro x
    exact lintegral_map (by fun_prop) measurable_onePointScalarReadout
  rw [hrisk]
  exact (lintegral_mono hpoint).trans
    (onePointMap_squaredLoss_le_liminf μ Q hμ (fun _ : Fin 1 => h))
theorem scalarScaledLocationWindowMinimaxRisk_le_of_compactified_output
    {κ : ℝ} (K : ProfileKernel κ ℝ (OnePoint (Fin 1 → ℝ)))
    (P : ProbabilityMeasure ℝ) (a : ℝ) (R : ℕ)
    (μ : ℝ → ℕ → ProbabilityMeasure (Fin 1 → ℝ)) (C : ℝ≥0∞)
    (hμ : ∀ h ∈ Set.Icc (-(R : ℝ)) R,
      Tendsto (fun n => onePointMap (μ h n)) atTop
        (𝓝 (kernelOutputProbabilityMeasure K.kernel
          (P.map (by fun_prop : AEMeasurable (fun x : ℝ => a * h + x) P)))))
    (hbound : ∀ h ∈ Set.Icc (-(R : ℝ)) R,
      liminf (fun n => ∫⁻ z, ENNReal.ofReal (‖z - (fun _ : Fin 1 => h)‖ ^ 2)
        ∂(μ h n : Measure (Fin 1 → ℝ))) atTop ≤ C) :
    ProfileKernel.scalarScaledLocationWindowMinimaxRisk κ P a R ≤ C := by
  apply iInf_le_of_le (K.postprocess onePointScalarReadout measurable_onePointScalarReadout)
  apply iSup_le
  intro h
  apply iSup_le
  intro hh
  exact (scalarScaledLocationRisk_le_liminf_of_compactified_output
    K P a h (μ h) (hμ h hh)).trans (hbound h hh)

end FormalDP

namespace FormalDP

/-- A single compactified output family gives the numerical Gaussian-profile
lower bound after fixed restoration and exhaustion of finite windows. -/
theorem gaussianScaledConstant_le_of_compactified_output
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam v : ℝ≥0)
    (K : ProfileKernel κ ℝ (OnePoint (Fin 1 → ℝ)))
    (μ : ℝ → ℕ → ProbabilityMeasure (Fin 1 → ℝ)) (C : ℝ≥0∞)
    (hμ : ∀ h : ℝ, Tendsto (fun n => onePointMap (μ h n)) atTop
      (𝓝 (kernelOutputProbabilityMeasure K.kernel
        (⟨gaussianReal (Real.sqrt (1 + (lam : ℝ)) * h) (lam * v),
          inferInstance⟩ : ProbabilityMeasure ℝ))))
    (hbound : ∀ h : ℝ, liminf
      (fun n => ∫⁻ z, ENNReal.ofReal (‖z - (fun _ : Fin 1 => h)‖ ^ 2)
        ∂(μ h n : Measure (Fin 1 → ℝ))) atTop ≤ C) :
    ENNReal.ofReal (((lam : ℝ) * (v : ℝ) + scalarProfileMoment κ) /
      (1 + (lam : ℝ))) ≤ C := by
  have hshift (h : ℝ) :
      (gaussianLocationProbabilityMeasure lam v).map
        (by fun_prop : AEMeasurable (fun x : ℝ => Real.sqrt (1 + (lam : ℝ)) * h + x)
          (gaussianLocationProbabilityMeasure lam v)) =
        (⟨gaussianReal (Real.sqrt (1 + (lam : ℝ)) * h) (lam * v), inferInstance⟩ :
          ProbabilityMeasure ℝ) := by
    apply Subtype.ext
    change (gaussianReal 0 (lam * v)).map _ = _
    simpa only [zero_add] using
      (gaussianReal_map_const_add (μ := 0) (v := lam * v) (Real.sqrt (1 + (lam : ℝ)) * h))
  have hb : (⨆ R : ℕ, ProfileKernel.scalarScaledLocationWindowMinimaxRisk κ
      (gaussianLocationProbabilityMeasure lam v) (Real.sqrt (1 + (lam : ℝ))) R) ≤ C := by
    apply iSup_le
    intro R
    apply scalarScaledLocationWindowMinimaxRisk_le_of_compactified_output K
      (gaussianLocationProbabilityMeasure lam v) (Real.sqrt (1 + (lam : ℝ))) R μ C
    · intro h _hh
      simpa only [hshift] using hμ h
    · intro h _hh
      exact hbound h
  rw [ProfileKernel.gaussianScaledWindowMinimaxRisk_iSup_eq lam v hκ hκ1] at hb
  convert hb using 1
  rw [ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_add (mul_nonneg lam.coe_nonneg v.coe_nonneg)
      (scalarProfileMoment_nonneg hκ hκ1)]
end FormalDP
