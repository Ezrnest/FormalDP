import FormalDP.Probability.AdditiveWeakConvergence
import FormalDP.Statistics.Models.Categorical.CountLimits
import FormalDP.Statistics.Models.Categorical.HistogramMoments
import FormalDP.PrivateStatistics.Risk.ProfileFourthMoment
import FormalDP.PrivateStatistics.Risk.CountProfile
import FormalDP.PrivateStatistics.ProfileWeakConvergence
import FormalDP.PrivateStatistics.Risk.ProfileMomentTail
import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / CountProfileRiskMoving

The moving categorical count CLT is transported through fixed legal profile
kernels or varying kernels with pointwise weak fiber limits. Exact query
sensitivity is separated from numerical privacy calibration. For fixed additive
noise, the count fourth-moment bound and a finite noise fourth moment supply
quadratic-risk tails automatically. Varying additive noise uses its actual law
weak convergence and uniform fourth moments, with output weak convergence
derived from the independent-sum theorem. Finite-budget specializations are
assembled in `TruncatedLaplaceCountRisk`.

These are sequencewise convergence results. They do not construct ambient
kernel limits, projective experiments, or uniform histogram attainment.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction RealInnerProductSpace

namespace FormalDP

variable {d : ℕ} {κ : ℝ} {Z : Type*}

variable [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]

private def movingCategoricalGaussianLaw (A : E d →L[ℝ] E d) :
    ProbabilityMeasure (E d) :=
  ⟨(stdGaussian (E d)).map A,
    (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩

/-! ## Output-law limit -/

/-- A fixed profile kernel transports the moving categorical count CLT to the
output law.  In particular, this supplies the complete output weak limit
needed by the bounded-loss and uniform-tail risk bridges. -/
theorem normalizedCategoricalCountVarying_profileOutputProbabilityMeasure_tendsto
    (q : ℕ → CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ a ∂categoricalLaw (q n),
      ‖categoricalCenteredIndicator (q n) a‖ ≤ B)
    (hcov : ∀ t : E d, Tendsto
      (fun n => ⟪t, categoricalCountCovarianceOperator (q n) t⟫)
      atTop (𝓝 (‖A.adjoint t‖ ^ 2))) :
    Tendsto
      (fun n => profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLawVarying q n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K
        (movingCategoricalGaussianLaw A))) := by
  apply profileKernelOutputProbabilityMeasure_tendsto_of_boundedLipschitzTransfer
    K hK (fun n => normalizedCategoricalCountLawVarying q n)
    (movingCategoricalGaussianLaw A)
  simpa [movingCategoricalGaussianLaw] using
    (normalizedCategoricalCountLawVarying_tendsto_gaussian
      q A B hB hbound hcov)

/-- If the varying categorical parameters converge, their covariance factors
converge automatically.  This is the parameterized form of the preceding
output-law bridge; the remaining uniform envelope is still stated explicitly.
-/
theorem normalizedCategoricalCountVarying_profileOutputProbabilityMeasure_tendsto_of_parameter_tendsto
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ a ∂categoricalLaw (q n),
      ‖categoricalCenteredIndicator (q n) a‖ ≤ B) :
    Tendsto
      (fun n => profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLawVarying q n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K
        (movingCategoricalGaussianLaw A))) := by
  apply normalizedCategoricalCountVarying_profileOutputProbabilityMeasure_tendsto
    q K hK A B hB hbound
  intro t
  have hcov := categoricalCountCovarianceOperator_quadratic_tendsto_of_parameter_tendsto
    q q₀ hq t
  rw [hA]
  exact hcov

/-! ## Bounded profile risk -/

/-- A bounded nonnegative Lipschitz profile loss converges along the moving
categorical count experiment. -/
theorem normalizedCategoricalCountVarying_profileRisk_toReal_tendsto
    (q : ℕ → CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ a ∂categoricalLaw (q n),
      ‖categoricalCenteredIndicator (q n) a‖ ≤ B)
    (hcov : ∀ t : E d, Tendsto
      (fun n => ⟪t, categoricalCountCovarianceOperator (q n) t⟫)
      atTop (𝓝 (‖A.adjoint t‖ ^ 2)))
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z)
    (hFL : ∃ L : NNReal, LipschitzWith L F) :
    Tendsto
      (fun n =>
        (profileRisk K (normalizedCategoricalCountLawVarying q n)
          (fun z => ENNReal.ofReal (F z))).toReal) atTop
      (𝓝 ((profileRisk K (movingCategoricalGaussianLaw A)
        (fun z => ENNReal.ofReal (F z))).toReal)) := by
  have hOutput :=
    normalizedCategoricalCountVarying_profileOutputProbabilityMeasure_tendsto
      q K hK A B hB hbound hcov
  exact profileRisk_toReal_tendsto_of_varying_output_weak
    (fun _ : ℕ => K) K (fun n => normalizedCategoricalCountLawVarying q n)
    (movingCategoricalGaussianLaw A) (by simpa using hOutput) F hF hFL

/-! ## Sampling/noise risk assembly -/

/-- The moving categorical CLT and the sampling/noise decomposition identify
the limiting Gaussian profile risk.  This is the finite-alphabet interface
used by sampling-endpoint arguments when the categorical law itself varies.
-/
theorem normalizedCategoricalCountVarying_profileRisk_tendsto_of_sampling_noise
    (q : ℕ → CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ a ∂categoricalLaw (q n),
      ‖categoricalCenteredIndicator (q n) a‖ ≤ B)
    (hcov : ∀ t : E d, Tendsto
      (fun n => ⟪t, categoricalCountCovarianceOperator (q n) t⟫)
      atTop (𝓝 (‖A.adjoint t‖ ^ 2)))
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z)
    (hFL : ∃ L : NNReal, LipschitzWith L F)
    (sampling noise : ℕ → ℝ) (C : ℝ)
    (hdecomp : ∀ n,
      (profileRisk K (normalizedCategoricalCountLawVarying q n)
        (fun z => ENNReal.ofReal (F z))).toReal =
        sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 0))
    (hnoise : Tendsto noise atTop (𝓝 C)) :
    Tendsto
      (fun n =>
        (profileRisk K (normalizedCategoricalCountLawVarying q n)
          (fun z => ENNReal.ofReal (F z))).toReal) atTop (𝓝 C) ∧
      (profileRisk K (movingCategoricalGaussianLaw A)
        (fun z => ENNReal.ofReal (F z))).toReal = C := by
  have hRisk : Tendsto
      (fun n =>
        (profileRisk K (normalizedCategoricalCountLawVarying q n)
          (fun z => ENNReal.ofReal (F z))).toReal) atTop (𝓝 C) := by
    have hsum : Tendsto (fun n => sampling n + noise n) atTop (𝓝 C) := by
      simpa using hsampling.add hnoise
    apply hsum.congr'
    filter_upwards [] with n
    exact (hdecomp n).symm
  have hCLT := normalizedCategoricalCountVarying_profileRisk_toReal_tendsto
    q K hK A B hB hbound hcov F hF hFL
  exact ⟨hRisk, tendsto_nhds_unique hCLT hRisk⟩

/-! ## Dataset mechanism adapter -/

/-- Pull a fixed profile kernel back along the normalized count query when the
categorical law varies with the sample size. -/
def normalizedCategoricalCountProfileMechanismVaryingQ
    (K : ProfileKernel κ (E d) Z)
    (q : ℕ → CategoricalParameter d) (n : ℕ) :
    Mechanism (Option (Fin d)) Z n :=
  K.mechanism (normalizedCategoricalCountVectorVarying q n)
    (measurable_of_countable _)

/- The moving categorical law does not alter the privacy argument: only the
   actual normalized query and its replacement sensitivity enter the
   calibration theorem.  This wrapper keeps that certificate available for
   the same mechanism sequence used by the CLT and risk limits below. -/

theorem normalizedCategoricalCountProfileMechanismVaryingQ_isApproxDP_of_calibration
    (q : ℕ → CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (ε δ : ℕ → ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hSens : ∀ n, ∀ S T : Dataset (Option (Fin d)) n, Adjacent S T →
      dist (normalizedCategoricalCountVectorVarying q n S)
          (normalizedCategoricalCountVectorVarying q n T) ≤
        dpCalibratedEta κ (ε n) (δ n)) :
    ∀ n, IsApproxDP
      (normalizedCategoricalCountProfileMechanismVaryingQ K q n)
      (ε n) (δ n) := by
  intro n
  simpa [normalizedCategoricalCountProfileMechanismVaryingQ] using
    (isApproxDP_of_profileKernel_of_calibration
      K (normalizedCategoricalCountVectorVarying q n) (measurable_of_countable _)
      hκ hκ1 (hε n) (hδ n) (hSens n))

@[simp] theorem normalizedCategoricalCountProfileMechanismVaryingQ_apply
    (K : ProfileKernel κ (E d) Z)
    (q : ℕ → CategoricalParameter d) (n : ℕ)
    (S : Dataset (Option (Fin d)) n) :
    (normalizedCategoricalCountProfileMechanismVaryingQ K q n).kernel S =
      K.kernel (normalizedCategoricalCountVectorVarying q n S) := by
  rw [normalizedCategoricalCountProfileMechanismVaryingQ,
    ProfileKernel.mechanism_apply]

/-- Exact iid-risk identity for the moving categorical count mechanism. -/
theorem normalizedCategoricalCountProfileMechanismVaryingQ_iidRisk_eq_profileRisk
    (K : ProfileKernel κ (E d) Z)
    (q : ℕ → CategoricalParameter d) (n : ℕ)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (normalizedCategoricalCountProfileMechanismVaryingQ K q n)
        (iidLaw (categoricalLaw (q n)) n) loss =
      profileRisk K (normalizedCategoricalCountLawVarying q n) loss := by
  unfold normalizedCategoricalCountProfileMechanismVaryingQ
  rw [K.mechanismRisk_eq_profileRisk_map
    (normalizedCategoricalCountVectorVarying q n)
    (measurable_of_countable _)
    (iidLaw (categoricalLaw (q n)) n) loss hloss]
  rfl

/-- The sampling/noise assembly for the moving categorical experiment passes
to the actual pulled-back dataset mechanisms as well. -/
theorem normalizedCategoricalCountProfileMechanismVaryingQ_iidRisk_tendsto_of_sampling_noise
    (q : ℕ → CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ a ∂categoricalLaw (q n),
      ‖categoricalCenteredIndicator (q n) a‖ ≤ B)
    (hcov : ∀ t : E d, Tendsto
      (fun n => ⟪t, categoricalCountCovarianceOperator (q n) t⟫)
      atTop (𝓝 (‖A.adjoint t‖ ^ 2)))
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z)
    (hFL : ∃ L : NNReal, LipschitzWith L F)
    (sampling noise : ℕ → ℝ) (C : ℝ)
    (hdecomp : ∀ n,
      (profileRisk K (normalizedCategoricalCountLawVarying q n)
        (fun z => ENNReal.ofReal (F z))).toReal =
        sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 0))
    (hnoise : Tendsto noise atTop (𝓝 C))
    (hloss : Measurable (fun z => ENNReal.ofReal (F z))) :
    Tendsto
      (fun n =>
        (mechanismRisk (normalizedCategoricalCountProfileMechanismVaryingQ K q n)
          (iidLaw (categoricalLaw (q n)) n)
          (fun z => ENNReal.ofReal (F z))).toReal) atTop (𝓝 C) ∧
      (profileRisk K (movingCategoricalGaussianLaw A)
        (fun z => ENNReal.ofReal (F z))).toReal = C := by
  have hprofile := normalizedCategoricalCountVarying_profileRisk_tendsto_of_sampling_noise
    q K hK A B hB hbound hcov F hF hFL sampling noise C hdecomp hsampling hnoise
  refine ⟨?_, hprofile.2⟩
  apply hprofile.1.congr'
  filter_upwards [] with n
  rw [normalizedCategoricalCountProfileMechanismVaryingQ_iidRisk_eq_profileRisk
    K q n (fun z => ENNReal.ofReal (F z)) hloss]

/-- Centering at a moving categorical parameter cancels from replacement
sensitivity. The zero-sample case is covered by the absence of adjacent pairs. -/
theorem normalizedCategoricalCountVectorVarying_adjacent_dist_le
    (q : ℕ → CategoricalParameter d) (n : ℕ)
    (S T : Dataset (Option (Fin d)) n) (hST : Adjacent S T) :
    dist (normalizedCategoricalCountVectorVarying q n S)
      (normalizedCategoricalCountVectorVarying q n T) ≤
        (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt 2 := by
  obtain ⟨i, y, hy, rfl⟩ := (adjacent_iff_update S T).mp hST
  rw [dist_eq_norm, normalizedCategoricalCountVectorVarying,
    normalizedCategoricalCountVectorVarying, ← smul_sub,
    sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  simpa only [norm_sub_rev] using categoricalCountVector_update_norm_le_sqrt_two S i y

/-- A numerical calibration bound suffices for the actual moving-count
mechanism; its query sensitivity is proved rather than supplied. -/
theorem normalizedCategoricalCountProfileMechanismVaryingQ_isApproxDP_of_numeric_calibration
    (q : ℕ → CategoricalParameter d) (K : ProfileKernel κ (E d) Z)
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hcal : ∀ n : ℕ, (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt 2 ≤
      dpCalibratedEta κ (ε n) (δ n)) :
    ∀ n, IsApproxDP (normalizedCategoricalCountProfileMechanismVaryingQ K q n)
      (ε n) (δ n) := by
  apply normalizedCategoricalCountProfileMechanismVaryingQ_isApproxDP_of_calibration
    q K ε δ hκ hκ1 hε hδ
  intro n S T hST
  exact (normalizedCategoricalCountVectorVarying_adjacent_dist_le q n S T hST).trans (hcal n)

/-- Parameter convergence and the legal profile range automatically supply
both the moving categorical CLT bounds and the fixed-kernel test transfer. -/
theorem normalizedCategoricalCountVarying_profileOutputProbabilityMeasure_tendsto_of_profile
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (K : ProfileKernel κ (E d) Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫) :
    Tendsto
      (fun n => profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLawVarying q n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K (movingCategoricalGaussianLaw A))) := by
  apply profileKernelOutputProbabilityMeasure_tendsto_of_boundedLipschitzTransfer
    K (K.boundedLipschitzTransfer hκ hκ1)
    (fun n => normalizedCategoricalCountLawVarying q n) (movingCategoricalGaussianLaw A)
  simpa [movingCategoricalGaussianLaw] using
    normalizedCategoricalCountLawVarying_tendsto_gaussian_of_parameter_tendsto q q₀ A hq hA

/-- Every bounded continuous nonnegative loss transfers along the moving
categorical experiment; no Lipschitz loss hypothesis is needed. -/
theorem normalizedCategoricalCountVarying_profileRisk_toReal_tendsto_of_profile
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (K : ProfileKernel κ (E d) Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z) :
    Tendsto
      (fun n => (profileRisk K (normalizedCategoricalCountLawVarying q n)
        (fun z => ENNReal.ofReal (F z))).toReal) atTop
      (𝓝 ((profileRisk K (movingCategoricalGaussianLaw A)
        (fun z => ENNReal.ofReal (F z))).toReal)) := by
  have hOutput := normalizedCategoricalCountVarying_profileOutputProbabilityMeasure_tendsto_of_profile
    q q₀ hq K hκ hκ1 A hA
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hOutput F
  convert htest using 1
  · funext n
    exact profileRisk_toReal_eq_integral_of_boundedContinuous_nonneg K
      (normalizedCategoricalCountLawVarying q n) F hF
  · exact congrArg (fun r : ℝ => 𝓝 r)
      (profileRisk_toReal_eq_integral_of_boundedContinuous_nonneg K
        (movingCategoricalGaussianLaw A) F hF)

/-- The same bounded-risk limit holds for the actual dataset mechanism. -/
theorem normalizedCategoricalCountProfileMechanismVaryingQ_iidRisk_tendsto_of_profile
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (K : ProfileKernel κ (E d) Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z) :
    Tendsto
      (fun n => (mechanismRisk (normalizedCategoricalCountProfileMechanismVaryingQ K q n)
        (iidLaw (categoricalLaw (q n)) n)
        (fun z => ENNReal.ofReal (F z))).toReal) atTop
      (𝓝 ((profileRisk K (movingCategoricalGaussianLaw A)
        (fun z => ENNReal.ofReal (F z))).toReal)) := by
  have h := normalizedCategoricalCountVarying_profileRisk_toReal_tendsto_of_profile
    q q₀ hq K hκ hκ1 A hA F hF
  apply h.congr'
  filter_upwards [] with n
  rw [normalizedCategoricalCountProfileMechanismVaryingQ_iidRisk_eq_profileRisk
    K q n _ F.continuous.measurable.ennreal_ofReal]

/-- A uniform square-moment bound on the quadratic loss supplies its tails.
Together with parameter convergence and a fixed legal profile, this gives
quadratic-risk convergence for the actual moving-count dataset mechanism. -/
theorem normalizedCategoricalCountProfileMechanismVaryingQ_iidQuadraticRisk_tendsto_of_profile_moment
    {p : ℕ} (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (K : ProfileKernel κ (E d) (E p)) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hMoment : ∀ n, (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLawVarying q n) : Measure (E p))) ≤ C)
    (hMoment_lim : (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (profileKernelOutputProbabilityMeasure K
        (movingCategoricalGaussianLaw A) : Measure (E p))) ≤ C) :
    Tendsto
      (fun n => (mechanismRisk (normalizedCategoricalCountProfileMechanismVaryingQ K q n)
        (iidLaw (categoricalLaw (q n)) n) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk K (movingCategoricalGaussianLaw A)
        (quadraticLoss W θ)).toReal)) := by
  have hOutput := normalizedCategoricalCountVarying_profileOutputProbabilityMeasure_tendsto_of_profile
    q q₀ hq K hκ hκ1 A hA
  have hRisk := profileQuadraticRisk_toReal_tendsto_of_varying_output_weak_of_uniform_lintegral_sq
    (fun _ => K) K (fun n => normalizedCategoricalCountLawVarying q n)
    (movingCategoricalGaussianLaw A) hOutput W θ hW C hC hMoment hMoment_lim
  apply hRisk.congr'
  filter_upwards [] with n
  rw [normalizedCategoricalCountProfileMechanismVaryingQ_iidRisk_eq_profileRisk
    K q n _ (measurable_quadraticLoss W θ)]

/-- Fixed additive profile noise with a finite fourth moment automatically
supplies the output moment and tail bounds for moving-count quadratic risk. -/
theorem normalizedCategoricalCountProfileNoise_iidQuadraticRisk_tendsto
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (N : FiniteDimensionalCenteredNoise d) (hN : N.fourthMoment ≠ ∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hprofile : ∀ x y : E d, ∀ B : Set (E d), MeasurableSet B →
      N.noiseKernel x B ≤ profileFactor κ (dist x y) * N.noiseKernel y B +
        profileDefect κ (dist x y))
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (W : E d →L[ℝ] E d) (θ : E d) (hW : PositiveSemidefinite W) :
    Tendsto
      (fun n => (mechanismRisk
        (normalizedCategoricalCountProfileMechanismVaryingQ
          (N.toProfileKernel κ hprofile) q n)
        (iidLaw (categoricalLaw (q n)) n) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk (N.toProfileKernel κ hprofile)
        (movingCategoricalGaussianLaw A) (quadraticLoss W θ)).toReal)) := by
  let Cg : ℝ≥0∞ := ∫⁻ z : E d, ENNReal.ofReal (‖z‖ ^ 4) ∂(stdGaussian (E d)).map A
  let Cx : ℝ≥0∞ := ENNReal.ofReal (48 * (d : ℝ) ^ 2) + Cg
  let C : ℝ≥0∞ := ENNReal.ofReal (‖W‖ ^ 2) *
    (8 * (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) + N.fourthMoment))
  have hCg : Cg ≠ ∞ := gaussianLinearImage_lintegral_norm_four_ne_top A
  have hCx : Cx ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hCg⟩
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by norm_num)
        (ENNReal.add_ne_top.mpr ⟨hCx, ENNReal.ofReal_ne_top⟩), hN⟩))
  apply normalizedCategoricalCountProfileMechanismVaryingQ_iidQuadraticRisk_tendsto_of_profile_moment
    q q₀ hq (N.toProfileKernel κ hprofile) hκ hκ1 A hA W θ hW C hC
  · intro n
    apply profileKernelOutput_quadraticLoss_sq_le_of_raw_input_fourth N hprofile
      (normalizedCategoricalCountLawVarying q n) W hW θ Cx
    exact (normalizedCategoricalCountLawVarying_fourth_lintegral_le q n).trans
      (le_add_right le_rfl)
  · apply profileKernelOutput_quadraticLoss_sq_le_of_raw_input_fourth N hprofile
      (movingCategoricalGaussianLaw A) W hW θ Cx
    exact le_add_left le_rfl

/-- The moving count CLT also transfers through varying legal profile kernels
when their fibers converge weakly at every fixed input. -/
theorem normalizedCategoricalCountVarying_profileOutputProbabilityMeasure_tendsto_of_varying_profile
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    {κn : ℕ → ℝ} (K : ∀ n, ProfileKernel (κn n) (E d) Z)
    (K_lim : ProfileKernel κ (E d) Z)
    (hκn : ∀ n, 0 ≤ κn n) (hκn1 : ∀ n, κn n ≤ 1)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hfiber : ∀ x : E d, Tendsto
      (fun n => (⟨(K n).kernel x, by infer_instance⟩ : ProbabilityMeasure Z)) atTop
      (@nhds (ProbabilityMeasure Z) ProbabilityMeasure.instTopologicalSpace
        (⟨K_lim.kernel x, by infer_instance⟩ : ProbabilityMeasure Z)))
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫) :
    Tendsto
      (fun n => profileKernelOutputProbabilityMeasure (K n)
        (normalizedCategoricalCountLawVarying q n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K_lim (movingCategoricalGaussianLaw A))) := by
  apply profileKernelOutputProbabilityMeasure_tendsto_of_varying_kernel
    K K_lim hκn hκn1 hκ hκ1
    (fun n => normalizedCategoricalCountLawVarying q n)
    (movingCategoricalGaussianLaw A) _ hfiber
  simpa [movingCategoricalGaussianLaw] using
    normalizedCategoricalCountLawVarying_tendsto_gaussian_of_parameter_tendsto q q₀ A hq hA

/-- The canonical finite-radius truncated-Laplace profile noise satisfies the
moving-count quadratic-risk limit without supplied output-moment assumptions. -/
theorem normalizedCategoricalCountTruncatedLaplace_iidQuadraticRisk_tendsto
    (q : ℕ → CategoricalParameter 1) (q₀ : CategoricalParameter 1)
    (hq : Tendsto q atTop (𝓝 q₀))
    (hκ : 0 < κ) (hκlt : κ < 1)
    (A : E 1 →L[ℝ] E 1)
    (hA : ∀ t : E 1, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (W : E 1 →L[ℝ] E 1) (θ : E 1) (hW : PositiveSemidefinite W) :
    Tendsto
      (fun n => (mechanismRisk
        (normalizedCategoricalCountProfileMechanismVaryingQ
          (truncatedLaplaceProfileKernelE1 hκ hκlt) q n)
        (iidLaw (categoricalLaw (q n)) n) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk (truncatedLaplaceProfileKernelE1 hκ hκlt)
        (movingCategoricalGaussianLaw A) (quadraticLoss W θ)).toReal)) := by
  let N := truncatedLaplaceProfileNoise κ (truncatedLaplaceProfileRadius κ)
    hκ (truncatedLaplaceProfileRadius_pos hκ hκlt)
  have hN : N.fourthMoment ≠ ∞ := ne_of_lt
    ((truncatedLaplaceProfileNoise_lintegral_norm_four_le
      hκ (truncatedLaplaceProfileRadius_pos hκ hκlt)).trans_lt ENNReal.ofReal_lt_top)
  have hext (K L : ProfileKernel κ (E 1) (E 1))
      (h : K.kernel = L.kernel) : K = L := by
    cases K
    cases L
    congr
  have he : N.toProfileKernel κ (truncatedLaplaceProfileNoise_profile hκ hκlt) =
      truncatedLaplaceProfileKernelE1 hκ hκlt := by
    apply hext
    exact (truncatedLaplaceProfileKernelE1_kernel_eq_noise hκ hκlt).symm
  have h := normalizedCategoricalCountProfileNoise_iidQuadraticRisk_tendsto
    q q₀ hq N hN hκ.le hκlt.le (truncatedLaplaceProfileNoise_profile hκ hκlt)
    A hA W θ hW
  simpa only [he] using h

/-- Actual additive release of the normalized moving count query. The noise
law need not satisfy a profile certificate to define its distribution or risk. -/
def normalizedCategoricalCountNoiseMechanism
    (N : FiniteDimensionalCenteredNoise d)
    (q : ℕ → CategoricalParameter d) (n : ℕ) :
    Mechanism (Option (Fin d)) (E d) n :=
  N.mechanism (normalizedCategoricalCountVectorVarying q n) (measurable_of_countable _)

/-- Exact marginal-risk identity for the concrete count-plus-noise mechanism. -/
theorem normalizedCategoricalCountNoiseMechanism_iidRisk_eq_lintegral_bind
    (N : FiniteDimensionalCenteredNoise d)
    (q : ℕ → CategoricalParameter d) (n : ℕ)
    (loss : E d → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (normalizedCategoricalCountNoiseMechanism N q n)
      (iidLaw (categoricalLaw (q n)) n) loss =
      ∫⁻ z, loss z ∂((normalizedCategoricalCountLawVarying q n : Measure (E d)).bind
        N.noiseKernel) := by
  exact N.mechanismRisk_eq_lintegral_bind
    (iidLaw (categoricalLaw (q n)) n)
    (normalizedCategoricalCountVectorVarying q n) (measurable_of_countable _) loss hloss

/-- The output law of the actual dataset release is the count law bound to
its independent additive-noise kernel. -/
theorem normalizedCategoricalCountNoiseMechanism_iidOutputLaw_eq_bind
    (N : FiniteDimensionalCenteredNoise d)
    (q : ℕ → CategoricalParameter d) (n : ℕ) :
    iidOutputLaw (normalizedCategoricalCountNoiseMechanism N q n) (categoricalLaw (q n)) =
      (normalizedCategoricalCountLawVarying q n : Measure (E d)).bind N.noiseKernel := by
  apply Measure.ext
  intro B hB
  rw [iidOutputLaw_event _ _ B hB, Measure.bind_apply hB N.noiseKernel.aemeasurable]
  change (∫⁻ S, (normalizedCategoricalCountNoiseMechanism N q n).kernel S B
    ∂iidLaw (categoricalLaw (q n)) n) =
    ∫⁻ x, N.noiseKernel x B ∂(iidLaw (categoricalLaw (q n)) n).map
      (normalizedCategoricalCountVectorVarying q n)
  rw [lintegral_map (N.noiseKernel.measurable_coe hB) (measurable_of_countable _)]
  rfl

/-- Actual moving-count releases with changing additive noise have convergent
quadratic risks from noise weak convergence and a uniform fourth moment.
The input and output weak limits and all truncation tails are derived. -/
theorem normalizedCategoricalCountNoiseMechanism_iidQuadraticRisk_tendsto
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (N : ℕ → FiniteDimensionalCenteredNoise d) (N_lim : FiniteDimensionalCenteredNoise d)
    (hN : Tendsto (β := ProbabilityMeasure (E d))
      (fun n => (⟨(N n).law, (N n).probability⟩ : ProbabilityMeasure (E d)))
      atTop (@nhds (ProbabilityMeasure (E d)) ProbabilityMeasure.instTopologicalSpace
        (⟨N_lim.law, N_lim.probability⟩ : ProbabilityMeasure (E d))))
    (Cz : ℝ≥0∞) (hCz : Cz ≠ ∞) (hNoise : ∀ n, (N n).fourthMoment ≤ Cz)
    (hNoise_lim : N_lim.fourthMoment ≠ ∞)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (W : E d →L[ℝ] E d) (θ : E d) (hW : PositiveSemidefinite W) :
    Tendsto (fun n => (mechanismRisk (normalizedCategoricalCountNoiseMechanism (N n) q n)
      (iidLaw (categoricalLaw (q n)) n) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((∫⁻ z, quadraticLoss W θ z ∂
        ((movingCategoricalGaussianLaw A : Measure (E d)).bind N_lim.noiseKernel)).toReal)) := by
  let Cg : ℝ≥0∞ := ∫⁻ z : E d, ENNReal.ofReal (‖z‖ ^ 4) ∂(stdGaussian (E d)).map A
  let Cx : ℝ≥0∞ := ENNReal.ofReal (48 * (d : ℝ) ^ 2) + Cg
  have hCg : Cg ≠ ∞ := gaussianLinearImage_lintegral_norm_four_ne_top A
  have hCx : Cx ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hCg⟩
  have hP : Tendsto (fun n => normalizedCategoricalCountLawVarying q n) atTop
      (𝓝 (movingCategoricalGaussianLaw A)) := by
    exact normalizedCategoricalCountLawVarying_tendsto_gaussian_of_parameter_tendsto q q₀ A hq hA
  have hRisk := noiseKernel_quadraticRisk_toReal_tendsto_of_fourth_moment
    N N_lim (fun n => normalizedCategoricalCountLawVarying q n)
    (movingCategoricalGaussianLaw A) hP hN Cx (Cz + N_lim.fourthMoment)
    hCx (ENNReal.add_ne_top.mpr ⟨hCz, hNoise_lim⟩)
    (fun n => (normalizedCategoricalCountLawVarying_fourth_lintegral_le q n).trans
      (le_add_right le_rfl)) (le_add_left le_rfl)
    (fun n => (hNoise n).trans (le_add_right le_rfl)) (le_add_left le_rfl) W θ hW
  apply hRisk.congr'
  filter_upwards [] with n
  rw [normalizedCategoricalCountNoiseMechanism_iidRisk_eq_lintegral_bind
    (N n) q n _ (measurable_quadraticLoss W θ)]

/-- The actual iid output law converges to Gaussian input plus the limiting
independent noise, without fourth-moment or profile assumptions. -/
theorem normalizedCategoricalCountNoiseMechanism_iidOutputLaw_tendsto
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (N : ℕ → FiniteDimensionalCenteredNoise d) (N_lim : FiniteDimensionalCenteredNoise d)
    (hN : Tendsto (β := ProbabilityMeasure (E d))
      (fun n => (⟨(N n).law, (N n).probability⟩ : ProbabilityMeasure (E d)))
      atTop (@nhds (ProbabilityMeasure (E d)) ProbabilityMeasure.instTopologicalSpace
        (⟨N_lim.law, N_lim.probability⟩ : ProbabilityMeasure (E d))))
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫) :
    Tendsto (fun n => (⟨iidOutputLaw
      (normalizedCategoricalCountNoiseMechanism (N n) q n) (categoricalLaw (q n)),
      by infer_instance⟩ : ProbabilityMeasure (E d))) atTop
      (@nhds (ProbabilityMeasure (E d)) ProbabilityMeasure.instTopologicalSpace
        (additiveNoiseBindProbabilityMeasure (movingCategoricalGaussianLaw A)
          (⟨N_lim.law, N_lim.probability⟩ : ProbabilityMeasure (E d)))) := by
  have hP : Tendsto (fun n => normalizedCategoricalCountLawVarying q n) atTop
      (𝓝 (movingCategoricalGaussianLaw A)) :=
    normalizedCategoricalCountLawVarying_tendsto_gaussian_of_parameter_tendsto q q₀ A hq hA
  have h := additiveNoiseBindProbabilityMeasure_tendsto
    (fun n => normalizedCategoricalCountLawVarying q n)
    (fun n => (⟨(N n).law, (N n).probability⟩ : ProbabilityMeasure (E d)))
    (movingCategoricalGaussianLaw A)
    (⟨N_lim.law, N_lim.probability⟩ : ProbabilityMeasure (E d)) hP hN
  apply h.congr'
  filter_upwards [] with n
  apply Subtype.ext
  change (normalizedCategoricalCountLawVarying q n : Measure (E d)).bind (N n).noiseKernel =
    iidOutputLaw (normalizedCategoricalCountNoiseMechanism (N n) q n) (categoricalLaw (q n))
  exact (normalizedCategoricalCountNoiseMechanism_iidOutputLaw_eq_bind (N n) q n).symm

end FormalDP
