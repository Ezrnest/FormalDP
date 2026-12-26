import FormalDP.PrivateStatistics.Risk.CountProfile

/-!
# PrivateStatistics / Risk / CountProfileMechanism

This file packages the finite-categorical sampling endpoint at the level that
is currently justified.  A fixed profile kernel is assumed to have the
bounded-Lipschitz transfer needed by the count CLT.  A caller supplies the
finite-sample decomposition into a normalized sampling term and a profile
noise term; their limits then give the risk limit.  The same statement is
also exposed for the concrete dataset mechanism obtained by pulling the
profile kernel back along the normalized count query.

The result does not construct a varying profile kernel, a projective limit,
or a minimax lower bound.  Privacy of the pulled-back mechanism, when needed,
must be supplied separately by a record-level DP theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction RealInnerProductSpace

namespace FormalDP

variable {d : ℕ} {κ : ℝ} {Z : Type*}

variable [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]

/-! ## The normalized-count mechanism -/

/-- Measurability of the centered, root-`n` normalized categorical count. -/
theorem normalizedCategoricalCountVector_measurable
    (q : CategoricalParameter d) (n : ℕ) :
    Measurable (normalizedCategoricalCountVector q n) := by
  exact measurable_of_countable _

/-- A fixed profile kernel pulled back along the normalized categorical count
query.  The profile kernel is independent of `n`; all finite-sample variation
is in the input query. -/
def normalizedCategoricalCountProfileMechanism
    (K : ProfileKernel κ (E d) Z) (q : CategoricalParameter d) (n : ℕ) :
    Mechanism (Option (Fin d)) Z n :=
  K.mechanism (normalizedCategoricalCountVector q n)
    (normalizedCategoricalCountVector_measurable q n)

@[simp] theorem normalizedCategoricalCountProfileMechanism_apply
    (K : ProfileKernel κ (E d) Z) (q : CategoricalParameter d) (n : ℕ)
    (S : Dataset (Option (Fin d)) n) :
    (normalizedCategoricalCountProfileMechanism K q n).kernel S =
      K.kernel (normalizedCategoricalCountVector q n S) := by
  rw [normalizedCategoricalCountProfileMechanism, ProfileKernel.mechanism_apply]

/-- The pulled-back normalized-count mechanism has the profile risk of the
normalized categorical count law. -/
theorem normalizedCategoricalCountProfileMechanism_iidRisk_eq_profileRisk
    (K : ProfileKernel κ (E d) Z) (q : CategoricalParameter d) (n : ℕ)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (normalizedCategoricalCountProfileMechanism K q n)
        (iidLaw (categoricalLaw q) n) loss =
      profileRisk K (normalizedCategoricalCountLaw q n) loss := by
  unfold normalizedCategoricalCountProfileMechanism
  rw [K.mechanismRisk_eq_profileRisk_map
    (normalizedCategoricalCountVector q n)
    (normalizedCategoricalCountVector_measurable q n)
    (iidLaw (categoricalLaw q) n) loss hloss]
  rfl

/-! ## Sampling/noise decomposition and CLT risk transfer -/

/-- The finite categorical CLT and an explicit normalized sampling/noise
decomposition give the profile risk limit.  The decomposition is stated on
the real `toReal` risk, so a caller must account for finiteness (or otherwise
provide the displayed equality) at every index.  The second conclusion
identifies the resulting constant with the Gaussian profile risk supplied by
the CLT.
-/
theorem normalizedCategoricalCount_profileRisk_tendsto_of_sampling_noise
    (q : CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q t⟫)
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z)
    (hFL : ∃ L : NNReal, LipschitzWith L F)
    (sampling noise : ℕ → ℝ) (C : ℝ)
    (hdecomp : ∀ n,
      (profileRisk K (normalizedCategoricalCountLaw q n)
        (fun z => ENNReal.ofReal (F z))).toReal =
        sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 0))
    (hnoise : Tendsto noise atTop (𝓝 C)) :
    Tendsto
      (fun n =>
        (profileRisk K (normalizedCategoricalCountLaw q n)
          (fun z => ENNReal.ofReal (F z))).toReal) atTop (𝓝 C) ∧
      (profileRisk K
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d))
        (fun z => ENNReal.ofReal (F z))).toReal = C := by
  have hsum : Tendsto (fun n => sampling n + noise n) atTop (𝓝 C) := by
    simpa using hsampling.add hnoise
  have hRisk : Tendsto
      (fun n =>
        (profileRisk K (normalizedCategoricalCountLaw q n)
          (fun z => ENNReal.ofReal (F z))).toReal) atTop (𝓝 C) := by
    apply hsum.congr'
    filter_upwards [] with n
    exact (hdecomp n).symm
  have hCLT := normalizedCategoricalCount_profileRisk_toReal_tendsto
    q K hK A hA F hF hFL
  exact ⟨hRisk, tendsto_nhds_unique hCLT hRisk⟩

/-- The preceding profile-risk limit is inherited by the actual pulled-back
normalized-count mechanism. -/
theorem normalizedCategoricalCountProfileMechanism_iidRisk_tendsto_of_sampling_noise
    (q : CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q t⟫)
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z)
    (hFL : ∃ L : NNReal, LipschitzWith L F)
    (sampling noise : ℕ → ℝ) (C : ℝ)
    (hdecomp : ∀ n,
      (profileRisk K (normalizedCategoricalCountLaw q n)
        (fun z => ENNReal.ofReal (F z))).toReal =
        sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 0))
    (hnoise : Tendsto noise atTop (𝓝 C)) :
    Tendsto
      (fun n =>
        (mechanismRisk (normalizedCategoricalCountProfileMechanism K q n)
          (iidLaw (categoricalLaw q) n)
          (fun z => ENNReal.ofReal (F z))).toReal) atTop (𝓝 C) := by
  have hprofile := normalizedCategoricalCount_profileRisk_tendsto_of_sampling_noise
    q K hK A hA F hF hFL sampling noise C hdecomp hsampling hnoise
  apply hprofile.1.congr'
  filter_upwards [] with n
  rw [normalizedCategoricalCountProfileMechanism_iidRisk_eq_profileRisk
    K q n (fun z => ENNReal.ofReal (F z)) F.continuous.measurable.ennreal_ofReal]


/-! ## Unbounded quadratic risk closure -/

/-- The same unbounded quadratic-risk limit for the actual count mechanism,
using the exact finite-sample mechanism/profile-risk identity. -/
theorem normalizedCategoricalCountProfileMechanism_iidQuadraticRisk_tendsto_of_uniform_tail
    (q : CategoricalParameter d)
    (K : ProfileKernel κ (E d) (E p))
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q t⟫)
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W)
    (hfinite : ∀ n, (profileRisk K (normalizedCategoricalCountLaw q n : Measure (E d))
      (quadraticLoss W θ)) ≠ ∞)
    (hfinite_lim : (profileRisk K
      (⟨(stdGaussian (E d)).map A,
        (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
        ProbabilityMeasure (E d))
      (quadraticLoss W θ)) ≠ ∞)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      |(profileRisk K
          (⟨(stdGaussian (E d)).map A,
            (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
            ProbabilityMeasure (E d))
          (quadraticLoss W θ)).toReal -
          (profileRisk K
            (⟨(stdGaussian (E d)).map A,
              (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
              ProbabilityMeasure (E d))
            (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal| < ε ∧
      ∀ᶠ n in atTop,
        |(profileRisk K (normalizedCategoricalCountLaw q n : Measure (E d))
            (quadraticLoss W θ)).toReal -
          (profileRisk K (normalizedCategoricalCountLaw q n : Measure (E d))
            (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal| < ε) :
    Tendsto
      (fun n => (mechanismRisk
        (normalizedCategoricalCountProfileMechanism K q n)
        (iidLaw (categoricalLaw q) n) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk K
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d))
        (quadraticLoss W θ)).toReal)) := by
  have hprofile := normalizedCategoricalCount_profileQuadraticRisk_toReal_tendsto_of_uniform_tail
    q K hK A hA W θ hW hfinite hfinite_lim hTail
  apply hprofile.congr'
  filter_upwards [] with n
  rw [normalizedCategoricalCountProfileMechanism_iidRisk_eq_profileRisk
    K q n (quadraticLoss W θ) (measurable_quadraticLoss W θ)]

/-! The same mechanism identity can be combined with a varying profile-kernel
output limit.  The kernel sequence is kept pointwise in the mechanism, while
the weak convergence and quadratic tail certificate remain explicit. -/

/-- The actual normalized-count mechanisms with sample-size dependent profile
kernels inherit the unbounded quadratic-risk limit from the varying profile
kernel bridge.  The displayed output-law convergence is an assumption, as are
finite risks and the uniform truncation tail. -/
theorem normalizedCategoricalCountProfileMechanism_iidQuadraticRisk_tendsto_of_varying_output_weak_of_uniform_tail
    (q : CategoricalParameter d)
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) (E p))
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim (E d) (E p))
    (A : E d →L[ℝ] E d)
    (hOutput : Tendsto
      (fun n => profileKernelOutputProbabilityMeasure (K n)
        (normalizedCategoricalCountLaw q n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K_lim
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d)))))
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W)
    (hfinite : ∀ n, (profileRisk (K n)
      (normalizedCategoricalCountLaw q n : Measure (E d))
      (quadraticLoss W θ)) ≠ ∞)
    (hfinite_lim : (profileRisk K_lim
      (⟨(stdGaussian (E d)).map A,
        (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
        ProbabilityMeasure (E d))
      (quadraticLoss W θ)) ≠ ∞)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      |(profileRisk K_lim
          (⟨(stdGaussian (E d)).map A,
            (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
            ProbabilityMeasure (E d))
          (quadraticLoss W θ)).toReal -
          (profileRisk K_lim
            (⟨(stdGaussian (E d)).map A,
              (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
              ProbabilityMeasure (E d))
            (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal| < ε ∧
      ∀ᶠ n in atTop,
        |(profileRisk (K n)
            (normalizedCategoricalCountLaw q n : Measure (E d))
            (quadraticLoss W θ)).toReal -
          (profileRisk (K n)
            (normalizedCategoricalCountLaw q n : Measure (E d))
            (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal| < ε) :
    Tendsto
      (fun n => (mechanismRisk
        (normalizedCategoricalCountProfileMechanism (K n) q n)
        (iidLaw (categoricalLaw q) n) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk K_lim
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d))
        (quadraticLoss W θ)).toReal)) := by
  have hprofile :=
    normalizedCategoricalCount_profileQuadraticRisk_toReal_tendsto_of_varying_output_weak_of_uniform_tail
      q K K_lim A hOutput W θ hW hfinite hfinite_lim hTail
  apply hprofile.congr'
  filter_upwards [] with n
  rw [normalizedCategoricalCountProfileMechanism_iidRisk_eq_profileRisk
    (K n) q n (quadraticLoss W θ) (measurable_quadraticLoss W θ)]

end FormalDP
