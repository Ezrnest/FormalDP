import FormalDP.PrivateStatistics.Risk.CountProfileMechanism
import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / FiniteSamplingEfficiency

This file records the sequence-level assembly that is still justified for the
sampling endpoint.  The profile kernel may vary with the sample size.  All
information about that variation, and all risk information beyond the exact
finite identity, is supplied by the caller through the displayed
decomposition and its limits.

The bridge is deliberately a risk-limit interface.  It does not construct a
varying-kernel CLT, a projective kernel, an unbounded quadratic-loss limit, or
the full sampling-efficiency theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace FormalDP

variable {d : ℕ} {κ : ℝ} {Z : Type*}

variable [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]

/-! ## Finite profile-kernel sequences -/

/-- Pull a (possibly sample-size dependent) finite profile kernel back along
the normalized categorical count query.  Keeping the kernel as a sequence
makes the varying-kernel case explicit instead of silently reusing a fixed
kernel theorem. -/
def CategoricalCountProfile.Fixed.mechanism
    (K : ℕ → ProfileKernel κ (E d) Z) (q : CategoricalParameter d) (n : ℕ) :
    Mechanism (Option (Fin d)) Z n :=
  normalizedCategoricalCountProfileMechanism (K n) q n

@[simp] theorem CategoricalCountProfile.Fixed.mechanism_apply
    (K : ℕ → ProfileKernel κ (E d) Z) (q : CategoricalParameter d) (n : ℕ)
    (S : Dataset (Option (Fin d)) n) :
    (CategoricalCountProfile.Fixed.mechanism K q n).kernel S =
      (K n).kernel (normalizedCategoricalCountVector q n S) := by
  exact normalizedCategoricalCountProfileMechanism_apply (K n) q n S

/-- The sequence mechanism has exactly the profile risk of the normalized
count law at each index.  This identity is valid for fixed kernels by taking
`K n` constant, and for varying kernels without any continuity assumption. -/
theorem CategoricalCountProfile.Fixed.iidRisk_eq_profileRisk
    (K : ℕ → ProfileKernel κ (E d) Z) (q : CategoricalParameter d) (n : ℕ)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk
        (CategoricalCountProfile.Fixed.mechanism K q n)
        (iidLaw (categoricalLaw q) n) loss =
      profileRisk (K n) (normalizedCategoricalCountLaw q n) loss := by
  exact normalizedCategoricalCountProfileMechanism_iidRisk_eq_profileRisk
    (K n) q n loss hloss

/-! ## Explicit sequence risk assembly -/

/-! A scaled finite-profile risk sequence converges once its sampling and
noise contributions have separately proved limits.  The decomposition is an
explicit hypothesis at every index, so no finiteness of an unbounded loss and
no limit theorem for a varying profile kernel is inferred here. -/
omit [PseudoMetricSpace Z] [BorelSpace Z] in
theorem CategoricalCountProfile.Fixed.profileRisk_tendsto_of_sampling_noise
    (q : CategoricalParameter d)
    (K : ℕ → ProfileKernel κ (E d) Z)
    (loss : Z → ℝ≥0∞)
    (a sampling noise : ℕ → ℝ) (Cs Cn : ℝ)
    (hdecomp : ∀ n : ℕ,
      a n * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
        loss).toReal = sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 Cs))
    (hnoise : Tendsto noise atTop (𝓝 Cn)) :
    Tendsto
      (fun n : ℕ =>
        a n * (profileRisk (K n) (normalizedCategoricalCountLaw q n) loss).toReal) atTop
      (𝓝 (Cs + Cn)) := by
  have hsum : Tendsto (fun n => sampling n + noise n) atTop
      (𝓝 (Cs + Cn)) := hsampling.add hnoise
  apply hsum.congr'
  filter_upwards [] with n
  exact (hdecomp n).symm

/-- The same explicit assembly for the actual pulled-back count mechanisms.
The kernel sequence can be fixed or varying; the finite mechanism/profile
risk identity is the only bridge used to pass from one presentation to the
other. -/
theorem CategoricalCountProfile.Fixed.iidRisk_tendsto_of_sampling_noise
    (q : CategoricalParameter d)
    (K : ℕ → ProfileKernel κ (E d) Z)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (a sampling noise : ℕ → ℝ) (Cs Cn : ℝ)
    (hdecomp : ∀ n : ℕ,
      a n * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
        loss).toReal = sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 Cs))
    (hnoise : Tendsto noise atTop (𝓝 Cn)) :
    Tendsto
      (fun n : ℕ =>
        a n * (mechanismRisk
          (CategoricalCountProfile.Fixed.mechanism K q n)
          (iidLaw (categoricalLaw q) n)
          loss).toReal) atTop
      (𝓝 (Cs + Cn)) := by
  have hprofile := CategoricalCountProfile.Fixed.profileRisk_tendsto_of_sampling_noise
    q K loss a sampling noise Cs Cn hdecomp hsampling hnoise
  apply hprofile.congr'
  filter_upwards [] with n
  rw [CategoricalCountProfile.Fixed.iidRisk_eq_profileRisk
    K q n loss hloss]

/-! ## Sampling-scale specialization -/

omit [PseudoMetricSpace Z] [BorelSpace Z] in
/-- Sampling-scale (`a n = n`) specialization of the sequence bridge.  The
limit of the normalized sampling contribution and the vanishing of the
profile-noise contribution remain explicit inputs. -/
theorem CategoricalCountProfile.Fixed.profileRisk_sampling_tendsto_of_decomposition
    (q : CategoricalParameter d)
    (K : ℕ → ProfileKernel κ (E d) Z)
    (loss : Z → ℝ≥0∞)
    (sampling noise : ℕ → ℝ) (C : ℝ)
    (hdecomp : ∀ n : ℕ,
      (n : ℝ) * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
        loss).toReal = sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 C))
    (hnoise : Tendsto noise atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ =>
        (n : ℝ) * (profileRisk (K n) (normalizedCategoricalCountLaw q n) loss).toReal) atTop
      (𝓝 C) := by
  simpa using
    CategoricalCountProfile.Fixed.profileRisk_tendsto_of_sampling_noise
      q K loss (fun n : ℕ => (n : ℝ)) sampling noise C 0 hdecomp hsampling hnoise

/-- Mechanism form of the sampling-scale specialization. -/
theorem CategoricalCountProfile.Fixed.iidRisk_sampling_tendsto_of_decomposition
    (q : CategoricalParameter d)
    (K : ℕ → ProfileKernel κ (E d) Z)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (sampling noise : ℕ → ℝ) (C : ℝ)
    (hdecomp : ∀ n : ℕ,
      (n : ℝ) * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
        loss).toReal = sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 C))
    (hnoise : Tendsto noise atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ =>
        (n : ℝ) * (mechanismRisk
          (CategoricalCountProfile.Fixed.mechanism K q n)
          (iidLaw (categoricalLaw q) n)
          loss).toReal) atTop (𝓝 C) := by
  simpa using
    CategoricalCountProfile.Fixed.iidRisk_tendsto_of_sampling_noise
      q K loss hloss (fun n : ℕ => (n : ℝ)) sampling noise C 0 hdecomp hsampling hnoise

/-! ## Sequences with a moving profile parameter -/

/-- Pull a profile-kernel sequence back along the normalized categorical count
query when its profile parameter is also allowed to depend on the sample size.
This is the form needed for moving `(epsilon,delta)` budgets; the finite
mechanism identity remains pointwise and therefore needs no parameter-limit
assumption. -/
def CategoricalCountProfile.Varying.mechanism
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    (q : CategoricalParameter d) (n : ℕ) :
    Mechanism (Option (Fin d)) Z n :=
  normalizedCategoricalCountProfileMechanism (K n) q n

/- The privacy certificate for a moving profile sequence is independent of
   the subsequent sampling-limit argument.  Keeping it here lets callers
   provide one sensitivity proof for the actual normalized count query and
   reuse the same mechanism sequence in both privacy and risk bridges. -/

theorem CategoricalCountProfile.Varying.isApproxDP_of_calibration
    (q : CategoricalParameter d)
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    (ε δ : ℕ → ℝ)
    (hκ : ∀ n, 0 ≤ κ n) (hκ1 : ∀ n, κ n ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hSens : ∀ n, ∀ S T : Dataset (Option (Fin d)) n, Adjacent S T →
      dist (normalizedCategoricalCountVector q n S)
          (normalizedCategoricalCountVector q n T) ≤
        dpCalibratedEta (κ n) (ε n) (δ n)) :
    ∀ n, IsApproxDP
      (CategoricalCountProfile.Varying.mechanism K q n)
      (ε n) (δ n) := by
  intro n
  simpa [CategoricalCountProfile.Varying.mechanism,
    normalizedCategoricalCountProfileMechanism] using
    (isApproxDP_of_profileKernel_of_calibration
      (K n) (normalizedCategoricalCountVector q n)
      (normalizedCategoricalCountVector_measurable q n)
      (hκ n) (hκ1 n) (hε n) (hδ n) (hSens n))

@[simp] theorem CategoricalCountProfile.Varying.mechanism_apply
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    (q : CategoricalParameter d) (n : ℕ)
    (S : Dataset (Option (Fin d)) n) :
    (CategoricalCountProfile.Varying.mechanism K q n).kernel S =
      (K n).kernel (normalizedCategoricalCountVector q n S) := by
  exact normalizedCategoricalCountProfileMechanism_apply (K n) q n S

/-- Exact iid-risk identity for a moving profile parameter and a moving profile
kernel.  Privacy and kernel variation are both retained in the index rather
than hidden in a fixed-parameter wrapper. -/
theorem CategoricalCountProfile.Varying.iidRisk_eq_profileRisk
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    (q : CategoricalParameter d) (n : ℕ)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk
        (CategoricalCountProfile.Varying.mechanism K q n)
        (iidLaw (categoricalLaw q) n) loss =
      profileRisk (K n) (normalizedCategoricalCountLaw q n) loss := by
  exact normalizedCategoricalCountProfileMechanism_iidRisk_eq_profileRisk
    (K n) q n loss hloss

/-! The following assembly is the moving-parameter counterpart of the fixed
`κ` sequence bridge above.  Its assumptions deliberately expose the same
sampling/noise decomposition, so parameter convergence alone is never
mistaken for a profile-risk limit. -/

omit [PseudoMetricSpace Z] [BorelSpace Z] in
theorem CategoricalCountProfile.Varying.profileRisk_tendsto_of_sampling_noise
    (q : CategoricalParameter d)
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    (loss : Z → ℝ≥0∞)
    (a sampling noise : ℕ → ℝ) (Cs Cn : ℝ)
    (hdecomp : ∀ n : ℕ,
      a n * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
        loss).toReal = sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 Cs))
    (hnoise : Tendsto noise atTop (𝓝 Cn)) :
    Tendsto
      (fun n : ℕ =>
        a n * (profileRisk (K n) (normalizedCategoricalCountLaw q n) loss).toReal)
      atTop (𝓝 (Cs + Cn)) := by
  have hsum : Tendsto (fun n : ℕ => sampling n + noise n) atTop (𝓝 (Cs + Cn)) :=
    hsampling.add hnoise
  apply hsum.congr'
  filter_upwards [] with n
  exact (hdecomp n).symm

/-- Moving-parameter mechanism form of the explicit sampling/noise assembly. -/
theorem CategoricalCountProfile.Varying.iidRisk_tendsto_of_sampling_noise
    (q : CategoricalParameter d)
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (a sampling noise : ℕ → ℝ) (Cs Cn : ℝ)
    (hdecomp : ∀ n : ℕ,
      a n * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
        loss).toReal = sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 Cs))
    (hnoise : Tendsto noise atTop (𝓝 Cn)) :
    Tendsto
      (fun n : ℕ =>
        a n * (mechanismRisk
          (CategoricalCountProfile.Varying.mechanism K q n)
          (iidLaw (categoricalLaw q) n)
          loss).toReal)
      atTop (𝓝 (Cs + Cn)) := by
  have hprofile := CategoricalCountProfile.Varying.profileRisk_tendsto_of_sampling_noise
    q K loss a sampling noise Cs Cn hdecomp hsampling hnoise
  apply hprofile.congr'
  filter_upwards [] with n
  rw [CategoricalCountProfile.Varying.iidRisk_eq_profileRisk
    K q n loss hloss]

/-! The `a n = n` endpoint is kept as a separate declaration so callers can
state the sampling scale without repeating the zero-noise specialization. -/

omit [PseudoMetricSpace Z] [BorelSpace Z] in
theorem CategoricalCountProfile.Varying.profileRisk_sampling_tendsto_of_decomposition
    (q : CategoricalParameter d)
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    (loss : Z → ℝ≥0∞)
    (sampling noise : ℕ → ℝ) (C : ℝ)
    (hdecomp : ∀ n : ℕ,
      (n : ℝ) * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
        loss).toReal = sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 C))
    (hnoise : Tendsto noise atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ =>
        (n : ℝ) * (profileRisk (K n) (normalizedCategoricalCountLaw q n) loss).toReal)
      atTop (𝓝 C) := by
  simpa using
    CategoricalCountProfile.Varying.profileRisk_tendsto_of_sampling_noise
      q K loss (fun n : ℕ => (n : ℝ)) sampling noise C 0 hdecomp hsampling hnoise

/-- Moving-parameter mechanism form of the sampling-scale endpoint. -/
theorem CategoricalCountProfile.Varying.iidRisk_sampling_tendsto_of_decomposition
    (q : CategoricalParameter d)
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (sampling noise : ℕ → ℝ) (C : ℝ)
    (hdecomp : ∀ n : ℕ,
      (n : ℝ) * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
        loss).toReal = sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 C))
    (hnoise : Tendsto noise atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ =>
        (n : ℝ) * (mechanismRisk
          (CategoricalCountProfile.Varying.mechanism K q n)
          (iidLaw (categoricalLaw q) n)
          loss).toReal)
      atTop (𝓝 C) := by
  simpa using
    CategoricalCountProfile.Varying.iidRisk_tendsto_of_sampling_noise
      q K loss hloss (fun n : ℕ => (n : ℝ)) sampling noise C 0 hdecomp hsampling hnoise

/-! ## Varying-kernel quadratic endpoint -/

/-- The sequence-level mechanism wrapper for the varying-kernel quadratic
risk bridge.  It exposes the output weak limit, finite-risk conditions and
uniform truncation tails needed for an unbounded loss, while the pointwise
count/mechanism identity is discharged by the finite sampling bridge. -/
theorem CategoricalCountProfile.Varying.iidQuadraticRisk_tendsto_of_weak_of_uniform_tail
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
        (CategoricalCountProfile.Varying.mechanism K q n)
        (iidLaw (categoricalLaw q) n) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk K_lim
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d))
        (quadraticLoss W θ)).toReal)) := by
  have h :=
    normalizedCategoricalCountProfileMechanism_iidQuadraticRisk_tendsto_of_varying_output_weak_of_uniform_tail
      q K K_lim A hOutput W θ hW hfinite hfinite_lim hTail
  simpa [CategoricalCountProfile.Varying.mechanism] using h

end FormalDP
