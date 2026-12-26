import FormalDP.PrivateStatistics.Risk.ProfileNoise
import FormalDP.PrivateStatistics.Risk.ProfileMomentTail
import FormalDP.Probability.AdditiveWeakConvergence

/-!
# Fourth moments and additive profile risk

The actual additive-noise kernel transports input and noise fourth moments to
square moments of PSD quadratic loss. Extended integrals remain valid without
finiteness assumptions; the risk-convergence bridge explicitly requires finite
uniform moment bounds and weak output convergence.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace BoundedContinuousFunction
namespace FormalDP

private theorem finiteNoise_noiseKernel_eq_additiveNoiseKernel
    {d : ℕ} (N : FiniteDimensionalCenteredNoise d) :
    N.noiseKernel = additiveNoiseKernel
      (⟨N.law, N.probability⟩ : ProbabilityMeasure (E d)) := by
  apply Kernel.ext
  intro x
  rw [N.noiseKernel_apply]
  exact (additiveNoiseKernel_apply (⟨N.law, N.probability⟩ : ProbabilityMeasure (E d)) x).symm

private theorem finiteNoise_bind_eq_additiveNoiseBind
    {d : ℕ} (N : FiniteDimensionalCenteredNoise d)
    (P : ProbabilityMeasure (E d)) :
    (P : Measure (E d)).bind N.noiseKernel =
      (additiveNoiseBindProbabilityMeasure P
        (⟨N.law, N.probability⟩ : ProbabilityMeasure (E d)) : Measure (E d)) := by
  rw [finiteNoise_noiseKernel_eq_additiveNoiseKernel N]
  rfl


/-- PSD quadratic loss squared is controlled by the operator norm and fourth error moment. -/
theorem quadraticLoss_sq_le_operatorNorm_fourth
    {p : ℕ} (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (θ z : E p) :
    (quadraticLoss W θ z)^2 ≤
      ENNReal.ofReal (‖W‖ ^ 2) * ENNReal.ofReal (‖z - θ‖ ^ 4) := by
  have hv : 0 ≤ ⟪z - θ, W (z - θ)⟫ := hW.2 _
  have hbound : ⟪z - θ, W (z - θ)⟫ ≤ ‖W‖ * ‖z - θ‖ ^ 2 := by
    have hi := (real_inner_le_norm (z - θ) (W (z - θ))).trans
      (mul_le_mul_of_nonneg_left (W.le_opNorm (z - θ)) (norm_nonneg (z - θ)))
    nlinarith
  unfold quadraticLoss
  rw [← ENNReal.ofReal_pow hv, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖W‖ ^ 2)]
  apply ENNReal.ofReal_le_ofReal
  have hpow : ⟪z - θ, W (z - θ)⟫ ^ 2 ≤
      (‖W‖ * ‖z - θ‖ ^ 2) ^ 2 :=
    (sq_le_sq₀ hv (by positivity)).mpr hbound
  nlinarith [hpow]

/-- Squared quadratic-loss moment for the actual additive output law. -/
theorem bind_noiseKernel_quadraticLoss_sq_le
    {d : ℕ} (N : FiniteDimensionalCenteredNoise d)
    (P : ProbabilityMeasure (E d))
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) (θ : E d)
    (Cx : ℝ≥0∞)
    (hCx : (∫⁻ x : E d, ENNReal.ofReal (‖x - θ‖ ^ 4)
      ∂(P : Measure (E d))) ≤ Cx) :
    (∫⁻ y : E d, (quadraticLoss W θ y)^2 ∂
      ((P : Measure (E d)).bind N.noiseKernel)) ≤
      ENNReal.ofReal (‖W‖ ^ 2) * (8 * (Cx + N.fourthMoment)) := by
  have hf : Measurable (fun y : E d => ENNReal.ofReal (‖y - θ‖ ^ 4)) := by fun_prop
  rw [Measure.lintegral_bind N.noiseKernel.aemeasurable]
  · calc
      (∫⁻ x : E d, ∫⁻ y : E d, (quadraticLoss W θ y)^2
          ∂N.noiseKernel x ∂(P : Measure (E d))) ≤
          ∫⁻ x : E d, ∫⁻ y : E d,
            ENNReal.ofReal (‖W‖ ^ 2) * ENNReal.ofReal (‖y - θ‖ ^ 4)
              ∂N.noiseKernel x ∂(P : Measure (E d)) := by
        apply lintegral_mono
        intro x
        apply lintegral_mono
        intro y
        exact quadraticLoss_sq_le_operatorNorm_fourth W hW θ y
      _ = ENNReal.ofReal (‖W‖ ^ 2) *
          (∫⁻ x : E d, ∫⁻ y : E d, ENNReal.ofReal (‖y - θ‖ ^ 4)
            ∂N.noiseKernel x ∂(P : Measure (E d))) := by
        simp_rw [lintegral_const_mul _ hf]
        have hinner : Measurable (fun x : E d =>
            ∫⁻ y : E d, ENNReal.ofReal (‖y - θ‖ ^ 4) ∂N.noiseKernel x) :=
          hf.lintegral_kernel
        rw [← lintegral_const_mul _ hinner]
      _ ≤ ENNReal.ofReal (‖W‖ ^ 2) * (8 * (Cx + N.fourthMoment)) := by
        apply mul_le_mul' le_rfl
        rw [← Measure.lintegral_bind N.noiseKernel.aemeasurable]
        · exact N.bind_noiseKernel_sub_fourthMoment_le P θ Cx hCx
        · exact hf.aemeasurable
  · exact ((measurable_quadraticLoss W θ).pow measurable_const).aemeasurable

/-- Transfer a centered input fourth-moment bound to squared profile loss. -/
theorem profileKernelOutput_quadraticLoss_sq_le_of_input_fourth
    {d : ℕ} (N : FiniteDimensionalCenteredNoise d) {κ : ℝ}
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (P : ProbabilityMeasure (E d))
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) (θ : E d)
    (Cx : ℝ≥0∞)
    (hCx : (∫⁻ x : E d, ENNReal.ofReal (‖x - θ‖ ^ 4)
      ∂(P : Measure (E d))) ≤ Cx) :
    (∫⁻ y : E d, (quadraticLoss W θ y)^2 ∂
      (profileKernelOutputProbabilityMeasure (N.toProfileKernel κ hprofile) P : Measure (E d))) ≤
      ENNReal.ofReal (‖W‖ ^ 2) * (8 * (Cx + N.fourthMoment)) := by
  simpa only [profileKernelOutputProbabilityMeasure_coe, FiniteDimensionalCenteredNoise.toProfileKernel_kernel] using
    bind_noiseKernel_quadraticLoss_sq_le N P W hW θ Cx hCx
/-- Raw input fourth moments suffice, with the target shift controlled explicitly. -/
theorem profileKernelOutput_quadraticLoss_sq_le_of_raw_input_fourth
    {d : ℕ} (N : FiniteDimensionalCenteredNoise d) {κ : ℝ}
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (P : ProbabilityMeasure (E d))
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) (θ : E d)
    (Cx : ℝ≥0∞)
    (hCx : (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4)
      ∂(P : Measure (E d))) ≤ Cx) :
    (∫⁻ y : E d, (quadraticLoss W θ y)^2 ∂
      (profileKernelOutputProbabilityMeasure (N.toProfileKernel κ hprofile) P : Measure (E d))) ≤
      ENNReal.ofReal (‖W‖ ^ 2) *
        (8 * (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) + N.fourthMoment)) := by
  apply profileKernelOutput_quadraticLoss_sq_le_of_input_fourth N hprofile P W hW θ
    (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)))
  exact input_sub_fourthMoment_le_of_fourthMoment_le P θ Cx hCx

/-- Uniform fourth moments of the input and additive noise imply the square-loss
moment bound required for convergence of the unbounded quadratic risk.  The
weak convergence of the output laws remains an explicit hypothesis. -/
theorem profileQuadraticRisk_toReal_tendsto_of_output_weak_of_fourth_moment
    {d : ℕ} {κ : ℝ}
    (N : FiniteDimensionalCenteredNoise d)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hOutput : Tendsto (β := ProbabilityMeasure (E d))
      (fun n => profileKernelOutputProbabilityMeasure
        (N.toProfileKernel κ hprofile) (P n)) atTop
        (𝓝 (profileKernelOutputProbabilityMeasure
          (N.toProfileKernel κ hprofile) P_lim)))
    (Cx Cz : ℝ≥0∞)
    (hCx_top : Cx ≠ ∞) (hCz_top : Cz ≠ ∞)
    (hInput : ∀ n, (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4)
      ∂(P n : Measure (E d))) ≤ Cx)
    (hInput_lim : (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4)
      ∂(P_lim : Measure (E d))) ≤ Cx)
    (hNoise : N.fourthMoment ≤ Cz)
    (W : E d →L[ℝ] E d) (θ : E d) (hW : PositiveSemidefinite W) :
    Tendsto
      (fun n => (profileRisk (N.toProfileKernel κ hprofile)
        (P n : Measure (E d)) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk (N.toProfileKernel κ hprofile)
        (P_lim : Measure (E d)) (quadraticLoss W θ)).toReal)) := by
  let C : ℝ≥0∞ := ENNReal.ofReal (‖W‖ ^ 2) *
    (8 * (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) + Cz))
  have hC : C ≠ ∞ := by
    dsimp [C]
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply ENNReal.mul_ne_top (by norm_num)
    have hinner : 8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) ≠ ∞ := by
      apply ENNReal.mul_ne_top (by norm_num)
      exact ENNReal.add_ne_top.mpr
        ⟨hCx_top, ENNReal.ofReal_ne_top⟩
    exact ENNReal.add_ne_top.mpr ⟨hinner, hCz_top⟩
  have hMoment : ∀ n, (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (profileKernelOutputProbabilityMeasure
        (N.toProfileKernel κ hprofile) (P n) : Measure (E d))) ≤ C := by
    intro n
    calc
      _ ≤ ENNReal.ofReal (‖W‖ ^ 2) *
          (8 * (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) + N.fourthMoment)) :=
        profileKernelOutput_quadraticLoss_sq_le_of_raw_input_fourth
          N hprofile (P n) W hW θ Cx (hInput n)
      _ ≤ C := by
        dsimp [C]
        gcongr
        simpa [FiniteDimensionalCenteredNoise.fourthMoment] using hNoise
  have hMoment_lim : (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (profileKernelOutputProbabilityMeasure
        (N.toProfileKernel κ hprofile) P_lim : Measure (E d))) ≤ C := by
    calc
      _ ≤ ENNReal.ofReal (‖W‖ ^ 2) *
          (8 * (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) + N.fourthMoment)) :=
        profileKernelOutput_quadraticLoss_sq_le_of_raw_input_fourth
          N hprofile P_lim W hW θ Cx hInput_lim
      _ ≤ C := by
        dsimp [C]
        gcongr
        simpa [FiniteDimensionalCenteredNoise.fourthMoment] using hNoise
  exact profileQuadraticRisk_toReal_tendsto_of_varying_output_weak_of_uniform_lintegral_sq
    (fun _ : ℕ => N.toProfileKernel κ hprofile)
    (N.toProfileKernel κ hprofile) P P_lim hOutput W θ hW C hC hMoment hMoment_lim
end FormalDP

namespace FormalDP

/-! ## Law-level additive weak limits -/

private theorem quadraticLossTruncBCF_risk_eq
    {p : ℕ} (Q : ProbabilityMeasure (E p))
    (W : E p →L[ℝ] E p) (θ : E p)
    (hW : PositiveSemidefinite W) (k : ℕ) :
    (∫⁻ z, min (quadraticLoss W θ z) (k : ℝ≥0∞)
      ∂(Q : Measure (E p))).toReal =
      ∫ z, quadraticLossTruncBCF W θ hW k z ∂
        (Q : Measure (E p)) := by
  rw [show (fun z : E p => min (quadraticLoss W θ z) (k : ℝ≥0∞)) =
      (fun z => ENNReal.ofReal (quadraticLossTruncBCF W θ hW k z)) by
    funext z
    exact (quadraticLossTruncBCF_loss_eq W θ hW k z).symm]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall
      (fun z => quadraticLossTruncBCF_nonneg W θ hW k z))
    (quadraticLossTruncBCF W θ hW k).continuous.measurable.aestronglyMeasurable).symm

private theorem additiveQuadraticRisk_trunc_tendsto_of_output_weak
    {p : ℕ}
    (Q : ℕ → ProbabilityMeasure (E p)) (Q_lim : ProbabilityMeasure (E p))
    (hOutput : Tendsto (fun n => Q n) atTop (𝓝 Q_lim))
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W) (k : ℕ) :
    Tendsto
      (fun n => (∫⁻ z, min (quadraticLoss W θ z) (k : ℝ≥0∞)
        ∂(Q n : Measure (E p))).toReal) atTop
      (𝓝 ((∫⁻ z, min (quadraticLoss W θ z) (k : ℝ≥0∞)
        ∂(Q_lim : Measure (E p))).toReal)) := by
  have htest :=
    MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      hOutput (quadraticLossTruncBCF W θ hW k)
  have hleft :
      (fun n => (∫⁻ z, min (quadraticLoss W θ z) (k : ℝ≥0∞)
        ∂(Q n : Measure (E p))).toReal) =
      (fun n => ∫ z, quadraticLossTruncBCF W θ hW k z ∂
        (Q n : Measure (E p))) := by
    funext n
    exact quadraticLossTruncBCF_risk_eq (Q n) W θ hW k
  have hright :
      (∫⁻ z, min (quadraticLoss W θ z) (k : ℝ≥0∞)
        ∂(Q_lim : Measure (E p))).toReal =
      ∫ z, quadraticLossTruncBCF W θ hW k z ∂
        (Q_lim : Measure (E p)) :=
    quadraticLossTruncBCF_risk_eq Q_lim W θ hW k
  rw [hleft, hright]
  exact htest

/-! The following theorem is law-level: it does not mention a profile
certificate.  A later additive weak-convergence theorem can therefore supply
its `hOutput` directly from weak convergence of the input and noise laws. -/

theorem noiseKernel_quadraticRisk_toReal_tendsto_of_output_weak_of_fourth_moment
    {d : ℕ}
    (N : ℕ → FiniteDimensionalCenteredNoise d)
    (N_lim : FiniteDimensionalCenteredNoise d)
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hOutput : Tendsto (β := ProbabilityMeasure (E d))
      (fun n =>
        (⟨(P n : Measure (E d)).bind (N n).noiseKernel, by infer_instance⟩ :
          ProbabilityMeasure (E d))) atTop
      (@nhds (ProbabilityMeasure (E d)) ProbabilityMeasure.instTopologicalSpace
        (⟨(P_lim : Measure (E d)).bind N_lim.noiseKernel, by infer_instance⟩ :
          ProbabilityMeasure (E d))))
    (Cx Cz : ℝ≥0∞)
    (hCx_top : Cx ≠ ∞) (hCz_top : Cz ≠ ∞)
    (hInput : ∀ n, (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4)
      ∂(P n : Measure (E d))) ≤ Cx)
    (hInput_lim : (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4)
      ∂(P_lim : Measure (E d))) ≤ Cx)
    (hNoise : ∀ n, (N n).fourthMoment ≤ Cz)
    (hNoise_lim : N_lim.fourthMoment ≤ Cz)
    (W : E d →L[ℝ] E d) (θ : E d) (hW : PositiveSemidefinite W) :
    Tendsto
      (fun n => (∫⁻ y : E d, quadraticLoss W θ y ∂
        ((P n : Measure (E d)).bind (N n).noiseKernel)).toReal) atTop
      (𝓝 ((∫⁻ y : E d, quadraticLoss W θ y ∂
        ((P_lim : Measure (E d)).bind N_lim.noiseKernel)).toReal)) := by
  let C : ℝ≥0∞ := ENNReal.ofReal (‖W‖ ^ 2) *
    (8 * (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) + Cz))
  have hC : C ≠ ∞ := by
    dsimp [C]
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply ENNReal.mul_ne_top (by norm_num)
    have hinner : 8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) ≠ ∞ := by
      apply ENNReal.mul_ne_top (by norm_num)
      exact ENNReal.add_ne_top.mpr
        ⟨hCx_top, ENNReal.ofReal_ne_top⟩
    exact ENNReal.add_ne_top.mpr ⟨hinner, hCz_top⟩
  let Q : ℕ → ProbabilityMeasure (E d) := fun n =>
    ⟨(P n : Measure (E d)).bind (N n).noiseKernel, by infer_instance⟩
  let Q_lim : ProbabilityMeasure (E d) :=
    ⟨(P_lim : Measure (E d)).bind N_lim.noiseKernel, by infer_instance⟩
  have hQ : Tendsto Q atTop (𝓝 Q_lim) := by
    simpa [Q, Q_lim] using hOutput
  have hMoment : ∀ n, (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (Q n : Measure (E d))) ≤ C := by
    intro n
    dsimp [Q]
    calc
      _ ≤ ENNReal.ofReal (‖W‖ ^ 2) *
          (8 * (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) + (N n).fourthMoment)) :=
        bind_noiseKernel_quadraticLoss_sq_le (N n) (P n) W hW θ
          (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)))
          (input_sub_fourthMoment_le_of_fourthMoment_le (P n) θ Cx (hInput n))
      _ ≤ C := by
        dsimp [C]
        gcongr
        exact hNoise n
  have hMoment_lim : (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (Q_lim : Measure (E d))) ≤ C := by
    dsimp [Q_lim]
    calc
      _ ≤ ENNReal.ofReal (‖W‖ ^ 2) *
          (8 * (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) + N_lim.fourthMoment)) :=
        bind_noiseKernel_quadraticLoss_sq_le N_lim P_lim W hW θ
          (8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)))
          (input_sub_fourthMoment_le_of_fourthMoment_le P_lim θ Cx hInput_lim)
      _ ≤ C := by
        dsimp [C]
        gcongr
        exact hNoise_lim
  have hL : Measurable (quadraticLoss W θ) := measurable_quadraticLoss W θ
  let r : ℕ → ℝ := fun n =>
    (∫⁻ z, quadraticLoss W θ z ∂(Q n : Measure (E d))).toReal
  let r_lim : ℝ :=
    (∫⁻ z, quadraticLoss W θ z ∂(Q_lim : Measure (E d))).toReal
  let trunc : ℕ → ℕ → ℝ := fun k n =>
    (∫⁻ z, min (quadraticLoss W θ z) (k : ℝ≥0∞)
      ∂(Q n : Measure (E d))).toReal
  let trunc_lim : ℕ → ℝ := fun k =>
    (∫⁻ z, min (quadraticLoss W θ z) (k : ℝ≥0∞)
      ∂(Q_lim : Measure (E d))).toReal
  have htrunc : ∀ k, Tendsto (fun n => trunc k n) atTop
      (𝓝 (trunc_lim k)) := by
    intro k
    dsimp [trunc, trunc_lim]
    exact additiveQuadraticRisk_trunc_tendsto_of_output_weak
      Q Q_lim hQ W θ hW k
  have hTail : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      |r_lim - trunc_lim k| < ε ∧ ∀ᶠ n in atTop,
        |r n - trunc k n| < ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (C.toReal / ε)
    have hk0 : 0 < k := by
      have hk0real : (0 : ℝ) < (k : ℝ) :=
        (div_nonneg (ENNReal.toReal_nonneg : 0 ≤ C.toReal) hε.le).trans_lt hk
      exact Nat.cast_pos.mp hk0real
    have hsmall : C.toReal / (k : ℝ) < ε := by
      apply (div_lt_iff₀ (by exact_mod_cast hk0)).mpr
      have hk' := (div_lt_iff₀ hε).mp hk
      simpa [mul_comm] using hk'
    refine ⟨k, ?_, ?_⟩
    · exact (lintegral_sub_min_toReal_le_div_of_lintegral_sq_le
        (Q_lim : Measure (E d)) (quadraticLoss W θ) hL C hC hMoment_lim k hk0).2.trans_lt hsmall
    · filter_upwards [] with n
      exact (lintegral_sub_min_toReal_le_div_of_lintegral_sq_le
        (Q n : Measure (E d)) (quadraticLoss W θ) hL C hC (hMoment n) k hk0).2.trans_lt hsmall
  have hconv := tendsto_of_uniform_truncation r r_lim trunc trunc_lim htrunc hTail
  simpa [Q, Q_lim, r, r_lim] using hconv

end FormalDP

namespace FormalDP

/-! The additive weak-convergence bridge removes the output-law hypothesis for
actual finite-dimensional centred noises. -/

theorem noiseKernel_quadraticRisk_toReal_tendsto_of_fourth_moment
    {d : ℕ}
    (N : ℕ → FiniteDimensionalCenteredNoise d)
    (N_lim : FiniteDimensionalCenteredNoise d)
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hP : Tendsto P atTop (𝓝 P_lim))
    (hN : Tendsto (β := ProbabilityMeasure (E d))
      (fun n =>
        (⟨(N n).law, (N n).probability⟩ : ProbabilityMeasure (E d))) atTop
      (@nhds (ProbabilityMeasure (E d)) ProbabilityMeasure.instTopologicalSpace
        (⟨N_lim.law, N_lim.probability⟩ : ProbabilityMeasure (E d))))
    (Cx Cz : ℝ≥0∞)
    (hCx_top : Cx ≠ ∞) (hCz_top : Cz ≠ ∞)
    (hInput : ∀ n, (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4)
      ∂(P n : Measure (E d))) ≤ Cx)
    (hInput_lim : (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4)
      ∂(P_lim : Measure (E d))) ≤ Cx)
    (hNoise : ∀ n, (N n).fourthMoment ≤ Cz)
    (hNoise_lim : N_lim.fourthMoment ≤ Cz)
    (W : E d →L[ℝ] E d) (θ : E d) (hW : PositiveSemidefinite W) :
    Tendsto
      (fun n => (∫⁻ y : E d, quadraticLoss W θ y ∂
        ((P n : Measure (E d)).bind (N n).noiseKernel)).toReal) atTop
      (𝓝 ((∫⁻ y : E d, quadraticLoss W θ y ∂
        ((P_lim : Measure (E d)).bind N_lim.noiseKernel)).toReal)) := by
  let Q : ℕ → ProbabilityMeasure (E d) := fun n =>
    (⟨(N n).law, (N n).probability⟩ : ProbabilityMeasure (E d))
  let Q_lim : ProbabilityMeasure (E d) :=
    (⟨N_lim.law, N_lim.probability⟩ : ProbabilityMeasure (E d))
  have hOutput_add : Tendsto
      (fun n => additiveNoiseBindProbabilityMeasure (P n) (Q n)) atTop
      (@nhds (ProbabilityMeasure (E d)) ProbabilityMeasure.instTopologicalSpace
        (additiveNoiseBindProbabilityMeasure P_lim Q_lim)) := by
    exact additiveNoiseBindProbabilityMeasure_tendsto P Q P_lim Q_lim hP hN
  have hOutput : Tendsto (β := ProbabilityMeasure (E d))
      (fun n =>
        (⟨(P n : Measure (E d)).bind (N n).noiseKernel, by infer_instance⟩ :
          ProbabilityMeasure (E d))) atTop
      (@nhds (ProbabilityMeasure (E d)) ProbabilityMeasure.instTopologicalSpace
        (⟨(P_lim : Measure (E d)).bind N_lim.noiseKernel, by infer_instance⟩ :
          ProbabilityMeasure (E d))) := by
    have heq : (fun n =>
        (⟨(P n : Measure (E d)).bind (N n).noiseKernel, by infer_instance⟩ :
          ProbabilityMeasure (E d))) =
        (fun n => additiveNoiseBindProbabilityMeasure (P n) (Q n)) := by
      funext n
      apply Subtype.ext
      exact finiteNoise_bind_eq_additiveNoiseBind (N n) (P n)
    have heq_lim :
        (⟨(P_lim : Measure (E d)).bind N_lim.noiseKernel, by infer_instance⟩ :
          ProbabilityMeasure (E d)) =
        additiveNoiseBindProbabilityMeasure P_lim Q_lim := by
      apply Subtype.ext
      exact finiteNoise_bind_eq_additiveNoiseBind N_lim P_lim
    rw [heq, heq_lim]
    exact hOutput_add
  exact noiseKernel_quadraticRisk_toReal_tendsto_of_output_weak_of_fourth_moment
    N N_lim P P_lim hOutput Cx Cz hCx_top hCz_top hInput hInput_lim
    hNoise hNoise_lim W θ hW

/-! The profile form is a thin adapter around the law-level result.  The
profile inequalities are retained in the statement, but the convergence and
moment argument uses the actual additive kernels. -/

theorem profileQuadraticRisk_toReal_tendsto_of_varying_noise_of_fourth_moment
    {d : ℕ} {κ : ℕ → ℝ} {κ_lim : ℝ}
    (N : ℕ → FiniteDimensionalCenteredNoise d)
    (N_lim : FiniteDimensionalCenteredNoise d)
    (hprofile : ∀ n, ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      (N n).noiseKernel x A ≤
        profileFactor (κ n) (dist x y) * (N n).noiseKernel y A +
          profileDefect (κ n) (dist x y))
    (hprofile_lim : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N_lim.noiseKernel x A ≤
        profileFactor κ_lim (dist x y) * N_lim.noiseKernel y A +
          profileDefect κ_lim (dist x y))
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hP : Tendsto P atTop (𝓝 P_lim))
    (hN : Tendsto (β := ProbabilityMeasure (E d))
      (fun n =>
        (⟨(N n).law, (N n).probability⟩ : ProbabilityMeasure (E d))) atTop
      (@nhds (ProbabilityMeasure (E d)) ProbabilityMeasure.instTopologicalSpace
        (⟨N_lim.law, N_lim.probability⟩ : ProbabilityMeasure (E d))))
    (Cx Cz : ℝ≥0∞)
    (hCx_top : Cx ≠ ∞) (hCz_top : Cz ≠ ∞)
    (hInput : ∀ n, (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4)
      ∂(P n : Measure (E d))) ≤ Cx)
    (hInput_lim : (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4)
      ∂(P_lim : Measure (E d))) ≤ Cx)
    (hNoise : ∀ n, (N n).fourthMoment ≤ Cz)
    (hNoise_lim : N_lim.fourthMoment ≤ Cz)
    (W : E d →L[ℝ] E d) (θ : E d) (hW : PositiveSemidefinite W) :
    Tendsto
      (fun n => (profileRisk ((N n).toProfileKernel (κ n) (hprofile n))
        (P n : Measure (E d)) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk (N_lim.toProfileKernel κ_lim hprofile_lim)
        (P_lim : Measure (E d)) (quadraticLoss W θ)).toReal)) := by
  have h := noiseKernel_quadraticRisk_toReal_tendsto_of_fourth_moment
    N N_lim P P_lim hP hN Cx Cz hCx_top hCz_top hInput hInput_lim
    hNoise hNoise_lim W θ hW
  have heq : (fun n =>
      (profileRisk ((N n).toProfileKernel (κ n) (hprofile n))
        (P n : Measure (E d)) (quadraticLoss W θ)).toReal) =
      (fun n => (∫⁻ y : E d, quadraticLoss W θ y ∂
        ((P n : Measure (E d)).bind (N n).noiseKernel)).toReal) := by
    funext n
    rw [profileRisk_eq_bind _ _ _ (measurable_quadraticLoss W θ)]
    rfl
  have heq_lim :
      (profileRisk (N_lim.toProfileKernel κ_lim hprofile_lim)
        (P_lim : Measure (E d)) (quadraticLoss W θ)).toReal =
      (∫⁻ y : E d, quadraticLoss W θ y ∂
        ((P_lim : Measure (E d)).bind N_lim.noiseKernel)).toReal := by
    rw [profileRisk_eq_bind _ _ _ (measurable_quadraticLoss W θ)]
    rfl
  rw [heq, heq_lim]
  exact h

end FormalDP
