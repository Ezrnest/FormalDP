import FormalDP.PrivateStatistics.Risk.CountProfile

/-!
# PrivateStatistics / Risk / ProfileMomentTail

Higher moments give a concrete sufficient condition for the uniform quadratic
truncation tails required by the profile-risk weak-limit bridge.  The basic
estimate is the extended-real version of

`L - min L k ≤ L² / k`.

The module keeps the loss-square moment as an explicit hypothesis.  In the
quadratic specialization this is a fourth output moment, and no profile
inequality is used to infer it.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace FormalDP

/-! ## Pointwise and integrated truncation estimates -/

private theorem ennreal_sub_min_le_sq_div {x : ℝ≥0∞} {k : ℕ} (hk : 0 < k) :
    x - min x (k : ℝ≥0∞) ≤ x ^ 2 / (k : ℝ≥0∞) := by
  rw [tsub_le_iff_right]
  by_cases hx : x ≤ (k : ℝ≥0∞)
  · rw [min_eq_left hx]
    exact le_add_of_nonneg_left (by positivity)
  · have hkx : (k : ℝ≥0∞) ≤ x := le_of_not_ge hx
    have hdiv : x ≤ x ^ 2 / (k : ℝ≥0∞) := by
      rw [ENNReal.le_div_iff_mul_le]
      · simpa [pow_two, mul_comm] using (mul_le_mul_left hkx x)
      · exact Or.inl (by exact_mod_cast (Nat.ne_of_gt hk))
      · exact Or.inl ENNReal.coe_ne_top
    exact le_add_right hdiv

theorem lintegral_sub_min_le_lintegral_sq_div
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : Ω → ℝ≥0∞) (hL : Measurable L) (k : ℕ) (hk : 0 < k) :
    (∫⁻ x, L x - min (L x) (k : ℝ≥0∞) ∂μ) ≤
      (∫⁻ x, L x ^ 2 ∂μ) / (k : ℝ≥0∞) := by
  calc
    (∫⁻ x, L x - min (L x) (k : ℝ≥0∞) ∂μ) ≤
        ∫⁻ x, L x ^ 2 / (k : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro x
      exact ennreal_sub_min_le_sq_div hk
    _ = (∫⁻ x, L x ^ 2 ∂μ) / (k : ℝ≥0∞) := by
      simp_rw [ENNReal.div_eq_inv_mul]
      rw [lintegral_const_mul _ (hL.pow measurable_const)]

theorem lintegral_le_one_add_lintegral_sq
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → ℝ≥0∞) :
    (∫⁻ x, L x ∂μ) ≤ 1 + ∫⁻ x, L x ^ 2 ∂μ := by
  calc
    (∫⁻ x, L x ∂μ) ≤ ∫⁻ x, (1 : ℝ≥0∞) + L x ^ 2 ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : L x ≤ 1
      · exact le_add_right hx
      · have h1x : (1 : ℝ≥0∞) ≤ L x := le_of_not_ge hx
        have hxx : L x ≤ L x ^ 2 := by
          simpa [pow_two] using (mul_le_mul_left h1x (L x))
        exact le_add_left hxx
    _ = 1 + ∫⁻ x, L x ^ 2 ∂μ := by
      rw [lintegral_add_left]
      · simp [IsProbabilityMeasure.measure_univ]
      · exact measurable_const

/-! ## Real tails under a finite square-moment bound -/

theorem lintegral_sub_min_toReal_le_div
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : Ω → ℝ≥0∞) (hL : Measurable L)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hMoment : (∫⁻ x, L x ^ 2 ∂μ) ≤ C)
    (k : ℕ) (hk : 0 < k)
    (hRisk : (∫⁻ x, L x ∂μ) ≠ ∞) :
    |(∫⁻ x, L x ∂μ).toReal -
        (∫⁻ x, min (L x) (k : ℝ≥0∞) ∂μ).toReal| ≤ C.toReal / (k : ℝ) := by
  have htrunc_meas : Measurable (fun x => min (L x) (k : ℝ≥0∞)) :=
    hL.min measurable_const
  have htrunc_le :
      (∫⁻ x, min (L x) (k : ℝ≥0∞) ∂μ) ≤ ∫⁻ x, L x ∂μ := by
    apply lintegral_mono
    exact fun x => min_le_left _ _
  have htrunc_ne_top :
      (∫⁻ x, min (L x) (k : ℝ≥0∞) ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hRisk htrunc_le
  have hdiff :
      (∫⁻ x, L x ∂μ) - (∫⁻ x, min (L x) (k : ℝ≥0∞) ∂μ) ≤
        C / (k : ℝ≥0∞) := by
    calc
      (∫⁻ x, L x ∂μ) - (∫⁻ x, min (L x) (k : ℝ≥0∞) ∂μ) =
          ∫⁻ x, L x - min (L x) (k : ℝ≥0∞) ∂μ := by
        rw [lintegral_sub htrunc_meas htrunc_ne_top]
        exact Eventually.of_forall (fun x => min_le_left _ _)
      _ ≤ (∫⁻ x, L x ^ 2 ∂μ) / (k : ℝ≥0∞) :=
        lintegral_sub_min_le_lintegral_sq_div μ L hL k hk
      _ ≤ C / (k : ℝ≥0∞) := by
        exact ENNReal.div_le_div_right hMoment _
  have hdiff_real :
      |(∫⁻ x, L x ∂μ).toReal -
          (∫⁻ x, min (L x) (k : ℝ≥0∞) ∂μ).toReal| =
        ((∫⁻ x, L x ∂μ) -
          (∫⁻ x, min (L x) (k : ℝ≥0∞) ∂μ)).toReal := by
    rw [ENNReal.toReal_sub_of_le htrunc_le hRisk]
    rw [abs_of_nonneg]
    exact sub_nonneg.mpr (ENNReal.toReal_mono hRisk htrunc_le)
  rw [hdiff_real]
  calc
    ((∫⁻ x, L x ∂μ) -
        (∫⁻ x, min (L x) (k : ℝ≥0∞) ∂μ)).toReal ≤
      (C / (k : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono (ENNReal.div_ne_top hC
          (by exact_mod_cast (Nat.ne_of_gt hk))) hdiff
    _ = C.toReal / (k : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast]

theorem lintegral_sub_min_toReal_le_div_of_lintegral_sq_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → ℝ≥0∞) (hL : Measurable L)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hMoment : (∫⁻ x, L x ^ 2 ∂μ) ≤ C)
    (k : ℕ) (hk : 0 < k) :
    (∫⁻ x, L x ∂μ) ≠ ∞ ∧
      |(∫⁻ x, L x ∂μ).toReal -
          (∫⁻ x, min (L x) (k : ℝ≥0∞) ∂μ).toReal| ≤ C.toReal / (k : ℝ) := by
  have hRisk : (∫⁻ x, L x ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC⟩)
    exact (lintegral_le_one_add_lintegral_sq μ L).trans
      (by simpa [add_comm] using add_le_add_left hMoment 1)
  exact ⟨hRisk, lintegral_sub_min_toReal_le_div μ L hL C hC hMoment k hk hRisk⟩

/-! ## Profile-risk wrappers -/

theorem profileRisk_ne_top_of_output_lintegral_sq_le
    {d : ℕ} {p : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (E d) (E p)) (P : ProbabilityMeasure (E d))
    (L : E p → ℝ≥0∞) (hL : Measurable L)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hMoment : (∫⁻ z, L z ^ 2 ∂
      (profileKernelOutputProbabilityMeasure K P : Measure (E p))) ≤ C) :
    (profileRisk K (P : Measure (E d)) L) ≠ ∞ := by
  rw [profileRisk_eq_bind K (P : Measure (E d)) L hL]
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC⟩)
    ((lintegral_le_one_add_lintegral_sq
      (profileKernelOutputProbabilityMeasure K P : Measure (E p)) L).trans
      (by simpa [add_comm] using add_le_add_left hMoment 1))

theorem profileRisk_truncation_toReal_le_of_output_lintegral_sq_le
    {d : ℕ} {p : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (E d) (E p)) (P : ProbabilityMeasure (E d))
    (L : E p → ℝ≥0∞) (hL : Measurable L)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hMoment : (∫⁻ z, L z ^ 2 ∂
      (profileKernelOutputProbabilityMeasure K P : Measure (E p))) ≤ C)
    (k : ℕ) (hk : 0 < k) :
    |(profileRisk K (P : Measure (E d)) L).toReal -
        (profileRisk K (P : Measure (E d))
          (fun z => min (L z) (k : ℝ≥0∞))).toReal| ≤ C.toReal / (k : ℝ) := by
  rw [profileRisk_eq_bind K (P : Measure (E d)) L hL]
  rw [profileRisk_eq_bind K (P : Measure (E d))
    (fun z => min (L z) (k : ℝ≥0∞)) (hL.min measurable_const)]
  exact lintegral_sub_min_toReal_le_div_of_lintegral_sq_le
    (profileKernelOutputProbabilityMeasure K P : Measure (E p)) L hL C hC hMoment k hk |>.2

/-! ## Weak-output quadratic-risk corollary -/

/-- A uniform output fourth-moment bound supplies both the finite-risk and
uniform-tail hypotheses required by the varying-output quadratic-risk bridge.
For a general nonnegative loss `L`, the assumption is a uniform square-moment
bound; taking `L = quadraticLoss W θ` is the corresponding fourth output
moment condition. -/
theorem profileQuadraticRisk_toReal_tendsto_of_varying_output_weak_of_uniform_lintegral_sq
    {d p : ℕ} {κ : ℕ → ℝ}
    (K : ∀ n, ProfileKernel (κ n) (E d) (E p))
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim (E d) (E p))
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hOutput : Tendsto
      (fun n => profileKernelOutputProbabilityMeasure (K n) (P n)) atTop
        (𝓝 (profileKernelOutputProbabilityMeasure K_lim P_lim)))
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hMoment : ∀ n, (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (profileKernelOutputProbabilityMeasure (K n) (P n) : Measure (E p))) ≤ C)
    (hMoment_lim : (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (profileKernelOutputProbabilityMeasure K_lim P_lim : Measure (E p))) ≤ C) :
    Tendsto
      (fun n => (profileRisk (K n) (P n : Measure (E d))
        (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk K_lim (P_lim : Measure (E d))
        (quadraticLoss W θ)).toReal)) := by
  let hL : Measurable (quadraticLoss W θ) := measurable_quadraticLoss W θ
  have hfinite : ∀ n, (profileRisk (K n) (P n : Measure (E d))
      (quadraticLoss W θ)) ≠ ∞ := by
    intro n
    exact profileRisk_ne_top_of_output_lintegral_sq_le
      (K n) (P n) (quadraticLoss W θ) hL C hC (hMoment n)
  have hfinite_lim : (profileRisk K_lim (P_lim : Measure (E d))
      (quadraticLoss W θ)) ≠ ∞ := by
    exact profileRisk_ne_top_of_output_lintegral_sq_le
      K_lim P_lim (quadraticLoss W θ) hL C hC hMoment_lim
  have hTail : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      |(profileRisk K_lim (P_lim : Measure (E d)) (quadraticLoss W θ)).toReal -
          (profileRisk K_lim (P_lim : Measure (E d))
            (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal| < ε ∧
      ∀ᶠ n in atTop,
        |(profileRisk (K n) (P n : Measure (E d)) (quadraticLoss W θ)).toReal -
          (profileRisk (K n) (P n : Measure (E d))
            (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal| < ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (C.toReal / ε)
    have hk0 : 0 < k := by
      have hk0real : (0 : ℝ) < (k : ℝ) :=
        (div_nonneg (ENNReal.toReal_nonneg : 0 ≤ C.toReal) hε.le).trans_lt hk
      exact (Nat.cast_pos.mp hk0real)
    have hsmall : C.toReal / (k : ℝ) < ε := by
      apply (div_lt_iff₀ (by exact_mod_cast hk0)).mpr
      have hk' := (div_lt_iff₀ hε).mp hk
      simpa [mul_comm] using hk'
    refine ⟨k, ?_, ?_⟩
    · exact (profileRisk_truncation_toReal_le_of_output_lintegral_sq_le
        K_lim P_lim (quadraticLoss W θ) hL C hC hMoment_lim k hk0).trans_lt hsmall
    · filter_upwards [] with n
      exact (profileRisk_truncation_toReal_le_of_output_lintegral_sq_le
        (K n) (P n) (quadraticLoss W θ) hL C hC (hMoment n) k hk0).trans_lt hsmall
  exact profileQuadraticRisk_toReal_tendsto_of_varying_output_weak_of_uniform_tail
    K K_lim P P_lim hOutput W θ hW hfinite hfinite_lim hTail

/-- The fixed-profile categorical count specialization.  The required output
weak convergence is supplied by the bounded-Lipschitz transfer interface;
the two square-moment bounds are the only additional inputs needed for the
unbounded quadratic loss. -/
theorem normalizedCategoricalCount_profileQuadraticRisk_toReal_tendsto_of_uniform_lintegral_sq
    {d p : ℕ} {κ : ℝ}
    (q : CategoricalParameter d)
    (K : ProfileKernel κ (E d) (E p))
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q t⟫)
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hMoment : ∀ n, (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLaw q n) : Measure (E p))) ≤ C)
    (hMoment_lim : (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (profileKernelOutputProbabilityMeasure K
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d)) : Measure (E p))) ≤ C) :
    Tendsto
      (fun n => (profileRisk K (normalizedCategoricalCountLaw q n : Measure (E d))
        (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk K
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d)) (quadraticLoss W θ)).toReal)) := by
  let P_lim : ProbabilityMeasure (E d) :=
    ⟨(stdGaussian (E d)).map A,
      (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩
  have hOutput := normalizedCategoricalCount_profileOutputProbabilityMeasure_tendsto
    q K hK A hA
  have hMoment_lim' : (∫⁻ z, (quadraticLoss W θ z) ^ 2 ∂
      (profileKernelOutputProbabilityMeasure K P_lim : Measure (E p))) ≤ C := by
    simpa [P_lim] using hMoment_lim
  have h := profileQuadraticRisk_toReal_tendsto_of_varying_output_weak_of_uniform_lintegral_sq
    (fun _ : ℕ => K) K (fun n => normalizedCategoricalCountLaw q n) P_lim hOutput
    W θ hW C hC hMoment hMoment_lim'
  simpa [P_lim] using h

end FormalDP
