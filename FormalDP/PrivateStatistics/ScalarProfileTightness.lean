import FormalDP.Privacy.Profile
import FormalDP.Probability.MomentCompactness
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# PrivateStatistics / Scalar profile tightness

A positive input-ball mass transfers tightness of mixed output laws to the
zero-input fibre of a scalar profile kernel.  Uniform output second moments
therefore provide a compactness and subsequence interface for the fibre laws.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology ENNReal NNReal
namespace FormalDP

/-- The probability law obtained by binding a profile kernel against an input law. -/
def profileKernelBindProbabilityMeasure
    {E F : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [MeasurableSpace F]
    {κ : ℝ} (K : ProfileKernel κ E F) (P : ProbabilityMeasure E) :
    ProbabilityMeasure F :=
  ⟨(P : Measure E).bind K.kernel, by infer_instance⟩

@[simp] theorem profileKernelBindProbabilityMeasure_coe
    {E F : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [MeasurableSpace F]
    {κ : ℝ} (K : ProfileKernel κ E F) (P : ProbabilityMeasure E) :
    (profileKernelBindProbabilityMeasure K P : Measure F) =
      (P : Measure E).bind K.kernel := rfl

private def outputLaw {E F : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [MeasurableSpace F]
    {κ : ℝ} (K : ProfileKernel κ E F) (P : ProbabilityMeasure E) : ProbabilityMeasure F :=
  profileKernelBindProbabilityMeasure K P

private lemma profileKernel_fiber_measure_event_le
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F]
    {κ : ℝ} (K : ProfileKernel κ E F) (P : ProbabilityMeasure E) (x0 : E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {r : ℝ}
    (hP : 0 < (P : Measure E) {x : E | dist x0 x ≤ r})
    {A : Set F} (hA : MeasurableSet A) :
    (K.kernel x0) A ≤ profileDefect κ r +
      profileFactor κ r / (P : Measure E) {x : E | dist x0 x ≤ r} *
        (outputLaw K P : Measure F) A := by
  let B : Set E := {x : E | dist x0 x ≤ r}
  let p : ℝ≥0∞ := (P : Measure E) B
  let f : ℝ≥0∞ := profileFactor κ r
  let e : ℝ≥0∞ := profileDefect κ r
  have hB : MeasurableSet B := by
    dsimp [B]
    exact measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
  have hp0 : p ≠ 0 := by simpa [p, B] using ne_of_gt hP
  have hpTop : p ≠ ∞ := measure_ne_top _ _
  have hprof (x : E) (hx : x ∈ B) :
      (K.kernel x0) A ≤ f * (K.kernel x) A + e := by
    have hdist : dist x0 x ≤ r := by
      exact hx
    have hh := K.profile x0 x A hA
    have hf := profileFactor_mono_of_le hκ hdist
    have he := profileDefect_mono_of_le hκ hκ1 dist_nonneg hdist
    dsimp [f, e]
    calc
      (K.kernel x0) A ≤ profileFactor κ (dist x0 x) * (K.kernel x) A +
          profileDefect κ (dist x0 x) := hh
      _ ≤ profileFactor κ r * (K.kernel x) A + profileDefect κ r := by
        gcongr
  have hlin : p * (K.kernel x0) A ≤ f * (outputLaw K P : Measure F) A + e * p := by
    have hrest := lintegral_mono_ae (μ := (P : Measure E).restrict B)
      ((ae_restrict_mem hB).mono (fun x hx => hprof x hx))
    have hleft : (∫⁻ _ : E, (K.kernel x0) A ∂(P : Measure E).restrict B) =
        p * (K.kernel x0) A := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      simp [p, mul_comm]
    have hright : (∫⁻ x : E, f * (K.kernel x) A + e ∂
        (P : Measure E).restrict B) ≤
        f * (outputLaw K P : Measure F) A + e * p := by
      calc
        (∫⁻ x : E, f * (K.kernel x) A + e ∂(P : Measure E).restrict B) =
            f * (∫⁻ x : E, (K.kernel x) A ∂(P : Measure E).restrict B) + e * p := by
          rw [lintegral_add_left]
          · rw [lintegral_const_mul, lintegral_const, Measure.restrict_apply_univ]
            exact (K.kernel.measurable_coe hA)
          · exact (K.kernel.measurable_coe hA).const_mul f
        _ ≤ f * (∫⁻ x : E, (K.kernel x) A ∂(P : Measure E)) + e * p := by
          calc
            f * (∫⁻ x : E, (K.kernel x) A ∂(P : Measure E).restrict B) + e * p =
                e * p + f * (∫⁻ x : E, (K.kernel x) A ∂(P : Measure E).restrict B) := by rw [add_comm]
            _ ≤ e * p + f * (∫⁻ x : E, (K.kernel x) A ∂(P : Measure E)) := by
              exact add_le_add_right
                (mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) f) _
            _ = f * (∫⁻ x : E, (K.kernel x) A ∂(P : Measure E)) + e * p := by rw [add_comm]
        _ = f * (outputLaw K P : Measure F) A + e * p := by
          rw [show (outputLaw K P : Measure F) = (P : Measure E).bind K.kernel by rfl,
            Measure.bind_apply hA K.kernel.aemeasurable]
    rw [← hleft]
    exact hrest.trans hright
  have hquot : (K.kernel x0) A ≤ (f * (outputLaw K P : Measure F) A + e * p) / p := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hp0) (Or.inl hpTop)).2
    simpa [mul_comm] using hlin
  have hsplit : (f * (outputLaw K P : Measure F) A + e * p) / p =
      e + f / p * (outputLaw K P : Measure F) A := by
    rw [ENNReal.add_div]
    have he : e * p / p = e := by
      rw [mul_div_assoc, ENNReal.div_self hp0 hpTop, mul_one]
    calc
      f * (outputLaw K P : Measure F) A / p + e * p / p =
          f / p * (outputLaw K P : Measure F) A + e := by
            rw [he]
            congr 1
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
            ac_rfl
      _ = e + f / p * (outputLaw K P : Measure F) A := add_comm _ _
  rw [hsplit] at hquot
  simpa [B, p, f, e] using hquot

private lemma half_add_enn (q : ℝ≥0∞) : q / 2 + q / 2 = q := by
  by_cases hq : q = ∞
  · simp [hq]
  rw [← ENNReal.ofReal_toReal hq]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private lemma ennreal_div_transfer {f p q m : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    (hf0 : f ≠ 0) (hfTop : f ≠ ∞) (hm : m ≤ q * p / f) :
    f / p * m ≤ q := by
  calc
    f / p * m ≤ f / p * (q * p / f) := mul_le_mul_right hm _
    _ = q := by
      rw [ENNReal.div_eq_inv_mul]
      rw [ENNReal.div_eq_inv_mul]
      calc
        p⁻¹ * f * (f⁻¹ * (q * p)) = p⁻¹ * (f * f⁻¹) * (q * p) := by ac_rfl
        _ = p⁻¹ * 1 * (q * p) := by rw [ENNReal.mul_inv_cancel hf0 hfTop]
        _ = p⁻¹ * (q * p) := by simp
        _ = q := by
          calc
            p⁻¹ * (q * p) = q * (p⁻¹ * p) := by ac_rfl
            _ = q * 1 := by rw [ENNReal.inv_mul_cancel hp0 hpTop]
            _ = q := by simp

private lemma profileDefect_small_radius
    (κ : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ profileDefect κ r < ε / 2 := by
  have hcont : Continuous (fun r : ℝ => profileDefect κ r) := by
    exact ENNReal.continuous_ofReal.comp (dpProfileDelta_continuous κ)
  have hz : profileDefect κ 0 = 0 := by
    simp [profileDefect, dpProfileDelta]
  have hhalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hev : {r : ℝ | profileDefect κ r < ε / 2} ∈ 𝓝 (0 : ℝ) := by
    have hmem : Set.Iio (ε / 2) ∈ 𝓝 (profileDefect κ 0) := Iio_mem_nhds (by simpa [hz] using hhalf)
    exact hcont.continuousAt hmem
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ / 2, by positivity, ?_⟩
  apply hsub
  rw [Metric.mem_ball]
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- Tight mixed outputs imply tightness at every input with positive mass in
each neighbourhood. The input and output spaces need not coincide. -/
theorem profileKernel_fiber_isTight_of_bind_isTight
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [ProperSpace F] [SecondCountableTopology F] [BorelSpace F]
    {κ : ℝ} (K : ℕ → ProfileKernel κ E F) (P : ProbabilityMeasure E) (x0 : E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r → 0 < (P : Measure E) {x : E | dist x0 x ≤ r})
    (hOut : IsTightMeasureSet {x : Measure F | ∃ n,
      (P : Measure E).bind (K n).kernel = x}) :
    IsTightMeasureSet {x : Measure F | ∃ n, (K n).kernel x0 = x} := by
  apply isTightMeasureSet_of_tendsto_measure_norm_gt
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, hr, hsmall⟩ := profileDefect_small_radius κ ε hε
  let B : Set E := {x : E | dist x0 x ≤ r}
  let p : ℝ≥0∞ := (P : Measure E) B
  let f : ℝ≥0∞ := profileFactor κ r
  have hB : MeasurableSet B := by
    dsimp [B]
    exact measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
  have hp : 0 < p := by simpa [p, B] using hP r hr
  have hp0 : p ≠ 0 := hp.ne'
  have hpTop : p ≠ ∞ := measure_ne_top _ _
  have hf : 0 < f := by
    dsimp [f, profileFactor]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hf0 : f ≠ 0 := hf.ne'
  have hfTop : f ≠ ∞ := by
    dsimp [f, profileFactor]
    exact ENNReal.ofReal_ne_top
  let η : ℝ≥0∞ := (ε / 2) * p / f
  have hη : 0 < η := by
    change 0 < ((ε / 2) * p) / f
    have hhalf0 : ε / 2 ≠ 0 :=
      (ENNReal.div_ne_zero).2 ⟨hε.ne', by norm_num⟩
    exact ENNReal.div_pos (ENNReal.mul_pos hhalf0 hp0).ne' hfTop
  have hOutTail := tendsto_measure_norm_gt_of_isTightMeasureSet hOut
  rw [ENNReal.tendsto_atTop_zero] at hOutTail
  obtain ⟨N, hN⟩ := hOutTail η hη
  let R : ℝ := max N 1
  have hMtail : ∀ n : ℕ,
      (P : Measure E).bind (K n).kernel {x : F | R < ‖x‖} ≤ η := by
    intro n
    have hsup := hN R (le_max_left _ _)
    have hmem : (P : Measure E).bind (K n).kernel ∈
        {x : Measure F | ∃ m, (P : Measure E).bind (K m).kernel = x} := ⟨n, rfl⟩
    have hi :
        (P : Measure E).bind (K n).kernel {x : F | R < ‖x‖} ≤
          ⨆ (_h : (P : Measure E).bind (K n).kernel ∈
            {x : Measure F | ∃ m, (P : Measure E).bind (K m).kernel = x}),
            ((P : Measure E).bind (K n).kernel) {x : F | R < ‖x‖} := by
      exact le_iSup (fun (_h : (P : Measure E).bind (K n).kernel ∈
        {x : Measure F | ∃ m, (P : Measure E).bind (K m).kernel = x}) =>
          ((P : Measure E).bind (K n).kernel) {x : F | R < ‖x‖}) hmem
    exact (le_iSup_of_le ((P : Measure E).bind (K n).kernel) hi).trans hsup
  refine ⟨R, ?_⟩
  intro R' hRR
  have hMtail' : ∀ n : ℕ,
      (P : Measure E).bind (K n).kernel {x : F | R' < ‖x‖} ≤ η := by
    intro n
    apply (measure_mono ?_).trans (hMtail n)
    intro x hx
    exact lt_of_le_of_lt hRR hx
  have hA : MeasurableSet {x : F | R' < ‖x‖} := by
    exact measurableSet_lt measurable_const measurable_norm
  refine iSup_le fun μ => iSup_le fun hμ => ?_
  rcases hμ with ⟨n, rfl⟩
  have hev := profileKernel_fiber_measure_event_le (K n) P x0 hκ hκ1 (by simpa [p, B] using hp)
    hA
  have hbound : profileDefect κ r + f / p *
      ((P : Measure E).bind (K n).kernel) {x : F | R' < ‖x‖} ≤ ε := by
    calc
      profileDefect κ r + f / p *
          ((P : Measure E).bind (K n).kernel) {x : F | R' < ‖x‖} ≤
          ε / 2 + f / p *
            ((P : Measure E).bind (K n).kernel) {x : F | R' < ‖x‖} := by
              gcongr
      _ ≤ ε / 2 + ε / 2 := by
        gcongr
        apply ennreal_div_transfer hp0 hpTop hf0 hfTop
        simpa [η] using hMtail' n
      _ = ε := half_add_enn ε
  exact hev.trans hbound

theorem profileKernel_zero_isTight_of_bind_isTight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [ProperSpace E] [SecondCountableTopology E] [BorelSpace E]
    {κ : ℝ} (K : ℕ → ProfileKernel κ E E) (P : ProbabilityMeasure E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r → 0 < (P : Measure E) {x : E | ‖x‖ ≤ r})
    (hOut : IsTightMeasureSet {x : Measure E | ∃ n,
      (P : Measure E).bind (K n).kernel = x}) :
    IsTightMeasureSet {x : Measure E | ∃ n, (K n).kernel 0 = x} := by
  apply profileKernel_fiber_isTight_of_bind_isTight K P 0 hκ hκ1 _ hOut
  intro r hr
  simpa only [dist_zero_left] using hP r hr

/-- The output law on the zero fibre of a scalar profile kernel. -/
def profileKernelZeroProbabilityMeasure
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {κ : ℝ} (K : ProfileKernel κ E E) : ProbabilityMeasure E :=
  ⟨K.kernel 0, inferInstance⟩

@[simp] theorem profileKernelZeroProbabilityMeasure_coe
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {κ : ℝ} (K : ProfileKernel κ E E) :
    (profileKernelZeroProbabilityMeasure K : Measure E) = K.kernel 0 := rfl

/-- Uniform output second moments imply tightness of the zero-fibre laws.

The profile defect is only used to transfer tightness from the mixed output laws;
this result deliberately does not claim that the zero-fibre moments obey the
same numerical bound. -/
theorem profileKernel_zero_isTight_of_bind_uniform_normSecondMoment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [ProperSpace E] [SecondCountableTopology E] [BorelSpace E]
    {κ : ℝ} (K : ℕ → ProfileKernel κ E E) (P : ProbabilityMeasure E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure E) {x : E | ‖x‖ ≤ r})
    (C : ℝ)
    (h2 : ∀ n, probabilityMeasureNormSecondMoment
      (profileKernelBindProbabilityMeasure (K n) P) ≤ ENNReal.ofReal C) :
    IsTightMeasureSet {x : Measure E | ∃ n,
      (profileKernelZeroProbabilityMeasure (K n) : Measure E) = x} := by
  have hOut : IsTightMeasureSet {x : Measure E | ∃ n,
      (P : Measure E).bind (K n).kernel = x} := by
    have ht := norm_secondMoment_tight
      (fun n => profileKernelBindProbabilityMeasure (K n) P) C (by
        simpa [profileKernelBindProbabilityMeasure] using h2)
    simpa [profileKernelBindProbabilityMeasure] using ht
  have hz := profileKernel_zero_isTight_of_bind_isTight K P hκ hκ1 hP hOut
  simpa [profileKernelZeroProbabilityMeasure] using hz

/-- A uniformly bounded mixed-output second moment gives a weakly convergent
subsequence of the zero-fibre profile laws. -/
theorem profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_normSecondMoment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [ProperSpace E] [SecondCountableTopology E] [BorelSpace E]
    {κ : ℝ} (K : ℕ → ProfileKernel κ E E) (P : ProbabilityMeasure E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure E) {x : E | ‖x‖ ≤ r})
    (C : ℝ)
    (h2 : ∀ n, probabilityMeasureNormSecondMoment
      (profileKernelBindProbabilityMeasure (K n) P) ≤ ENNReal.ofReal C) :
    ∃ (u : ℕ → ℕ) (μlim : ProbabilityMeasure E), StrictMono u ∧
      Tendsto
        (fun n => profileKernelZeroProbabilityMeasure (K (u n))) atTop
        (𝓝 μlim) := by
  let μzero : ℕ → ProbabilityMeasure E :=
    fun n => profileKernelZeroProbabilityMeasure (K n)
  have hz : IsTightMeasureSet {x : Measure E | ∃ n,
      (μzero n : Measure E) = x} := by
    simpa [μzero] using
      profileKernel_zero_isTight_of_bind_uniform_normSecondMoment K P hκ hκ1 hP C h2
  have hcompact : IsCompact (closure (Set.range μzero)) := by
    apply isCompact_closure_of_isTightMeasureSet
    have hset : {x : Measure E | ∃ ν ∈ Set.range μzero,
        (ν : Measure E) = x} =
        {x : Measure E | ∃ n, (μzero n : Measure E) = x} := by
      ext x
      constructor
      · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨μzero n, ⟨n, rfl⟩, rfl⟩
    rw [hset]
    exact hz
  obtain ⟨μlim, hμlim, u, hu, hconv⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨u, μlim, hu, ?_⟩
  change Tendsto (μzero ∘ u) atTop (𝓝 μlim)
  exact hconv

/-- ENNReal wrapper for `profileKernel_zero_isTight_of_bind_uniform_normSecondMoment`. -/
theorem profileKernel_zero_isTight_of_bind_uniform_normSecondMoment_ennreal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [ProperSpace E] [SecondCountableTopology E] [BorelSpace E]
    {κ : ℝ} (K : ℕ → ProfileKernel κ E E) (P : ProbabilityMeasure E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure E) {x : E | ‖x‖ ≤ r})
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h2 : ∀ n, probabilityMeasureNormSecondMoment
      (profileKernelBindProbabilityMeasure (K n) P) ≤ C) :
    IsTightMeasureSet {x : Measure E | ∃ n,
      (profileKernelZeroProbabilityMeasure (K n) : Measure E) = x} := by
  apply profileKernel_zero_isTight_of_bind_uniform_normSecondMoment K P hκ hκ1 hP C.toReal
  intro n
  simpa [ENNReal.ofReal_toReal hC] using h2 n

/-- ENNReal wrapper for
`profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_normSecondMoment`. -/
theorem profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_normSecondMoment_ennreal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [ProperSpace E] [SecondCountableTopology E] [BorelSpace E]
    {κ : ℝ} (K : ℕ → ProfileKernel κ E E) (P : ProbabilityMeasure E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure E) {x : E | ‖x‖ ≤ r})
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h2 : ∀ n, probabilityMeasureNormSecondMoment
      (profileKernelBindProbabilityMeasure (K n) P) ≤ C) :
    ∃ (u : ℕ → ℕ) (μlim : ProbabilityMeasure E), StrictMono u ∧
      Tendsto
        (fun n => profileKernelZeroProbabilityMeasure (K (u n))) atTop
        (𝓝 μlim) := by
  apply profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_normSecondMoment K P hκ hκ1 hP C.toReal
  intro n
  simpa [ENNReal.ofReal_toReal hC] using h2 n

/-- Compatibility wrapper for the original real-valued squared-moment API. -/
theorem profileKernel_zero_isTight_of_bind_uniform_secondMoment
    {κ : ℝ} (K : ℕ → ProfileKernel κ ℝ ℝ) (P : ProbabilityMeasure ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure ℝ) {x : ℝ | ‖x‖ ≤ r})
    (C : ℝ)
    (h2 : ∀ n, ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂
      ((P : Measure ℝ).bind (K n).kernel) ≤ ENNReal.ofReal C) :
    IsTightMeasureSet {x : Measure ℝ | ∃ n,
      (profileKernelZeroProbabilityMeasure (K n) : Measure ℝ) = x} := by
  apply profileKernel_zero_isTight_of_bind_uniform_normSecondMoment K P hκ hκ1 hP C
  intro n
  simpa [profileKernelBindProbabilityMeasure, probabilityMeasureNormSecondMoment,
    Real.norm_eq_abs, sq_abs] using h2 n

/-- Compatibility wrapper for the original real-valued subsequence API. -/
theorem profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_secondMoment
    {κ : ℝ} (K : ℕ → ProfileKernel κ ℝ ℝ) (P : ProbabilityMeasure ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure ℝ) {x : ℝ | ‖x‖ ≤ r})
    (C : ℝ)
    (h2 : ∀ n, ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂
      ((P : Measure ℝ).bind (K n).kernel) ≤ ENNReal.ofReal C) :
    ∃ (u : ℕ → ℕ) (μlim : ProbabilityMeasure ℝ), StrictMono u ∧
      Tendsto
        (fun n => profileKernelZeroProbabilityMeasure (K (u n))) atTop
        (𝓝 μlim) := by
  apply profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_normSecondMoment K P hκ hκ1 hP C
  intro n
  simpa [profileKernelBindProbabilityMeasure, probabilityMeasureNormSecondMoment,
    Real.norm_eq_abs, sq_abs] using h2 n

/-- Compatibility wrapper for the original real-valued ENNReal API. -/
theorem profileKernel_zero_isTight_of_bind_uniform_secondMoment_ennreal
    {κ : ℝ} (K : ℕ → ProfileKernel κ ℝ ℝ) (P : ProbabilityMeasure ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure ℝ) {x : ℝ | ‖x‖ ≤ r})
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h2 : ∀ n, ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂
      ((P : Measure ℝ).bind (K n).kernel) ≤ C) :
    IsTightMeasureSet {x : Measure ℝ | ∃ n,
      (profileKernelZeroProbabilityMeasure (K n) : Measure ℝ) = x} := by
  apply profileKernel_zero_isTight_of_bind_uniform_normSecondMoment_ennreal K P hκ hκ1 hP C hC
  intro n
  simpa [profileKernelBindProbabilityMeasure, probabilityMeasureNormSecondMoment,
    Real.norm_eq_abs, sq_abs] using h2 n

/-- Compatibility wrapper for the original real-valued ENNReal subsequence API. -/
theorem profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_secondMoment_ennreal
    {κ : ℝ} (K : ℕ → ProfileKernel κ ℝ ℝ) (P : ProbabilityMeasure ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure ℝ) {x : ℝ | ‖x‖ ≤ r})
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h2 : ∀ n, ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂
      ((P : Measure ℝ).bind (K n).kernel) ≤ C) :
    ∃ (u : ℕ → ℕ) (μlim : ProbabilityMeasure ℝ), StrictMono u ∧
      Tendsto
        (fun n => profileKernelZeroProbabilityMeasure (K (u n))) atTop
        (𝓝 μlim) := by
  apply profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_normSecondMoment_ennreal K P hκ hκ1 hP C hC
  intro n
  simpa [profileKernelBindProbabilityMeasure, probabilityMeasureNormSecondMoment,
    Real.norm_eq_abs, sq_abs] using h2 n

end FormalDP
