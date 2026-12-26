import FormalDP.Probability.TotalVariationCompleteness
import FormalDP.PrivateStatistics.ProfileRisk
import FormalDP.Probability.TotalVariation
import FormalDP.Privacy.ProfileFromLaws

/-!
# Profile-kernel limits

This module gives the reusable kernel-level limit bridge for the DP profile
problem.  A sequence of profile kernels may have varying profile parameters;
pointwise event-TV convergence of the kernels and ordinary convergence of the
parameters are enough to pass the profile inequality to a supplied limiting
Markov kernel.  The limiting kernel remains an explicit input: this theorem
is a closure result, not a projective-limit existence theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Interval

namespace FormalDP

variable {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
  [PseudoMetricSpace E]

/-! ### Continuity in the profile parameter -/

/-- The integral profile is continuous in its profile parameter at every fixed
right endpoint.  This endpoint continuity is needed when profile kernels with
varying `κ` are passed to a limit. -/
theorem dpProfilePhi_continuous_kappa (d : ℝ) :
    Continuous (fun κ : ℝ => dpProfilePhi κ d) := by
  let f : ℝ → ℝ → ℝ := fun κ s => Real.exp (κ * s)
  have hf : Continuous f.uncurry := by
    dsimp [f]
    fun_prop
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (f := f) (a₀ := (0 : ℝ)) hf
    (continuous_const : Continuous (fun _ : ℝ => d))
  simpa [dpProfilePhi, f] using h

/-- The integral profile is jointly continuous in its parameter and distance. -/
theorem dpProfilePhi_continuous_pair :
    Continuous (fun p : ℝ × ℝ => dpProfilePhi p.1 p.2) := by
  let f : (ℝ × ℝ) → ℝ → ℝ := fun p s => Real.exp (p.1 * s)
  have hf : Continuous f.uncurry := by
    dsimp [f]
    fun_prop
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (f := f) (a₀ := (0 : ℝ)) hf continuous_snd
  simpa [dpProfilePhi, f] using h

/-- The profile defect is continuous in `κ` at every fixed distance. -/
theorem dpProfileDelta_continuous_kappa (d : ℝ) :
    Continuous (fun κ : ℝ => dpProfileDelta κ d) := by
  change Continuous (fun κ : ℝ => (1 - κ) * dpProfilePhi κ d)
  exact (continuous_const.sub continuous_id).mul (dpProfilePhi_continuous_kappa d)

/-- The profile defect is jointly continuous in its parameter and distance. -/
theorem dpProfileDelta_continuous_pair :
    Continuous (fun p : ℝ × ℝ => dpProfileDelta p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ => (1 - p.1) * dpProfilePhi p.1 p.2)
  exact (continuous_const.sub continuous_fst).mul dpProfilePhi_continuous_pair

/-- The multiplicative profile factor is continuous in its profile parameter. -/
theorem profileFactor_continuous_kappa (d : ℝ) :
    Continuous (fun κ : ℝ => profileFactor κ d) := by
  change Continuous (fun κ : ℝ => ENNReal.ofReal (Real.exp (κ * d)))
  have hmul : Continuous (fun κ : ℝ => κ * d) :=
    continuous_id.mul continuous_const
  exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hmul)

/-- The multiplicative profile factor is jointly continuous in its parameter
and distance. -/
theorem profileFactor_continuous_pair :
    Continuous (fun p : ℝ × ℝ => profileFactor p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (p.1 * p.2)))
  have hmul : Continuous (fun p : ℝ × ℝ => p.1 * p.2) :=
    continuous_fst.mul continuous_snd
  exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hmul)

/-- The additive profile defect is continuous in its profile parameter. -/
theorem profileDefect_continuous_kappa (d : ℝ) :
    Continuous (fun κ : ℝ => profileDefect κ d) := by
  change Continuous (fun κ : ℝ => ENNReal.ofReal (dpProfileDelta κ d))
  exact ENNReal.continuous_ofReal.comp (dpProfileDelta_continuous_kappa d)

/-- The additive profile defect is jointly continuous in its parameter and
distance. -/
theorem profileDefect_continuous_pair :
    Continuous (fun p : ℝ × ℝ => profileDefect p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ => ENNReal.ofReal (dpProfileDelta p.1 p.2))
  exact ENNReal.continuous_ofReal.comp dpProfileDelta_continuous_pair

/-- The capped profile-TV modulus is continuous in its profile parameter. -/
theorem dpProfileOmega_continuous_kappa (d : ℝ) :
    Continuous (fun κ : ℝ => dpProfileOmega κ d) := by
  simpa [dpProfileOmega] using
    continuous_const.min (dpProfilePhi_continuous_kappa d)

/-- The capped profile-TV modulus is jointly continuous in parameter and
distance.  This is the numerical limit interface used when both the profile
share and the input displacement vary with the sample size. -/
theorem dpProfileOmega_continuous_pair :
    Continuous (fun p : ℝ × ℝ => dpProfileOmega p.1 p.2) := by
  simpa [dpProfileOmega] using
    continuous_const.min dpProfilePhi_continuous_pair

/-- A varying profile parameter and displacement give the corresponding
ENNReal modulus limit.  The result is total and therefore also covers the
zero-distance endpoint without dividing by the displacement. -/
theorem dpProfileOmega_tendsto_of_tendsto
    {κ d : ℕ → ℝ} {κ_lim d_lim : ℝ}
    (hκ : Tendsto κ atTop (𝓝 κ_lim))
    (hd : Tendsto d atTop (𝓝 d_lim)) :
    Tendsto
      (fun n => ENNReal.ofReal (dpProfileOmega (κ n) (d n))) atTop
      (𝓝 (ENNReal.ofReal (dpProfileOmega κ_lim d_lim))) := by
  have hpair : Tendsto (fun n => (κ n, d n)) atTop
      (𝓝 (κ_lim, d_lim)) := hκ.prodMk_nhds hd
  simpa only [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto
    (dpProfileOmega κ_lim d_lim)).comp
    ((dpProfileOmega_continuous_pair.tendsto (κ_lim, d_lim)).comp hpair)

/-- In particular, the profile-TV modulus vanishes when the input distance
vanishes, even if the profile parameter varies along a convergent sequence. -/
theorem dpProfileOmega_tendsto_zero_of_tendsto
    {κ d : ℕ → ℝ} {κ_lim : ℝ}
    (hκ : Tendsto κ atTop (𝓝 κ_lim))
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto
      (fun n => ENNReal.ofReal (dpProfileOmega (κ n) (d n))) atTop
      (𝓝 0) := by
  simpa [dpProfileOmega, dpProfilePhi_zero] using
    (dpProfileOmega_tendsto_of_tendsto hκ hd)

/-! ### Closure under event-TV kernel limits -/

/-- A sequence of profile kernels with convergent parameters is closed under
pointwise output-law convergence in event total variation.

The limiting Markov kernel is supplied explicitly.  Consequently the result
keeps the measurable-kernel and tightness obligations visible at the call
site; it does not construct a kernel from a projective family or from a weak
limit alone. -/
noncomputable def ProfileKernel.limit_of_probabilityTV_tendsto
    {κ : ℕ → ℝ} {κ_lim : ℝ}
    (K : ∀ n, ProfileKernel (κ n) E Z)
    (K_lim : Kernel E Z)
    (hmarkov_lim : IsMarkovKernel K_lim)
    (hκ : Tendsto κ atTop (𝓝 κ_lim))
    (hKlim : ∀ x : E,
      Tendsto (fun n => probabilityTV ((K n).kernel x) (K_lim x)) atTop
        (𝓝 0)) :
    ProfileKernel κ_lim E Z := by
  letI : IsMarkovKernel K_lim := hmarkov_lim
  refine
    { kernel := K_lim
      markov := hmarkov_lim
      profile := ?_ }
  intro x y A hA
  have hc : Tendsto
      (fun n => profileFactor (κ n) (dist x y)) atTop
      (𝓝 (profileFactor κ_lim (dist x y))) := by
    exact (profileFactor_continuous_kappa (dist x y)).tendsto κ_lim |>.comp hκ
  have hb : Tendsto
      (fun n => profileDefect (κ n) (dist x y)) atTop
      (𝓝 (profileDefect κ_lim (dist x y))) := by
    exact (profileDefect_continuous_kappa (dist x y)).tendsto κ_lim |>.comp hκ
  exact (measure_affine_le_of_probabilityTV_tendsto
    (P := fun n => (K n).kernel y) (Q := fun n => (K n).kernel x)
    (P_lim := K_lim y) (Q_lim := K_lim x)
    (c := fun n => profileFactor (κ n) (dist x y))
    (b := fun n => profileDefect (κ n) (dist x y))
    (c_lim := profileFactor κ_lim (dist x y))
    (b_lim := profileDefect κ_lim (dist x y)) (hKlim y) (hKlim x) hc hb
    ENNReal.ofReal_ne_top (fun n B hB => (K n).profile x y B hB)) A hA

set_option maxHeartbeats 1000000 in
/-- The event-wise profile inequality also passes to moving input points.  This
is the form used when a finite partition or count state changes with the
sample-size index. -/
theorem ProfileKernel.event_affine_le_limit_of_probabilityTV_tendsto
    {κ : ℕ → ℝ} {κ_lim : ℝ}
    (K : ∀ n, ProfileKernel (κ n) E Z)
    (K_lim : Kernel E Z) (hmarkov_lim : IsMarkovKernel K_lim)
    (hκ : Tendsto κ atTop (𝓝 κ_lim))
    (x y : ℕ → E) (x_lim y_lim : E)
    (hx : Tendsto x atTop (𝓝 x_lim))
    (hy : Tendsto y atTop (𝓝 y_lim))
    (hTVx : Tendsto
      (fun n => probabilityTV ((K n).kernel (x n)) (K_lim x_lim)) atTop
        (𝓝 0))
    (hTVy : Tendsto
      (fun n => probabilityTV ((K n).kernel (y n)) (K_lim y_lim)) atTop
        (𝓝 0)) :
    ∀ A : Set Z, MeasurableSet A →
      K_lim x_lim A ≤
        profileFactor κ_lim (dist x_lim y_lim) * K_lim y_lim A +
          profileDefect κ_lim (dist x_lim y_lim) := by
  letI : IsMarkovKernel K_lim := hmarkov_lim
  have hxy : Tendsto (fun n => (x n, y n)) atTop
      (𝓝 (x_lim, y_lim)) := hx.prodMk_nhds hy
  have hdist : Tendsto (fun n => dist (x n) (y n)) atTop
      (𝓝 (dist x_lim y_lim)) := by
    exact (continuous_dist.tendsto (x_lim, y_lim)).comp hxy
  have hparam : Tendsto (fun n => (κ n, dist (x n) (y n))) atTop
      (𝓝 (κ_lim, dist x_lim y_lim)) := hκ.prodMk_nhds hdist
  have hc : Tendsto
      (fun n => profileFactor (κ n) (dist (x n) (y n))) atTop
      (𝓝 (profileFactor κ_lim (dist x_lim y_lim))) := by
    simpa only [Function.comp_def] using (profileFactor_continuous_pair.tendsto
      (κ_lim, dist x_lim y_lim)).comp hparam
  have hb : Tendsto
      (fun n => profileDefect (κ n) (dist (x n) (y n))) atTop
      (𝓝 (profileDefect κ_lim (dist x_lim y_lim))) := by
    have hcont : Continuous (fun p : ℝ × ℝ => profileDefect p.1 p.2) :=
      profileDefect_continuous_pair
    simpa only [Function.comp_def] using (hcont.tendsto (κ_lim, dist x_lim y_lim)).comp hparam
  intro A hA
  exact (measure_affine_le_of_probabilityTV_tendsto
    (P := fun n => (K n).kernel (y n))
    (Q := fun n => (K n).kernel (x n))
    (P_lim := K_lim y_lim) (Q_lim := K_lim x_lim)
    (c := fun n => profileFactor (κ n) (dist (x n) (y n)))
    (b := fun n => profileDefect (κ n) (dist (x n) (y n)))
    (c_lim := profileFactor κ_lim (dist x_lim y_lim))
    (b_lim := profileDefect κ_lim (dist x_lim y_lim))
    hTVy hTVx hc hb ENNReal.ofReal_ne_top
    (fun n B hB => (K n).profile (x n) (y n) B hB)) A hA


/-! ### Dense-input extension interface -/

/-- Convergence to a probability law in event-TV implies the explicit Cauchy
condition needed by a dense-input extension. -/
theorem probabilityTVCauchy_of_tendsto
    {Z : Type*} [MeasurableSpace Z]
    {μ : ℕ → ProbabilityMeasure Z} {μ_lim : ProbabilityMeasure Z}
    (hlim : Tendsto
      (fun n => probabilityTV (μ n : Measure Z) (μ_lim : Measure Z)) atTop
      (𝓝 0)) :
    probabilityTVCauchy μ := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  have hev : ∀ᶠ n in atTop,
      probabilityTV (μ n : Measure Z) (μ_lim : Measure Z) <
        ENNReal.ofReal (ε / 2) := by
    have hnhds : Set.Iio (ENNReal.ofReal (ε / 2)) ∈ (𝓝 (0 : ℝ≥0∞)) := by
      exact Iio_mem_nhds (by rw [ENNReal.ofReal_pos]; exact hhalf)
    rw [tendsto_def] at hlim
    exact hlim _ hnhds
  filter_upwards [hev] with n hn
  filter_upwards [hev] with m hm
  have htri := probabilityTV_triangle (μ n : Measure Z) (μ_lim : Measure Z)
      (μ m : Measure Z)
  have hrev : probabilityTV (μ_lim : Measure Z) (μ m : Measure Z) =
      probabilityTV (μ m : Measure Z) (μ_lim : Measure Z) :=
    probabilityTV_symm _ _
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) =
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hrev] at htri
  calc
    probabilityTV (μ n : Measure Z) (μ m : Measure Z) ≤
        probabilityTV (μ n : Measure Z) (μ_lim : Measure Z) +
          probabilityTV (μ m : Measure Z) (μ_lim : Measure Z) := htri
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      ENNReal.add_lt_add hn hm
    _ = ENNReal.ofReal ε := hsum

/-! ### Uniqueness of total-variation limits -/

/-- Two probability-law limits in event total variation are equal.  This is
the uniqueness half of the TV completion interface: existence of a limit law
is deliberately left to the caller, while this result prevents two supplied
extensions from choosing different laws for the same dense approximants. -/
theorem probabilityMeasure_eq_of_probabilityTV_tendsto
    {Z : Type*} [MeasurableSpace Z]
    {μ : ℕ → ProbabilityMeasure Z} {μ₁ μ₂ : ProbabilityMeasure Z}
    (h₁ : Tendsto
      (fun n => probabilityTV (μ n : Measure Z) (μ₁ : Measure Z)) atTop
      (𝓝 0))
    (h₂ : Tendsto
      (fun n => probabilityTV (μ n : Measure Z) (μ₂ : Measure Z)) atTop
      (𝓝 0)) :
    μ₁ = μ₂ := by
  have h₁' : Tendsto
      (fun n => probabilityTV (μ₁ : Measure Z) (μ n : Measure Z)) atTop
      (𝓝 0) := by
    apply h₁.congr'
    filter_upwards [] with n
    exact probabilityTV_symm _ _
  have htv : Tendsto
      (fun _ : ℕ => probabilityTV (μ₁ : Measure Z) (μ₂ : Measure Z)) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using h₁'.add h₂) (fun _ => bot_le) ?_
    intro n
    exact probabilityTV_triangle _ _ _
  have htv_zero : probabilityTV (μ₁ : Measure Z) (μ₂ : Measure Z) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => probabilityTV (μ₁ : Measure Z) (μ₂ : Measure Z))
        atTop (𝓝 (probabilityTV (μ₁ : Measure Z) (μ₂ : Measure Z)))) htv
  apply Subtype.ext
  apply Measure.ext
  intro A hA
  have hA_tv : ENNReal.ofReal (abs
      ((μ₁ : Measure Z).real A - (μ₂ : Measure Z).real A)) = 0 := by
    have h := probabilityTV_event_le (μ₁ : Measure Z) (μ₂ : Measure Z) A hA
    rw [htv_zero] at h
    exact le_zero_iff.mp h
  have hA_abs : abs
      ((μ₁ : Measure Z).real A - (μ₂ : Measure Z).real A) = 0 := by
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hA_tv) (abs_nonneg _)
  have hA_real : (μ₁ : Measure Z).real A = (μ₂ : Measure Z).real A := by
    exact sub_eq_zero.mp (abs_eq_zero.mp hA_abs)
  calc
    (μ₁ : Measure Z) A = ENNReal.ofReal ((μ₁ : Measure Z).real A) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal ((μ₂ : Measure Z).real A) := congrArg ENNReal.ofReal hA_real
    _ = (μ₂ : Measure Z) A := ofReal_measureReal (measure_ne_top _ _)

/-- Dense profile-law data together with an explicitly supplied measurable
Markov-kernel extension.  The `limitLaw` and `kernel_eq_limitLaw` fields make
clear which probability law is being used at each completed input; the
kernel field carries the measurable extension itself.  No projective-limit
or output-law completeness theorem is hidden in this interface. -/
structure DenseProfileKernelExtension
    {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    [PseudoMetricSpace E] (κ : ℝ) (D : Set E) where
  dense : Dense D
  law : D → ProbabilityMeasure Z
  profile : ∀ x y : D, ∀ A : Set Z, MeasurableSet A →
    (law x : Measure Z) A ≤
      profileFactor κ (dist (x : E) (y : E)) * (law y : Measure Z) A +
        profileDefect κ (dist (x : E) (y : E))
  kernel : Kernel E Z
  markov : IsMarkovKernel kernel
  limitLaw : E → ProbabilityMeasure Z
  kernel_eq_limitLaw : ∀ x : E, kernel x = (limitLaw x : Measure Z)
  approximant : E → ℕ → D
  approximant_tendsto : ∀ x : E,
    Tendsto (fun n => (approximant x n : E)) atTop (𝓝 x)
  limit_tendsto : ∀ x : E,
    Tendsto
      (fun n => probabilityTV (law (approximant x n))
        (limitLaw x : Measure Z)) atTop (𝓝 0)
  dense_kernel : ∀ d : D, kernel d = (law d : Measure Z)

namespace DenseProfileKernelExtension

variable {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
  [PseudoMetricSpace E] {κ : ℝ} {D : Set E}

instance (H : DenseProfileKernelExtension (E := E) (Z := Z) κ D) : IsMarkovKernel H.kernel := H.markov

/-- The supplied pointwise TV limits are Cauchy, with no separate completeness
claim. -/
theorem approximant_probabilityTVCauchy
    (H : DenseProfileKernelExtension (E := E) (Z := Z) κ D) (x : E) :
    probabilityTVCauchy (fun n => H.law (H.approximant x n)) := by
  exact probabilityTVCauchy_of_tendsto (H.limit_tendsto x)

/-! ### Risk closure along dense approximants -/

/-- A bounded measurable loss evaluated under the dense laws converges to its
supplied limiting-law risk.  The output law and its event-TV convergence are
explicit fields of the extension, so this result does not infer a law from a
weak limit or construct a projective kernel. -/
theorem approximant_bounded_lintegral_toReal_tendsto
    (H : DenseProfileKernelExtension (E := E) (Z := Z) κ D) (x : E)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    Tendsto
      (fun n => (∫⁻ z, loss z ∂H.law (H.approximant x n)).toReal) atTop
      (𝓝 ((∫⁻ z, loss z ∂H.limitLaw x).toReal)) := by
  exact bounded_lintegral_toReal_tendsto_of_probabilityTV
    (P := fun n => (H.law (H.approximant x n) : Measure Z))
    (P_lim := (H.limitLaw x : Measure Z)) loss hloss B hB (H.limit_tendsto x)

set_option maxHeartbeats 1000000 in
/-- The supplied limiting laws satisfy the profile inequality event by event.
This is the direct closure interface for dense profile data: the finite
approximant profile inequalities, output-law probability-TV convergence, and
continuity of the profile coefficients are the only ingredients. -/
theorem limitLaw_event_affine_le
    (H : DenseProfileKernelExtension (E := E) (Z := Z) κ D)
    (x y : E) (A : Set Z) (hA : MeasurableSet A) :
    (H.limitLaw x : Measure Z) A ≤
      profileFactor κ (dist x y) * (H.limitLaw y : Measure Z) A +
        profileDefect κ (dist x y) := by
  have hxy : Tendsto
      (fun n => ((H.approximant x n : E), (H.approximant y n : E))) atTop
      (𝓝 (x, y)) :=
    (H.approximant_tendsto x).prodMk_nhds (H.approximant_tendsto y)
  have hdist : Tendsto
      (fun n => dist (H.approximant x n : E) (H.approximant y n : E)) atTop
      (𝓝 (dist x y)) := by
    exact (continuous_dist.tendsto (x, y)).comp hxy
  have hparam : Tendsto
      (fun n => (κ, dist (H.approximant x n : E) (H.approximant y n : E))) atTop
      (𝓝 (κ, dist x y)) :=
    tendsto_const_nhds.prodMk_nhds hdist
  have hc : Tendsto
      (fun n => profileFactor κ
        (dist (H.approximant x n : E) (H.approximant y n : E))) atTop
      (𝓝 (profileFactor κ (dist x y))) := by
    simpa only [Function.comp_def] using (profileFactor_continuous_pair.tendsto (κ, dist x y)).comp hparam
  have hb : Tendsto
      (fun n => profileDefect κ
        (dist (H.approximant x n : E) (H.approximant y n : E))) atTop
      (𝓝 (profileDefect κ (dist x y))) := by
    simpa only [Function.comp_def] using (profileDefect_continuous_pair.tendsto (κ, dist x y)).comp hparam
  exact (measure_affine_le_of_probabilityTV_tendsto
    (P := fun n => (H.law (H.approximant y n) : Measure Z))
    (Q := fun n => (H.law (H.approximant x n) : Measure Z))
    (P_lim := (H.limitLaw y : Measure Z))
    (Q_lim := (H.limitLaw x : Measure Z))
    (c := fun n => profileFactor κ
      (dist (H.approximant x n : E) (H.approximant y n : E)))
    (b := fun n => profileDefect κ
      (dist (H.approximant x n : E) (H.approximant y n : E)))
    (c_lim := profileFactor κ (dist x y))
    (b_lim := profileDefect κ (dist x y))
    (hP := H.limit_tendsto y) (hQ := H.limit_tendsto x) hc hb
    ENNReal.ofReal_ne_top (by
      intro n B hB
      exact H.profile (H.approximant x n) (H.approximant y n) B hB) A hA)

/-! ### Dense-law TV closure -/

/-- The dense profile laws themselves have the profile-TV modulus.  This is
the law-level closure statement used before a full kernel has been chosen:
it shows that the output law assigned to two dense inputs is controlled by
the same capped modulus as the eventual kernel. -/
theorem probabilityTV_law_le_profileOmega
    (H : DenseProfileKernelExtension (E := E) (Z := Z) κ D)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x y : D) :
    probabilityTV (H.law x : Measure Z) (H.law y : Measure Z) ≤
      ENNReal.ofReal (dpProfileOmega κ (dist (x : E) (y : E))) := by
  exact profileLaws_probabilityTV_le H.law hκ hκ1 H.profile x y

/-- Any two dense approximating sequences for the same completed input have
asymptotically identical output laws.  This makes the dense extension
independent of the choice of approximating sequence, before invoking the
supplied measurable kernel or its limiting-law field. -/
theorem probabilityTV_law_tendsto_zero_of_dense_sequences
    (H : DenseProfileKernelExtension (E := E) (Z := Z) κ D)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (u v : ℕ → D) (x : E)
    (hu : Tendsto (fun n => (u n : E)) atTop (𝓝 x))
    (hv : Tendsto (fun n => (v n : E)) atTop (𝓝 x)) :
    Tendsto
      (fun n => probabilityTV (H.law (u n) : Measure Z)
        (H.law (v n) : Measure Z)) atTop (𝓝 0) := by
  have hpair : Tendsto
      (fun n => ((u n : E), (v n : E))) atTop (𝓝 (x, x)) :=
    hu.prodMk_nhds hv
  have hdist : Tendsto
      (fun n => dist (u n : E) (v n : E)) atTop (𝓝 0) := by
    have hdist' := (continuous_dist.tendsto (x, x)).comp hpair
    simpa [Function.comp_def] using hdist'
  have hΩreal : Tendsto
      (fun n => dpProfileOmega κ (dist (u n : E) (v n : E))) atTop
        (𝓝 0) := by
    simpa [Function.comp_def, dpProfileOmega, dpProfilePhi_zero] using
      ((dpProfileOmega_continuous κ).tendsto 0).comp hdist
  have hΩ : Tendsto
      (fun n => ENNReal.ofReal
        (dpProfileOmega κ (dist (u n : E) (v n : E)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hΩreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hΩ (fun _ => bot_le)
    (fun n => H.probabilityTV_law_le_profileOmega hκ hκ1 (u n) (v n))

set_option maxHeartbeats 1000000 in
/-- The dense profile family closes to the supplied measurable kernel. -/
noncomputable def toProfileKernel
    (H : DenseProfileKernelExtension (E := E) (Z := Z) κ D) : ProfileKernel κ E Z := by
  letI : IsMarkovKernel H.kernel := H.markov
  refine
    { kernel := H.kernel
      markov := H.markov
      profile := ?_ }
  intro x y A hA
  rw [H.kernel_eq_limitLaw x, H.kernel_eq_limitLaw y]
  exact H.limitLaw_event_affine_le x y A hA

/-- A prior carried by the dense input subtype can be evaluated through the
dense laws exactly.  This is the supplied-family risk bridge used before any
Bayes or minimax passage: the extension kernel is evaluated only on dense
points, and the equality uses `dense_kernel` rather than inferring a law from
a weak limit. -/
theorem profileRisk_toProfileKernel_map_subtype_eq
    (H : DenseProfileKernelExtension (E := E) (Z := Z) κ D)
    (π : Measure D) (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    profileRisk H.toProfileKernel
        (π.map (fun d : D => (d : E))) loss =
      ∫⁻ d, ∫⁻ z, loss z ∂H.law d ∂π := by
  have hinner : Measurable
      (fun x : E => ∫⁻ z, loss z ∂H.toProfileKernel.kernel x) :=
    Measurable.lintegral_kernel (κ := H.toProfileKernel.kernel) hloss
  unfold profileRisk
  rw [MeasureTheory.lintegral_map' hinner.aemeasurable
    measurable_subtypeVal.aemeasurable]
  apply lintegral_congr
  intro d
  change (∫⁻ z, loss z ∂H.kernel (d : E)) =
    ∫⁻ z, loss z ∂H.law d
  rw [H.dense_kernel d]

/-- A dense profile extension is uniquely determined by its dense laws, under
the manuscript range `0 ≤ κ ≤ 1`. -/
theorem kernel_eq_of_law_eq
    (H₁ H₂ : DenseProfileKernelExtension (E := E) (Z := Z) κ D)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hLaw : ∀ d : D, H₁.law d = H₂.law d) :
    H₁.kernel = H₂.kernel := by
  have hK := ProfileKernel.eq_of_eq_on_dense
    H₁.toProfileKernel H₂.toProfileKernel hκ hκ1 H₁.dense (by
    intro d hd
    calc
      H₁.kernel d = (H₁.law ⟨d, hd⟩ : Measure Z) := H₁.dense_kernel ⟨d, hd⟩
      _ = (H₂.law ⟨d, hd⟩ : Measure Z) := congrArg (fun μ : ProbabilityMeasure Z =>
        (μ : Measure Z)) (hLaw ⟨d, hd⟩)
      _ = H₂.kernel d := (H₂.dense_kernel ⟨d, hd⟩).symm)
  change H₁.kernel = H₂.kernel at hK
  exact hK

/-- The closed kernel inherits the eventwise continuity and, on a Borel input
space, the measurable event-evaluation certificates. -/
theorem continuous_event
    (H : DenseProfileKernelExtension (E := E) (Z := Z) κ D) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : Set Z) (hA : MeasurableSet A) :
    Continuous (fun x : E => H.kernel x A) := by
  change Continuous (fun x : E => H.toProfileKernel.kernel x A)
  exact H.toProfileKernel.continuous_event hκ hκ1 A hA

theorem measurable_event_of_borel
    [BorelSpace E] (H : DenseProfileKernelExtension (E := E) (Z := Z) κ D)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (A : Set Z) (hA : MeasurableSet A) :
    Measurable (fun x : E => H.kernel x A) := by
  change Measurable (fun x : E => H.toProfileKernel.kernel x A)
  exact H.toProfileKernel.measurable_event_of_borel hκ hκ1 A hA

end DenseProfileKernelExtension

end FormalDP
end
