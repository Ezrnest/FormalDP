import FormalDP.PrivateStatistics.ApproximateDPTV
import FormalDP.Privacy.ProfileTV

/-!
# Sequence limits for finite mixed-product DP bounds

This file isolates the measure-level limit step needed when the one-record
input laws and the sample size both vary.  The finite record-contraction
theorem supplies the event inequality at each index; the hypotheses below
separately supply convergence of the two output laws and of the numerical
factor and defect.  Keeping these interfaces separate prevents a weak or
output-law limit from being mistaken for the numerical profile limit.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FormalDP

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### Kernel closure under total variation -/

/-- Event-wise approximate DP is closed under per-input total-variation
convergence of a sequence of Markov kernels.  This is the direct TV version
of `IsApproxDPKernel.limit_of_tendsto`: unlike weak convergence, TV controls
every measurable output event and therefore needs no output topology or
regularity assumption. -/
theorem IsApproxDPKernel.limit_of_probabilityTV_tendsto
    {D Z : Type*} [MeasurableSpace D] [MeasurableSpace Z]
    (K : ℕ → Kernel D Z) (K_lim : Kernel D Z)
    (hmarkov : ∀ n : ℕ, IsMarkovKernel (K n))
    (hmarkov_lim : IsMarkovKernel K_lim)
    {R : D → D → Prop} {ε δ : ℕ → ℝ} {ε_lim δ_lim : ℝ}
    (hK : ∀ n, IsApproxDPKernel (K n) R (ε n) (δ n))
    (hKlim : ∀ x : D,
      Tendsto (fun n => probabilityTV (K n x) (K_lim x)) atTop (𝓝 0))
    (hε : Tendsto (fun n => approxDPFactor (ε n)) atTop
      (𝓝 (approxDPFactor ε_lim)))
    (hδ : Tendsto (fun n => approxDPDefect (δ n)) atTop
      (𝓝 (approxDPDefect δ_lim))) :
    IsApproxDPKernel K_lim R ε_lim δ_lim := by
  apply IsApproxDPKernel.limit_of_tendsto K K_lim hmarkov hmarkov_lim hK
  · intro x A hA
    exact measure_tendsto_of_probabilityTV_tendsto
      (fun n => K n x) (K_lim x) (hKlim x) A hA
  · exact hε
  · exact hδ

/-! ### Moving inputs for a varying profile-kernel sequence -/

/-- A varying profile-kernel sequence is continuous along a moving input
sequence once its profile parameters stay in the paper range.  The only
kernel-limit information used here is the displayed TV convergence at the
fixed input `x_lim`; the profile modulus controls the additional movement of
the input.  This is an adapter for later finite-sample limits, not a kernel
construction theorem. -/
theorem ProfileKernel.probabilityTV_tendsto_zero_of_varying_kernel_moving_input
    {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    [PseudoMetricSpace E]
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) E Z)
    (K_lim : ProfileKernel κ₀ E Z)
    (hκ : ∀ n, 0 ≤ κ n) (hκ1 : ∀ n, κ n ≤ 1)
    (x : ℕ → E) (x_lim : E)
    (hx : Tendsto x atTop (𝓝 x_lim))
    (hfixed : Tendsto
      (fun n => probabilityTV ((K n).kernel x_lim) (K_lim.kernel x_lim)) atTop
      (𝓝 0)) :
    Tendsto
      (fun n => probabilityTV ((K n).kernel (x n)) (K_lim.kernel x_lim)) atTop
      (𝓝 0) := by
  have hdist : Tendsto (fun n => dist (x n) x_lim) atTop (𝓝 0) := by
    have hpair : Tendsto (fun n => (x n, x_lim)) atTop
        (𝓝 (x_lim, x_lim)) := hx.prodMk_nhds tendsto_const_nhds
    simpa [Function.comp_def] using
      (continuous_dist.tendsto (x_lim, x_lim)).comp hpair
  have hdist_lt_one : ∀ᶠ n in atTop, dist (x n) x_lim < 1 :=
    (tendsto_order.1 hdist).2 1 (by norm_num)
  have hΩreal : Tendsto
      (fun n => dpProfileOmega (κ n) (dist (x n) x_lim)) atTop (𝓝 0) := by
    have hnonneg : ∀ᶠ n in atTop,
        0 ≤ dpProfileOmega (κ n) (dist (x n) x_lim) := by
      filter_upwards [] with n
      exact dpProfileOmega_nonneg (hκ n) dist_nonneg
    have hupper : ∀ᶠ n in atTop,
        dpProfileOmega (κ n) (dist (x n) x_lim) ≤
          dist (x n) x_lim * Real.exp 1 := by
      filter_upwards [hdist_lt_one] with n hn
      have hlocal := dpProfileOmega_le_linear (hκ n) (by norm_num : (0 : ℝ) ≤ 1)
        dist_nonneg hn.le
      have hexp : Real.exp (κ n * 1) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        simpa using hκ1 n
      calc
        dpProfileOmega (κ n) (dist (x n) x_lim) ≤
            dist (x n) x_lim * Real.exp (κ n * 1) := hlocal
        _ ≤ dist (x n) x_lim * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hexp dist_nonneg
    have hlinear : Tendsto
        (fun n => dist (x n) x_lim * Real.exp 1) atTop (𝓝 (0 : ℝ)) := by
      convert hdist.mul_const (Real.exp 1) using 1
      simp
    exact squeeze_zero' hnonneg hupper hlinear
  have hΩ : Tendsto
      (fun n => ENNReal.ofReal
        (dpProfileOmega (κ n) (dist (x n) x_lim))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hΩreal
  have hmove : Tendsto
      (fun n => probabilityTV ((K n).kernel (x n)) ((K n).kernel x_lim)) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n => probabilityTV ((K n).kernel (x n)) ((K n).kernel x_lim))
      tendsto_const_nhds hΩ ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact (K n).probabilityTV_le_profileOmega (hκ n) (hκ1 n)
        (x n) x_lim
  have hsum : Tendsto
      (fun n => probabilityTV ((K n).kernel (x n)) ((K n).kernel x_lim) +
        probabilityTV ((K n).kernel x_lim) (K_lim.kernel x_lim)) atTop
      (𝓝 0) := by
    simpa only [zero_add] using hmove.add hfixed
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun n => probabilityTV ((K n).kernel (x n)) (K_lim.kernel x_lim))
    tendsto_const_nhds hsum ?_ ?_
  · intro n
    exact bot_le
  · intro n
    exact probabilityTV_triangle _ _ _

/-! ### Moving input-law bridge -/

/-- The finite record-contraction inequality is closed under simultaneous
limits of the one-record laws, sample-size-indexed mechanisms, and numerical
factor/defect sequences.

The assumptions `hP` and `hQ` are total-variation convergence of the two
mixed product output laws.  They are intentionally explicit: weak convergence
of the underlying one-record laws alone does not imply this conclusion. -/
theorem mixedIID_record_contraction_limit_of_tendsto
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ : ℕ → ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (μ_lim ν_lim : Measure Z)
    [IsProbabilityMeasure μ_lim] [IsProbabilityMeasure ν_lim]
    (hμ : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n) μ_lim)
      atTop (𝓝 0))
    (hν : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n) ν_lim)
      atTop (𝓝 0))
    {c_lim b_lim : ℝ≥0∞}
    (hc : Tendsto
      (fun n => recordContractionFactor (ε n)
        (probabilityTV (P n) (Q n)).toReal ^ n)
      atTop (𝓝 c_lim))
    (hb : Tendsto
      (fun n => recordContractionDefect (ε n) (δ n)
        (probabilityTV (P n) (Q n)).toReal n)
      atTop (𝓝 b_lim))
    (hcoef : c_lim ≠ ∞) :
    ∀ A : Set Z, MeasurableSet A →
      μ_lim A ≤ c_lim * ν_lim A + b_lim := by
  letI : ∀ n, IsProbabilityMeasure
      ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n) := by
    intro n
    infer_instance
  letI : ∀ n, IsProbabilityMeasure
      ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n) := by
    intro n
    infer_instance
  apply measure_affine_le_of_probabilityTV_tendsto
    (P := fun n => (M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
    (Q := fun n => (M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
    (P_lim := ν_lim) (Q_lim := μ_lim)
    (c := fun n => recordContractionFactor (ε n)
      (probabilityTV (P n) (Q n)).toReal ^ n)
    (b := fun n => recordContractionDefect (ε n) (δ n)
      (probabilityTV (P n) (Q n)).toReal n)
    (c_lim := c_lim) (b_lim := b_lim)
    (hP := hν) (hQ := hμ) hc hb hcoef
  intro n A hA
  exact mixedIID_record_event_le (P n) (Q n) (M n)
    (hM n) (hε n) (hδ n) A hA

end FormalDP
