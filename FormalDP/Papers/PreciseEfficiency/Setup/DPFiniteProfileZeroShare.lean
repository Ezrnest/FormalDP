import FormalDP.Papers.PreciseEfficiency.Setup.DPFiniteProfileLimit

/-!
# Papers / PreciseEfficiency / Setup / DPFiniteProfileZeroShare

The zero-share endpoint of the moving finite-profile bridge.  The finite
record-contraction limit is consumed after both output laws have been coupled
in total variation to one fixed `κ = 0` profile kernel at converging inputs.
All count, weak-limit, and kernel-construction obligations remain explicit.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FormalDP

/-! ### Moving-input event bridge at `κ = 0` -/

/-- A zero-share finite profile bound passes to converging inputs of a
`κ = 0` profile kernel when the two finite output laws are explicitly
`probabilityTV`-close to that kernel. -/
theorem mixedIID_record_contraction_profile_event_le_of_zero_share_tendsto
    {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Z] [PseudoMetricSpace E]
    (K : ProfileKernel 0 E Z)
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ} {d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n) (hd₀ : 0 ≤ d₀)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal = d n / dpTau n (ε n) (δ n))
    (x y : ℕ → E) (x_lim y_lim : E)
    (hx : Tendsto x atTop (𝓝 x_lim))
    (hy : Tendsto y atTop (𝓝 y_lim))
    (hμ : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K.kernel (x n))) atTop (𝓝 0))
    (hν : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K.kernel (y n))) atTop (𝓝 0)) :
    ∀ A : Set Z, MeasurableSet A →
      K.kernel x_lim A ≤ profileFactor 0 d₀ * K.kernel y_lim A +
        profileDefect 0 d₀ := by
  have hμ_profile := K.probabilityTV_tendsto_zero_of_tendsto
    (by norm_num) (by norm_num) x x_lim hx
  have hν_profile := K.probabilityTV_tendsto_zero_of_tendsto
    (by norm_num) (by norm_num) y y_lim hy
  have hμ_sum : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K.kernel (x n)) +
        probabilityTV (K.kernel (x n)) (K.kernel x_lim)) atTop (𝓝 0) := by
    simpa only [zero_add] using hμ.add hμ_profile
  have hμ_lim : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K.kernel x_lim)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K.kernel x_lim)) tendsto_const_nhds hμ_sum ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact probabilityTV_triangle _ _ _
  have hν_sum : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K.kernel (y n)) +
        probabilityTV (K.kernel (y n)) (K.kernel y_lim)) atTop (𝓝 0) := by
    simpa only [zero_add] using hν.add hν_profile
  have hν_lim : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K.kernel y_lim)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K.kernel y_lim)) tendsto_const_nhds hν_sum ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact probabilityTV_triangle _ _ _
  exact mixedIID_record_contraction_profile_limit_of_zero_share
    P Q M hM hε hδ hd hd₀ hκ hγne hdlim hscale
    (K.kernel x_lim) (K.kernel y_lim) hμ_lim hν_lim

/-! ### Varying profile kernels at the zero-share endpoint -/

/-- The zero-share finite contraction bound also passes through a varying
profile-kernel sequence.  The moving-input TV modulus handles the change of
kernel and input point, while the finite DP endpoint supplies the numerical
factor `1` and defect `d₀`.  All finite output-law couplings remain explicit;
this theorem does not construct a limiting kernel or infer a count CLT. -/
theorem mixedIID_record_contraction_profile_event_le_of_varying_profile_kernel_zero_share
    {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Z] [PseudoMetricSpace E]
    {κ ε δ d : ℕ → ℝ}
    (K : ∀ n, ProfileKernel (κ n) E Z)
    (K_lim : ProfileKernel 0 E Z)
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n) (hd₀ : 0 ≤ d₀)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n))
    (hκ_nonneg : ∀ n, 0 ≤ κ n) (hκ_le_one : ∀ n, κ n ≤ 1)
    (x y : ℕ → E) (x_lim y_lim : E)
    (hx : Tendsto x atTop (𝓝 x_lim))
    (hy : Tendsto y atTop (𝓝 y_lim))
    (hμ : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        ((K n).kernel (x n))) atTop (𝓝 0))
    (hν : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        ((K n).kernel (y n))) atTop (𝓝 0))
    (hμ_fixed : Tendsto
      (fun n => probabilityTV ((K n).kernel x_lim) (K_lim.kernel x_lim)) atTop
      (𝓝 0))
    (hν_fixed : Tendsto
      (fun n => probabilityTV ((K n).kernel y_lim) (K_lim.kernel y_lim)) atTop
      (𝓝 0)) :
    ∀ A : Set Z, MeasurableSet A →
      K_lim.kernel x_lim A ≤ profileFactor 0 d₀ * K_lim.kernel y_lim A +
        profileDefect 0 d₀ := by
  have hμ_move :=
    ProfileKernel.probabilityTV_tendsto_zero_of_varying_kernel_moving_input
      K K_lim hκ_nonneg hκ_le_one x x_lim hx hμ_fixed
  have hν_move :=
    ProfileKernel.probabilityTV_tendsto_zero_of_varying_kernel_moving_input
      K K_lim hκ_nonneg hκ_le_one y y_lim hy hν_fixed
  have hμ_lim : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K_lim.kernel x_lim)) atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun n => probabilityTV
          ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
          ((K n).kernel (x n)) +
          probabilityTV ((K n).kernel (x n)) (K_lim.kernel x_lim)) atTop
        (𝓝 0) := by
      simpa only [zero_add] using hμ.add hμ_move
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K_lim.kernel x_lim)) tendsto_const_nhds hsum ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact probabilityTV_triangle _ _ _
  have hν_lim : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K_lim.kernel y_lim)) atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun n => probabilityTV
          ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
          ((K n).kernel (y n)) +
          probabilityTV ((K n).kernel (y n)) (K_lim.kernel y_lim)) atTop
        (𝓝 0) := by
      simpa only [zero_add] using hν.add hν_move
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K_lim.kernel y_lim)) tendsto_const_nhds hsum ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact probabilityTV_triangle _ _ _
  exact mixedIID_record_contraction_profile_limit_of_zero_share
    P Q M hM hε hδ hd hd₀ hκ hγne hdlim hscale
    (K_lim.kernel x_lim) (K_lim.kernel y_lim) hμ_lim hν_lim

end FormalDP
