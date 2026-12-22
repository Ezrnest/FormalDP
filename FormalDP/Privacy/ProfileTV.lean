import FormalDP.Privacy.Profile
import FormalDP.Privacy.ApproximateDPClosure
import FormalDP.Probability.TotalVariation

/-!
# Total-variation modulus for profile kernels

The profile inequality is event-wise.  This file supplies the statistic-layer
bridge which packages its two ordered inequalities as the probability-TV
modulus used by the DP efficiency arguments.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP

variable {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
  [PseudoMetricSpace E]

/-! ### Total-variation closure of event comparisons -/

/-
The weak-convergence statements in `Privacy/ApproximateDPClosure` deliberately
stop at continuity sets.  Total variation convergence is the complementary
input-side interface: it controls every measurable event, so it gives a
genuine Borel-event closure theorem without a topological regularity
assumption on the output space.
-/

/-- Total variation convergence of probability laws implies convergence on
every measurable event.  The proof uses the event supremum definition of
`probabilityTV`, so it does not assume densities or absolute continuity. -/
theorem measure_tendsto_of_probabilityTV_tendsto
    {Y : Type*} [MeasurableSpace Y]
    (P : ℕ → Measure Y) (P_lim : Measure Y)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    (hTV : Tendsto (fun n => probabilityTV (P n) P_lim) atTop (𝓝 0)) :
    ∀ A : Set Y, MeasurableSet A →
      Tendsto (fun n => P n A) atTop (𝓝 (P_lim A)) := by
  intro A hA
  have hfin : ∀ n, probabilityTV (P n) P_lim ≠ ∞ := fun n =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one _ _)
  have htvreal : Tendsto (fun n => (probabilityTV (P n) P_lim).toReal) atTop
      (𝓝 0) := (ENNReal.tendsto_toReal_zero_iff hfin).mpr hTV
  have habs : ∀ n, |(P n).real A - P_lim.real A| ≤
      (probabilityTV (P n) P_lim).toReal := by
    intro n
    have h := ENNReal.toReal_mono (hfin n)
      (probabilityTV_event_le (P n) P_lim A hA)
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
  have habst : Tendsto (fun n => |(P n).real A - P_lim.real A|) atTop
      (𝓝 0) := squeeze_zero (fun _ => abs_nonneg _) habs htvreal
  have hreal : Tendsto (fun n => (P n).real A) atTop (𝓝 (P_lim.real A)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by
      change Tendsto (fun n => |(P n).real A - P_lim.real A|) atTop (𝓝 0)
      exact habst)
  rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _)
    (measure_ne_top _ _)]
  simpa only [Measure.real] using hreal

/-- An affine event comparison survives total variation limits of both laws.
This is the reusable Borel-event bridge for profile approximations: unlike the
weak-convergence bridge, it applies to an arbitrary measurable event and does
not require a null-frontier or closed-set hypothesis. -/
theorem measure_affine_le_of_probabilityTV_tendsto
    {Y : Type*} [MeasurableSpace Y]
    (P Q : ℕ → Measure Y) (P_lim Q_lim : Measure Y)
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    [IsProbabilityMeasure P_lim] [IsProbabilityMeasure Q_lim]
    (hP : Tendsto (fun n => probabilityTV (P n) P_lim) atTop (𝓝 0))
    (hQ : Tendsto (fun n => probabilityTV (Q n) Q_lim) atTop (𝓝 0))
    (c b : ℕ → ℝ≥0∞) (c_lim b_lim : ℝ≥0∞)
    (hc : Tendsto c atTop (𝓝 c_lim))
    (hb : Tendsto b atTop (𝓝 b_lim))
    (hcoef : c_lim ≠ ∞)
    (h : ∀ (n : ℕ) (A : Set Y), MeasurableSet A →
      Q n A ≤ c n * P n A + b n) :
    ∀ A : Set Y, MeasurableSet A → Q_lim A ≤ c_lim * P_lim A + b_lim := by
  apply measure_affine_le_limit_of_tendsto P Q P_lim Q_lim c b c_lim b_lim
  · exact measure_tendsto_of_probabilityTV_tendsto P P_lim hP
  · exact measure_tendsto_of_probabilityTV_tendsto Q Q_lim hQ
  · exact hc
  · exact hb
  · exact hcoef
  · exact h

/-- One profile inequality bounds the signed probability increment by
`φ_κ(dist x y)`.  The proof keeps the profile inequality in native
`ℝ≥0∞` form until its finite terms are converted to real numbers. -/
theorem ProfileKernel.event_diff_le_profilePhi {κ : ℝ} (K : ProfileKernel κ E Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x y : E) (A : Set Z) (hA : MeasurableSet A) :
    |(K.kernel x).real A - (K.kernel y).real A| ≤
      dpProfilePhi κ (dist x y) := by
  let P : Measure Z := K.kernel x
  let Q : Measure Z := K.kernel y
  have hPtop : P A ≠ ∞ := measure_ne_top _ _
  have hQtop : Q A ≠ ∞ := measure_ne_top _ _
  have hFtop : profileFactor κ (dist x y) ≠ ∞ := by
    simp [profileFactor]
  have hDnonneg : 0 ≤ dpProfileDelta κ (dist x y) :=
    dpProfileDelta_nonneg hκ hκ1 dist_nonneg
  have hDtop : profileDefect κ (dist x y) ≠ ∞ := by
    simp [profileDefect]
  have hsumtop : profileFactor κ (dist x y) * Q A + profileDefect κ (dist x y) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hFtop hQtop, hDtop⟩
  have hprof : P A ≤ profileFactor κ (dist x y) * Q A + profileDefect κ (dist x y) :=
    K.profile x y A hA
  have hprof' := ENNReal.toReal_mono hsumtop hprof
  have hprof_real : P.real A ≤
      Real.exp (κ * dist x y) * Q.real A + dpProfileDelta κ (dist x y) := by
    simp only [profileFactor, profileDefect] at hprof'
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQtop)
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal hDnonneg] at hprof'
    exact hprof'
  have hQle : Q.real A ≤ 1 := measureReal_le_one
  have hPle : P.real A ≤ 1 := measureReal_le_one
  have hfirst : P.real A - Q.real A ≤ dpProfilePhi κ (dist x y) := by
    calc
      P.real A - Q.real A ≤
          (Real.exp (κ * dist x y) - 1) * Q.real A + dpProfileDelta κ (dist x y) := by
        linarith
      _ ≤ (Real.exp (κ * dist x y) - 1) + dpProfileDelta κ (dist x y) := by
        have hmul :
            (Real.exp (κ * dist x y) - 1) * Q.real A ≤
              (Real.exp (κ * dist x y) - 1) * 1 :=
          mul_le_mul_of_nonneg_left hQle
            (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hκ dist_nonneg)))
        simpa using add_le_add_right hmul (dpProfileDelta κ (dist x y))
      _ = dpProfilePhi κ (dist x y) :=
        dpProfile_factor_sub_one_add_delta hκ hκ1 dist_nonneg
  have hprof_rev : Q.real A ≤
      Real.exp (κ * dist x y) * P.real A + dpProfileDelta κ (dist x y) := by
    have h := K.profile y x A hA
    have hDnonneg' : 0 ≤ dpProfileDelta κ (dist y x) :=
      dpProfileDelta_nonneg hκ hκ1 dist_nonneg
    have hFtop' : profileFactor κ (dist y x) ≠ ∞ := by
      simp [profileFactor]
    have hDtop' : profileDefect κ (dist y x) ≠ ∞ := by
      simp [profileDefect]
    have htop : profileFactor κ (dist y x) * P A + profileDefect κ (dist y x) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hFtop' hPtop, hDtop'⟩
    have hr := ENNReal.toReal_mono htop h
    simp only [profileFactor, profileDefect] at hr
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPtop)
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal hDnonneg'] at hr
    simpa [P, Q, Measure.real, dist_comm] using hr
  have hsecond : Q.real A - P.real A ≤ dpProfilePhi κ (dist x y) := by
    calc
      Q.real A - P.real A ≤
          (Real.exp (κ * dist x y) - 1) * P.real A + dpProfileDelta κ (dist x y) := by
        linarith
      _ ≤ (Real.exp (κ * dist x y) - 1) + dpProfileDelta κ (dist x y) := by
        have hmul :
            (Real.exp (κ * dist x y) - 1) * P.real A ≤
              (Real.exp (κ * dist x y) - 1) * 1 :=
          mul_le_mul_of_nonneg_left hPle
            (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hκ dist_nonneg)))
        simpa using add_le_add_right hmul (dpProfileDelta κ (dist x y))
      _ = dpProfilePhi κ (dist x y) :=
        dpProfile_factor_sub_one_add_delta hκ hκ1 dist_nonneg
  have hsecond' : -(P.real A - Q.real A) ≤ dpProfilePhi κ (dist x y) := by
    linarith
  change |P.real A - Q.real A| ≤ dpProfilePhi κ (dist x y)
  rw [abs_le]
  exact ⟨neg_le.mpr hsecond', hfirst⟩

/-- The event-TV distance between two outputs of a profile kernel is bounded
by the capped profile modulus `ω_κ(dist x y)`. -/
theorem ProfileKernel.probabilityTV_le_profileOmega {κ : ℝ}
    (K : ProfileKernel κ E Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x y : E) :
    probabilityTV (K.kernel x) (K.kernel y) ≤
      ENNReal.ofReal (dpProfileOmega κ (dist x y)) := by
  unfold probabilityTV
  apply iSup_le
  intro A
  apply iSup_le
  intro hA
  have hphi := K.event_diff_le_profilePhi hκ hκ1 x y A hA
  have hPone : (K.kernel x).real A ≤ 1 := measureReal_le_one
  have hQone : (K.kernel y).real A ≤ 1 := measureReal_le_one
  have hPnonneg : 0 ≤ (K.kernel x).real A := measureReal_nonneg
  have hQnonneg : 0 ≤ (K.kernel y).real A := measureReal_nonneg
  have hone : |(K.kernel x).real A - (K.kernel y).real A| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hmod : |(K.kernel x).real A - (K.kernel y).real A| ≤
      dpProfileOmega κ (dist x y) := le_min hone hphi
  exact ENNReal.ofReal_le_ofReal hmod

/-- A profile kernel sends convergent input sequences to output laws that
converge in event-TV.  This is the quantitative dense-input interface used
when a profile kernel is first constructed on a dense subclass. -/
theorem ProfileKernel.probabilityTV_tendsto_zero_of_tendsto {κ : ℝ}
    (K : ProfileKernel κ E Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x : ℕ → E) (x_lim : E) (hx : Tendsto x atTop (𝓝 x_lim)) :
    Tendsto (fun n => probabilityTV (K.kernel (x n)) (K.kernel x_lim)) atTop
      (𝓝 0) := by
  have hdist : Tendsto (fun n => dist (x n) x_lim) atTop (𝓝 0) := by
    have hpair : Tendsto (fun n => (x n, x_lim)) atTop (𝓝 (x_lim, x_lim)) :=
      hx.prodMk_nhds tendsto_const_nhds
    simpa [Function.comp_def] using
      (continuous_dist.tendsto (x_lim, x_lim)).comp hpair
  have hΩreal : Tendsto (fun n => dpProfileOmega κ (dist (x n) x_lim)) atTop
      (𝓝 0) := by
    simpa [Function.comp_def, dpProfileOmega, dpProfilePhi_zero] using
      (dpProfileOmega_continuous κ).tendsto 0 |>.comp hdist
  have hΩ : Tendsto
      (fun n => ENNReal.ofReal (dpProfileOmega κ (dist (x n) x_lim))) atTop
      (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hΩreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hΩ (fun _ => bot_le)
    (fun n => K.probabilityTV_le_profileOmega hκ hκ1 (x n) x_lim)

/-! ### Event evaluations and dense uniqueness -/

/-- For a profile kernel, the probability of a fixed measurable event is a
continuous function of the input.  This is the event-wise form of the TV
modulus and does not require a topology on the output space. -/
theorem ProfileKernel.continuous_real_event {κ : ℝ}
    (K : ProfileKernel κ E Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : Set Z) (hA : MeasurableSet A) :
    Continuous (fun x : E => (K.kernel x).real A) := by
  apply continuous_iff_continuousAt.2
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hpair : Tendsto (fun y : E => (y, x)) (𝓝 x) (𝓝 (x, x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hdist : Tendsto (fun y : E => dist y x) (𝓝 x) (𝓝 0) := by
    convert (continuous_dist.tendsto (x, x)).comp hpair using 1 <;>
      simp [Function.comp_def]
  have hphi : Tendsto (fun y : E => dpProfilePhi κ (dist y x)) (𝓝 x)
      (𝓝 0) := by
    convert ((dpProfilePhi_continuous κ).tendsto 0).comp hdist using 1 <;>
      simp [Function.comp_def]
  have hbound : ∀ y : E,
      |(K.kernel y).real A - (K.kernel x).real A| ≤
        dpProfilePhi κ (dist y x) := by
    intro y
    exact K.event_diff_le_profilePhi hκ hκ1 y x A hA
  simpa only [Real.norm_eq_abs] using
    squeeze_zero' (Filter.Eventually.of_forall (fun y => abs_nonneg _))
      (Filter.Eventually.of_forall hbound) hphi

/-- For a profile kernel, the output probability of a fixed measurable event
is continuous as an `ℝ≥0∞`-valued function of the input. -/
theorem ProfileKernel.continuous_event {κ : ℝ}
    (K : ProfileKernel κ E Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : Set Z) (hA : MeasurableSet A) :
    Continuous (fun x : E => K.kernel x A) := by
  have hreal := K.continuous_real_event hκ hκ1 A hA
  have hcomp : Continuous
      (fun x : E => ENNReal.ofReal ((K.kernel x).real A)) :=
    ENNReal.continuous_ofReal.comp hreal
  have heq : ∀ x : E,
      ENNReal.ofReal ((K.kernel x).real A) = K.kernel x A := by
    intro x
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  simpa only [heq] using hcomp

/-- Under the Borel measurable structure on the input metric space, every
fixed-event probability of a profile kernel is Borel measurable.  This is a
convenient measurability certificate for an extension supplied as a full
kernel; it does not construct a kernel from a dense family. -/
theorem ProfileKernel.measurable_real_event_of_borel
    [BorelSpace E] {κ : ℝ} (K : ProfileKernel κ E Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (A : Set Z) (hA : MeasurableSet A) :
    Measurable (fun x : E => (K.kernel x).real A) :=
  (K.continuous_real_event hκ hκ1 A hA).measurable

/-- Under the Borel measurable structure on the input metric space, the
`ℝ≥0∞`-valued event probability is Borel measurable as well. -/
theorem ProfileKernel.measurable_event_of_borel
    [BorelSpace E] {κ : ℝ} (K : ProfileKernel κ E Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (A : Set Z) (hA : MeasurableSet A) :
    Measurable (fun x : E => K.kernel x A) :=
  (K.continuous_event hκ hκ1 A hA).measurable

/-- Every dense input set admits an approximating sequence whose profile output
laws converge in event-TV.  This is the concrete dense-input interface used
by an extension argument: the full profile kernel is already supplied, so no
unstated completeness or measurability claim about a newly constructed kernel
is hidden in the theorem. -/
theorem ProfileKernel.exists_dense_input_sequence_probabilityTV_tendsto
    {κ : ℝ} (K : ProfileKernel κ E Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {D : Set E} (hD : Dense D) (x : E) :
    ∃ d : ℕ → E, (∀ n, d n ∈ D) ∧ Tendsto d atTop (𝓝 x) ∧
      Tendsto (fun n => probabilityTV (K.kernel (d n)) (K.kernel x)) atTop
        (𝓝 0) := by
  let r : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hr_pos : ∀ n, 0 < r n := by
    intro n
    dsimp [r]
    positivity
  choose d hd hdist using fun n => hD.exists_dist_lt x (hr_pos n)
  have hr : Tendsto r atTop (𝓝 0) := by
    dsimp [r]
    have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop b] with n hn
      omega
    convert ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs) using 1
    ext n
    simp
  have hdx : Tendsto d atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall (fun n => dist_nonneg))
    · exact Filter.Eventually.of_forall (fun n =>
        (show dist (d n) x ≤ r n from (by
          simpa [dist_comm] using (hdist n).le)))
    · exact hr
  exact ⟨d, hd, hdx,
    K.probabilityTV_tendsto_zero_of_tendsto hκ hκ1 d x hdx⟩

/-- Two profile kernels with the same parameters are determined by their
values on a dense input set.  The proof uses the profile's event-TV
continuity to pass equality of every measurable output event along a dense
approximating sequence; no weak-convergence or output-space regularity
assumption is needed. -/
theorem ProfileKernel.eq_of_eq_on_dense
    {κ : ℝ} (K L : ProfileKernel κ E Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {D : Set E} (hD : Dense D)
    (hEq : ∀ d, d ∈ D → K.kernel d = L.kernel d) :
    K.kernel = L.kernel := by
  apply Kernel.ext
  intro x
  apply Measure.ext
  intro A hA
  obtain ⟨d, hd, hdx, hTV⟩ :=
    K.exists_dense_input_sequence_probabilityTV_tendsto hκ hκ1 hD x
  have hTVL := L.probabilityTV_tendsto_zero_of_tendsto hκ hκ1 d x hdx
  have hKtend := measure_tendsto_of_probabilityTV_tendsto
    (fun n => K.kernel (d n)) (K.kernel x) hTV
  have hLtend := measure_tendsto_of_probabilityTV_tendsto
    (fun n => L.kernel (d n)) (L.kernel x) hTVL
  have hEqseq : ∀ n, K.kernel (d n) A = L.kernel (d n) A := by
    intro n
    rw [hEq (d n) (hd n)]
  have hKtendA := hKtend A hA
  have hLtendA := hLtend A hA
  have hLtoK : Tendsto (fun n => K.kernel (d n) A) atTop
      (𝓝 ((L.kernel x) A)) :=
    hLtendA.congr' (Filter.Eventually.of_forall (fun n => (hEqseq n).symm))
  exact tendsto_nhds_unique hKtendA hLtoK

/-- The dense-input uniqueness bridge in eventwise form.  It is useful when a
dense construction supplies equality of probabilities rather than equality
of output measures. -/
theorem ProfileKernel.eq_of_event_eq_on_dense
    {κ : ℝ} (K L : ProfileKernel κ E Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {D : Set E} (hD : Dense D)
    (hEq : ∀ d, d ∈ D → ∀ A : Set Z, MeasurableSet A →
      K.kernel d A = L.kernel d A) :
    K.kernel = L.kernel := by
  apply ProfileKernel.eq_of_eq_on_dense K L hκ hκ1 hD
  intro d hd
  apply Measure.ext
  intro A hA
  exact hEq d hd A hA

/-- If two input sequences converge and their finite-sample event comparison
has convergent affine coefficients, then the comparison holds for every
Borel event at the two limiting inputs.  The coefficient and defect limits
are explicit so this theorem cannot silently identify a weak limit with a TV
limit. -/
theorem ProfileKernel.event_affine_le_limit_of_tendsto {κ : ℝ}
    (K : ProfileKernel κ E Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x y : ℕ → E) (x_lim y_lim : E)
    (hx : Tendsto x atTop (𝓝 x_lim)) (hy : Tendsto y atTop (𝓝 y_lim))
    (c b : ℕ → ℝ≥0∞) (c_lim b_lim : ℝ≥0∞)
    (hc : Tendsto c atTop (𝓝 c_lim))
    (hb : Tendsto b atTop (𝓝 b_lim))
    (hcoef : c_lim ≠ ∞)
    (h : ∀ (n : ℕ) (A : Set Z), MeasurableSet A →
      K.kernel (x n) A ≤ c n * K.kernel (y n) A + b n) :
    ∀ A : Set Z, MeasurableSet A →
      K.kernel x_lim A ≤ c_lim * K.kernel y_lim A + b_lim := by
  refine measure_affine_le_of_probabilityTV_tendsto
    (P := fun n => K.kernel (y n)) (Q := fun n => K.kernel (x n))
    (P_lim := K.kernel y_lim) (Q_lim := K.kernel x_lim)
    (c := c) (b := b) (c_lim := c_lim) (b_lim := b_lim)
    (hP := ?_) (hQ := ?_) hc hb hcoef h
  · exact K.probabilityTV_tendsto_zero_of_tendsto hκ hκ1 y y_lim hy
  · exact K.probabilityTV_tendsto_zero_of_tendsto hκ hκ1 x x_lim hx

/-- Along a finite path in the profile space, the output TV distance between
the endpoints is bounded by the sum of the one-step profile-TV moduli.  This
is a finite metric-chain interface and does not invoke a weak kernel limit. -/
theorem ProfileKernel.probabilityTV_chain_le_sum {κ : ℝ}
    (K : ProfileKernel κ E Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x : ℕ → E) (r : ℕ) :
    probabilityTV (K.kernel (x 0)) (K.kernel (x r)) ≤
      ∑ i ∈ Finset.range r,
        ENNReal.ofReal (dpProfileOmega κ (dist (x i) (x (i + 1)))) := by
  induction r with
  | zero => simp [probabilityTV_self]
  | succ r ih =>
      calc
        probabilityTV (K.kernel (x 0)) (K.kernel (x (r + 1))) ≤
            probabilityTV (K.kernel (x 0)) (K.kernel (x r)) +
              probabilityTV (K.kernel (x r)) (K.kernel (x (r + 1))) :=
          probabilityTV_triangle _ _ _
        _ ≤ (∑ i ∈ Finset.range r,
              ENNReal.ofReal (dpProfileOmega κ (dist (x i) (x (i + 1))))) +
            ENNReal.ofReal (dpProfileOmega κ (dist (x r) (x (r + 1)))) :=
          add_le_add ih (K.probabilityTV_le_profileOmega hκ hκ1 (x r) (x (r + 1)))
        _ = ∑ i ∈ Finset.range (r + 1),
              ENNReal.ofReal (dpProfileOmega κ (dist (x i) (x (i + 1)))) := by
          rw [Finset.sum_range_succ]

/-- If every edge of a finite profile path has length at most `d`, the
endpoint output-TV distance is at most the path length times `ωκ(d)`. -/
theorem ProfileKernel.probabilityTV_chain_le_of_step_le {κ : ℝ}
    (K : ProfileKernel κ E Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x : ℕ → E) (d : ℝ) (r : ℕ) (hstep : ∀ i < r,
      dist (x i) (x (i + 1)) ≤ d) :
    probabilityTV (K.kernel (x 0)) (K.kernel (x r)) ≤
      (r : ℝ≥0∞) * ENNReal.ofReal (dpProfileOmega κ d) := by
  calc
    probabilityTV (K.kernel (x 0)) (K.kernel (x r)) ≤
        ∑ i ∈ Finset.range r,
          ENNReal.ofReal (dpProfileOmega κ (dist (x i) (x (i + 1)))) :=
      K.probabilityTV_chain_le_sum hκ hκ1 x r
    _ ≤ ∑ _ ∈ Finset.range r, ENNReal.ofReal (dpProfileOmega κ d) := by
      apply Finset.sum_le_sum
      intro i hi
      apply ENNReal.ofReal_le_ofReal
      exact dpProfileOmega_mono hκ dist_nonneg (hstep i (Finset.mem_range.mp hi))
    _ = (r : ℝ≥0∞) * ENNReal.ofReal (dpProfileOmega κ d) := by
      simp [nsmul_eq_mul]

end FormalDP
end
