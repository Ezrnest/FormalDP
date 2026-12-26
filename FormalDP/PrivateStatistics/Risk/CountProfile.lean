import FormalDP.Statistics.Models.Categorical.CountLimits
import FormalDP.PrivateStatistics.ProfileRisk
import FormalDP.Probability.WeakConvergence
import FormalDP.Probability.KernelWeakConvergence

/-!
# PrivateStatistics / Risk / CountProfile

This file gives the finite-alphabet count-to-profile transfer used after the
categorical CLT.  For a legal fixed profile kernel, the profile-TV modulus
automatically supplies its bounded-Lipschitz action.  A separate weak-output
bridge allows the profile parameter and kernel to vary, but requires the
complete output-law convergence as an explicit hypothesis; no cross-index
Feller property is inferred from the event-wise profile inequalities.
Uniform input-law comparisons may nevertheless use arbitrary changing
kernels and bounded tests, provided each comparison applies the same kernel
and test to both input laws; the common profile modulus supplies the bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter BoundedContinuousFunction
open scoped Topology ENNReal BoundedContinuousFunction NNReal RealInnerProductSpace

namespace FormalDP

variable {d : ℕ} {κ : ℝ} {Z : Type*}
variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

variable [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]

/-! ## Fixed-kernel bounded-Lipschitz interface -/

/-- A fixed profile kernel has a bounded-Lipschitz test lift to its input
space.  The integral identity is intentionally part of the interface: it is
the exact conditional-test expectation needed to compose a state weak limit
with the kernel. -/
structure ProfileKernel.BoundedLipschitzTransfer
    (K : ProfileKernel κ X Z) where
  lift : (Z →ᵇ ℝ) → (X →ᵇ ℝ)
  lift_lipschitz : ∀ F : Z →ᵇ ℝ, ∃ L : NNReal,
    LipschitzWith L (lift F)
  integral_eq : ∀ (F : Z →ᵇ ℝ) (P : ProbabilityMeasure X),
    (∫ z, F z ∂((P : Measure X).bind K.kernel)) =
      ∫ x, lift F x ∂(P : Measure X)

/-! The capped profile modulus is locally linear at the origin and is at most
one globally.  Combining the two regimes gives the simple global estimate
used below; this avoids introducing a path or segment parameterization. -/

private theorem ProfileKernel.profileOmega_le_exp_one_mul_dist
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x y : X) :
    dpProfileOmega κ (dist x y) ≤ Real.exp 1 * dist x y := by
  by_cases hdist : dist x y ≤ 1
  · calc
      dpProfileOmega κ (dist x y) ≤
          dist x y * Real.exp (κ * 1) :=
        dpProfileOmega_le_linear hκ (by norm_num) dist_nonneg hdist
      _ ≤ dist x y * Real.exp 1 := by
        gcongr
        simpa using hκ1
      _ = Real.exp 1 * dist x y := by ring
  · have hdist' : 1 ≤ dist x y := le_of_not_ge hdist
    calc
      dpProfileOmega κ (dist x y) ≤ 1 := dpProfileOmega_le_one _ _
      _ ≤ 1 * dist x y := by simpa using hdist'
      _ ≤ Real.exp 1 * dist x y := by
        gcongr
        exact Real.one_le_exp (by norm_num)

private theorem ProfileKernel.integral_test_lipschitz
    {κ : ℝ} (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (F : Z →ᵇ ℝ) (x y : X) :
    |(∫ z, F z ∂K.kernel x) - ∫ z, F z ∂K.kernel y| ≤
      (2 * ‖F‖ * Real.exp 1) * dist x y := by
  let P : Measure Z := K.kernel x
  let Q : Measure Z := K.kernel y
  have hFmeas : Measurable (F : Z → ℝ) := F.continuous.measurable
  have hnorm : ∀ z : Z, |F z| ≤ ‖F‖ := by
    intro z
    simpa [Real.norm_eq_abs] using F.norm_coe_le_norm z
  have hlow : ∀ z : Z, -‖F‖ ≤ F z := by
    intro z
    exact (neg_le_neg (hnorm z)).trans (neg_abs_le (F z))
  have hupp : ∀ z : Z, F z ≤ ‖F‖ := by
    intro z
    exact (le_abs_self (F z)).trans (hnorm z)
  have hTV : (probabilityTV P Q).toReal ≤ dpProfileOmega κ (dist x y) := by
    have hΩtop : ENNReal.ofReal (dpProfileOmega κ (dist x y)) ≠ ∞ :=
      ENNReal.ofReal_ne_top
    calc
      (probabilityTV P Q).toReal ≤
          (ENNReal.ofReal (dpProfileOmega κ (dist x y))).toReal := by
        exact ENNReal.toReal_mono hΩtop
          (K.probabilityTV_le_profileOmega hκ hκ1 x y)
      _ = dpProfileOmega κ (dist x y) := by
        rw [ENNReal.toReal_ofReal]
        exact dpProfileOmega_nonneg hκ dist_nonneg
  have hPQ := integral_sub_le_probabilityTV_of_bounds P Q F hFmeas
    (-‖F‖) ‖F‖ hlow hupp
  have hQP := integral_sub_le_probabilityTV_of_bounds Q P F hFmeas
    (-‖F‖) ‖F‖ hlow hupp
  rw [probabilityTV_symm] at hQP
  have habs :
      |(∫ z, F z ∂P) - ∫ z, F z ∂Q| ≤
        (2 * ‖F‖) * (probabilityTV P Q).toReal := by
    rw [abs_le]
    constructor <;> linarith [hPQ, hQP]
  have hmod :
      |(∫ z, F z ∂P) - ∫ z, F z ∂Q| ≤
        (2 * ‖F‖) * dpProfileOmega κ (dist x y) :=
    habs.trans (mul_le_mul_of_nonneg_left hTV (by positivity))
  calc
    |(∫ z, F z ∂K.kernel x) - ∫ z, F z ∂K.kernel y| ≤
        (2 * ‖F‖) * dpProfileOmega κ (dist x y) := by simpa [P, Q] using hmod
    _ ≤ (2 * ‖F‖) * (Real.exp 1 * dist x y) := by
      gcongr
      exact ProfileKernel.profileOmega_le_exp_one_mul_dist hκ hκ1 x y
    _ = (2 * ‖F‖ * Real.exp 1) * dist x y := by ring

private theorem ProfileKernel.integral_test_norm_le
    {κ : ℝ} (K : ProfileKernel κ X Z) (F : Z →ᵇ ℝ) (x : X) :
    ‖∫ z, F z ∂K.kernel x‖ ≤ ‖F‖ := by
  have h := norm_integral_le_of_norm_le_const
    (μ := K.kernel x)
    (Filter.Eventually.of_forall (fun z => F.norm_coe_le_norm z))
  simpa using h

/-! The automatic lift.  Its output-space assumptions are exactly those used
by `Z →ᵇ ℝ`: the Borel structure makes the test measurable, while the
input topology is supplied by the Borel pseudometric space `X`. -/

noncomputable def ProfileKernel.boundedLipschitzLift
    {κ : ℝ} (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (F : Z →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mk
    (ContinuousMap.mk (fun x : X => ∫ z, F z ∂K.kernel x) (by
      have hLip : LipschitzWith
          (⟨2 * ‖F‖ * Real.exp 1, by positivity⟩ : NNReal)
          (fun x : X => ∫ z, F z ∂K.kernel x) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [Real.dist_eq]
        change |(∫ z, F z ∂K.kernel x) - ∫ z, F z ∂K.kernel y| ≤
          (2 * ‖F‖ * Real.exp 1) * dist x y
        exact K.integral_test_lipschitz hκ hκ1 F x y
      exact hLip.continuous))
    ⟨2 * ‖F‖, by
      intro x y
      rw [Real.dist_eq]
      calc
        |(∫ z, F z ∂K.kernel x) - ∫ z, F z ∂K.kernel y| ≤
            |∫ z, F z ∂K.kernel x| + |∫ z, F z ∂K.kernel y| :=
          abs_sub _ _
        _ = ‖∫ z, F z ∂K.kernel x‖ + ‖∫ z, F z ∂K.kernel y‖ := by
          simp only [Real.norm_eq_abs]
        _ ≤ ‖F‖ + ‖F‖ := add_le_add
          (K.integral_test_norm_le F x) (K.integral_test_norm_le F y)
        _ = 2 * ‖F‖ := by ring⟩

@[simp] theorem ProfileKernel.boundedLipschitzLift_apply
    {κ : ℝ} (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (F : Z →ᵇ ℝ) (x : X) :
    K.boundedLipschitzLift hκ hκ1 F x = ∫ z, F z ∂K.kernel x := rfl

theorem ProfileKernel.boundedLipschitzLift_lipschitzWith
    {κ : ℝ} (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (F : Z →ᵇ ℝ) :
    LipschitzWith (⟨2 * ‖F‖ * Real.exp 1, by positivity⟩ : NNReal)
      (K.boundedLipschitzLift hκ hκ1 F) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist
      (∫ z, F z ∂K.kernel x) (∫ z, F z ∂K.kernel y) ≤
    (2 * ‖F‖ * Real.exp 1) * dist x y
  simpa [Real.dist_eq, NNReal.coe_mk] using
    K.integral_test_lipschitz hκ hκ1 F x y

theorem ProfileKernel.boundedLipschitzLift_lipschitz
    {κ : ℝ} (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (F : Z →ᵇ ℝ) : ∃ L : NNReal,
      LipschitzWith L (K.boundedLipschitzLift hκ hκ1 F) := by
  exact ⟨⟨2 * ‖F‖ * Real.exp 1, by positivity⟩,
    K.boundedLipschitzLift_lipschitzWith hκ hκ1 F⟩

theorem ProfileKernel.boundedLipschitzLift_integral_eq
    {κ : ℝ} (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (F : Z →ᵇ ℝ) (P : ProbabilityMeasure X) :
    (∫ z, F z ∂((P : Measure X).bind K.kernel)) =
      ∫ x, K.boundedLipschitzLift hκ hκ1 F x ∂(P : Measure X) := by
  have hFint : Integrable (F : Z → ℝ)
      ((P : Measure X).bind K.kernel) := F.integrable _
  rw [Measure.comp_eq_comp_const_apply]
  exact ProbabilityTheory.Kernel.integral_comp hFint

/-- The conditional expectation lift does not increase the test norm. -/
theorem ProfileKernel.boundedLipschitzLift_norm_le
    (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (F : Z →ᵇ ℝ) : ‖K.boundedLipschitzLift hκ hκ1 F‖ ≤ ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr
  intro x
  exact K.integral_test_norm_le F x

/-- A bounded output test has a quantitative input-law transfer bound. The
constant is uniform over the profile kernel and over all tests of norm at
most `B`; the test itself need not be Lipschitz. -/
theorem ProfileKernel.integral_sub_le_boundedLipschitzDist
    (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P Q : ProbabilityMeasure X) (F : Z →ᵇ ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hF : ‖F‖ ≤ B) :
    |(∫ z, F z ∂((P : Measure X).bind K.kernel)) -
      ∫ z, F z ∂((Q : Measure X).bind K.kernel)| ≤
        (1 + B + 2 * B * Real.exp 1) * boundedLipschitzDist P Q := by
  let C : NNReal := ⟨1 + B + 2 * B * Real.exp 1, by positivity⟩
  have hC : 0 < C := by change 0 < 1 + B + 2 * B * Real.exp 1; positivity
  rw [K.boundedLipschitzLift_integral_eq hκ hκ1,
    K.boundedLipschitzLift_integral_eq hκ hκ1]
  apply boundedLipschitz_integral_sub_le P Q _ C hC
  · exact (K.boundedLipschitzLift_norm_le hκ hκ1 F).trans
      (hF.trans (by
        change B ≤ 1 + B + 2 * B * Real.exp 1
        have : 0 ≤ 2 * B * Real.exp 1 := by positivity
        linarith))
  · apply (K.boundedLipschitzLift_lipschitzWith hκ hκ1 F).weaken
    change 2 * ‖F‖ * Real.exp 1 ≤ 1 + B + 2 * B * Real.exp 1
    have : 2 * ‖F‖ * Real.exp 1 ≤ 2 * B * Real.exp 1 := by gcongr
    linarith

/-- Uniform input approximation transfers to all bounded continuous output
tests, even when both the kernel and the test depend arbitrarily on the
sample index and the parameter. Each comparison uses the same kernel on its
two input laws; no convergence of the kernels is asserted or required. -/
theorem profileKernel_integral_sub_tendstoUniformlyOn
    {α : Type*} {S : Set α} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ℕ → α → ProfileKernel κ X Z) (P Q : ℕ → α → ProbabilityMeasure X)
    (F : ℕ → α → Z →ᵇ ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ n x, x ∈ S → ‖F n x‖ ≤ B)
    (hPQ : TendstoUniformlyOn
      (fun n x => boundedLipschitzDist (P n x) (Q n x)) (fun _ => 0) atTop S) :
    TendstoUniformlyOn (fun n x =>
      (∫ z, F n x z ∂((P n x : Measure X).bind (K n x).kernel)) -
        ∫ z, F n x z ∂((Q n x : Measure X).bind (K n x).kernel))
      (fun _ => 0) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hPQ ⊢
  have hC : 0 < 1 + B + 2 * B * Real.exp 1 := by positivity
  intro e he
  filter_upwards [hPQ (e / (1 + B + 2 * B * Real.exp 1)) (div_pos he hC)]
    with n hn x hx
  have hi : boundedLipschitzDist (P n x) (Q n x) <
      e / (1 + B + 2 * B * Real.exp 1) := by
    simpa only [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (boundedLipschitzDist_nonneg _ _)] using hn x hx
  have hb := ((K n x).integral_sub_le_boundedLipschitzDist hκ hκ1
    (P n x) (Q n x) (F n x) hB (hF n x hx)).trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ hC).mp hi)
  simpa only [Real.dist_eq, zero_sub, abs_neg] using hb

noncomputable def ProfileKernel.boundedLipschitzTransfer
    {κ : ℝ} (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ProfileKernel.BoundedLipschitzTransfer K where
  lift := K.boundedLipschitzLift hκ hκ1
  lift_lipschitz := K.boundedLipschitzLift_lipschitz hκ hκ1
  integral_eq := K.boundedLipschitzLift_integral_eq hκ hκ1

/-- The output law obtained by applying a fixed profile kernel to a probability
input law. -/
def profileKernelOutputProbabilityMeasure
    (K : ProfileKernel κ X Z) (P : ProbabilityMeasure X) :
    ProbabilityMeasure Z :=
  ⟨(P : Measure X).bind K.kernel, by infer_instance⟩

@[simp] theorem profileKernelOutputProbabilityMeasure_coe
    (K : ProfileKernel κ X Z) (P : ProbabilityMeasure X) :
    (profileKernelOutputProbabilityMeasure K P : Measure Z) =
      (P : Measure X).bind K.kernel := rfl

/-- Integrating an output test after a measurable change of input coordinates
is exactly integrating the lifted test composed with that coordinate map. -/
theorem ProfileKernel.boundedLipschitzLift_integral_map_eq
    {Y : Type*} [MeasurableSpace Y]
    (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (F : Z →ᵇ ℝ) (T : Y → X) (hT : Measurable T) (P : ProbabilityMeasure Y) :
    (∫ z, F z ∂(profileKernelOutputProbabilityMeasure K (P.map T) : Measure Z)) =
      ∫ y, K.boundedLipschitzLift hκ hκ1 F (T y) ∂(P : Measure Y) := by
  rw [profileKernelOutputProbabilityMeasure_coe, K.boundedLipschitzLift_integral_eq hκ hκ1]
  change (∫ x, K.boundedLipschitzLift hκ hκ1 F x ∂(P : Measure Y).map T) = _
  exact integral_map hT.aemeasurable
    (K.boundedLipschitzLift hκ hκ1 F).continuous.measurable.aestronglyMeasurable

/-! ## Weak-limit and risk transfer -/

/-- Weak convergence of input laws passes through a fixed profile kernel when
the displayed bounded-Lipschitz transfer interface holds.  All continuity
information about the kernel remains an explicit hypothesis. -/
theorem profileKernelOutputProbabilityMeasure_tendsto_of_boundedLipschitzTransfer
    (K : ProfileKernel κ X Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (P : ℕ → ProbabilityMeasure X) (P_lim : ProbabilityMeasure X)
    (hP : Tendsto P atTop (𝓝 P_lim)) :
    Tendsto (fun n => profileKernelOutputProbabilityMeasure K (P n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K P_lim)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hbounded hlip
  obtain ⟨L, hL⟩ := hlip
  let F : Z →ᵇ ℝ :=
    BoundedContinuousFunction.mk (ContinuousMap.mk f hL.continuous) hbounded
  have hF : (F : Z → ℝ) = f := by
    rfl
  have hG := hK.lift_lipschitz F
  obtain ⟨LG, hLG⟩ := hG
  have hPin := tendsto_iff_forall_lipschitz_integral_tendsto.mp hP
    (hK.lift F) (hK.lift F).map_bounded' ⟨LG, hLG⟩
  have hEq (n : ℕ) :
      (∫ z, f z ∂(profileKernelOutputProbabilityMeasure K (P n) : Measure Z)) =
        ∫ x, hK.lift F x ∂(P n : Measure X) := by
    rw [profileKernelOutputProbabilityMeasure_coe]
    simpa [hF] using hK.integral_eq F (P n)
  have hEq_lim :
      (∫ z, f z ∂(profileKernelOutputProbabilityMeasure K P_lim : Measure Z)) =
        ∫ x, hK.lift F x ∂(P_lim : Measure X) := by
    rw [profileKernelOutputProbabilityMeasure_coe]
    simpa [hF] using hK.integral_eq F P_lim
  rw [hEq_lim]
  apply hPin.congr'
  exact Filter.Eventually.of_forall (fun n => (hEq n).symm)

/-! The profile-TV inequality itself supplies the transfer interface on the
Borel pseudometric input space.  Thus users with a fixed legal profile kernel need not
restate the lift or its integral identity. -/

theorem profileKernelOutputProbabilityMeasure_tendsto
    {κ : ℝ} (K : ProfileKernel κ X Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : ℕ → ProbabilityMeasure X) (P_lim : ProbabilityMeasure X)
    (hP : Tendsto P atTop (𝓝 P_lim)) :
    Tendsto (fun n => profileKernelOutputProbabilityMeasure K (P n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K P_lim)) := by
  exact profileKernelOutputProbabilityMeasure_tendsto_of_boundedLipschitzTransfer
    K (K.boundedLipschitzTransfer hκ hκ1) P P_lim hP

/-- The finite categorical normalized-count CLT therefore yields a weak limit
for every fixed profile/noise kernel satisfying the explicit bounded-
Lipschitz transfer interface. -/
theorem normalizedCategoricalCount_profileOutputProbabilityMeasure_tendsto
    (q : CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q t⟫) :
    Tendsto
      (fun n => profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLaw q n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d)))) := by
  apply profileKernelOutputProbabilityMeasure_tendsto_of_boundedLipschitzTransfer
    K hK (fun n => normalizedCategoricalCountLaw q n)
    (⟨(stdGaussian (E d)).map A,
      (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
      ProbabilityMeasure (E d))
  exact normalizedCategoricalCountLaw_tendsto_gaussian q A hA

/-- For a bounded nonnegative continuous test, the preceding output weak limit
is exactly a `profileRisk` limit after converting the bounded real loss to
`ENNReal`. -/
theorem profileRisk_toReal_eq_integral_of_boundedContinuous_nonneg
    (K : ProfileKernel κ X Z) (P : ProbabilityMeasure X)
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z) :
    (profileRisk K (P : Measure X) (fun z => ENNReal.ofReal (F z))).toReal =
      ∫ z, F z ∂((P : Measure X).bind K.kernel) := by
  have hEF : Measurable (fun z => ENNReal.ofReal (F z)) :=
    F.continuous.measurable.ennreal_ofReal
  rw [profileRisk_eq_bind K (P : Measure X) _ hEF]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hF)
    F.continuous.measurable.aestronglyMeasurable).symm

/-! The preceding identity also gives a direct moving-kernel weak-limit
bridge.  The output-law convergence is kept as an explicit hypothesis because
the individual event-wise profile inequalities impose no cross-index relation
between a varying family of kernels. -/

theorem profileRisk_toReal_tendsto_of_varying_output_weak
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim (E d) Z)
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hOutput : Tendsto
      (fun n => profileKernelOutputProbabilityMeasure (K n) (P n)) atTop
        (𝓝 (profileKernelOutputProbabilityMeasure K_lim P_lim)))
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z)
    (hFL : ∃ L : NNReal, LipschitzWith L F) :
    Tendsto
      (fun n =>
        (profileRisk (K n) (P n) (fun z => ENNReal.ofReal (F z))).toReal)
      atTop
      (𝓝 ((profileRisk K_lim (P_lim : Measure (E d))
        (fun z => ENNReal.ofReal (F z))).toReal)) := by
  have htest := tendsto_iff_forall_lipschitz_integral_tendsto.mp hOutput F
    F.map_bounded' hFL
  have hleft :
      (fun n =>
        (profileRisk (K n) (P n) (fun z => ENNReal.ofReal (F z))).toReal) =
      (fun n =>
        ∫ z, F z ∂(profileKernelOutputProbabilityMeasure (K n) (P n) :
          Measure Z)) := by
    funext n
    rw [profileKernelOutputProbabilityMeasure_coe]
    exact profileRisk_toReal_eq_integral_of_boundedContinuous_nonneg
      (K n) (P n) F hF
  have hright :
      (profileRisk K_lim (P_lim : Measure (E d))
        (fun z => ENNReal.ofReal (F z))).toReal =
      ∫ z, F z ∂(profileKernelOutputProbabilityMeasure K_lim P_lim :
        Measure Z) := by
    rw [profileKernelOutputProbabilityMeasure_coe]
    exact profileRisk_toReal_eq_integral_of_boundedContinuous_nonneg
      K_lim P_lim F hF
  rw [hleft, hright]
  exact htest

/-! A categorical CLT can therefore be combined with a *given* weak limit of
the varying profile output laws.  This separates the probabilistic count CLT
from the kernel-continuity argument and does not infer either one from the
profile inequality alone. -/

theorem normalizedCategoricalCount_profileRisk_toReal_tendsto_of_varying_output_weak
    (q : CategoricalParameter d)
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim (E d) Z)
    (A : E d →L[ℝ] E d)
    (hOutput : Tendsto
      (fun n => profileKernelOutputProbabilityMeasure (K n)
        (normalizedCategoricalCountLaw q n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K_lim
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d)))))
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z)
    (hFL : ∃ L : NNReal, LipschitzWith L F) :
    Tendsto
      (fun n =>
        (profileRisk (K n) (normalizedCategoricalCountLaw q n)
          (fun z => ENNReal.ofReal (F z))).toReal) atTop
      (𝓝 ((profileRisk K_lim
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d))
        (fun z => ENNReal.ofReal (F z))).toReal)) := by
  exact profileRisk_toReal_tendsto_of_varying_output_weak
    K K_lim (fun n => normalizedCategoricalCountLaw q n)
    (⟨(stdGaussian (E d)).map A,
      (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
      ProbabilityMeasure (E d)) hOutput F hF hFL

theorem normalizedCategoricalCount_profileRisk_toReal_tendsto
    (q : CategoricalParameter d)
    (K : ProfileKernel κ (E d) Z)
    (hK : ProfileKernel.BoundedLipschitzTransfer K)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q t⟫)
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z)
    (hFL : ∃ L : NNReal, LipschitzWith L F) :
    Tendsto
      (fun n =>
        (profileRisk K (normalizedCategoricalCountLaw q n)
          (fun z => ENNReal.ofReal (F z))).toReal) atTop
      (𝓝 ((profileRisk K
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d))
        (fun z => ENNReal.ofReal (F z))).toReal)) := by
  have hCLT := normalizedCategoricalCount_profileOutputProbabilityMeasure_tendsto
    q K hK A hA
  have htest := tendsto_iff_forall_lipschitz_integral_tendsto.mp hCLT F
    F.map_bounded' hFL
  have hleft :
      (fun n =>
        (profileRisk K (normalizedCategoricalCountLaw q n)
          (fun z => ENNReal.ofReal (F z))).toReal) =
      (fun n => ∫ z, F z ∂((normalizedCategoricalCountLaw q n :
        Measure (E d)).bind K.kernel)) := by
    funext n
    exact profileRisk_toReal_eq_integral_of_boundedContinuous_nonneg K
      (normalizedCategoricalCountLaw q n) F hF
  have hright :
      (profileRisk K
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d))
        (fun z => ENNReal.ofReal (F z))).toReal =
      ∫ z, F z ∂(((⟨(stdGaussian (E d)).map A,
        (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
        ProbabilityMeasure (E d)) : Measure (E d)).bind K.kernel) := by
    exact profileRisk_toReal_eq_integral_of_boundedContinuous_nonneg K
      (⟨(stdGaussian (E d)).map A,
        (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
        ProbabilityMeasure (E d)) F hF
  rw [hleft, hright]
  exact htest


/-! ## Unbounded quadratic risk closure -/

noncomputable def quadraticLossTruncBCF (W : E p →L[ℝ] E p) (θ : E p)
    (hW : PositiveSemidefinite W) (k : ℕ) : E p →ᵇ ℝ :=
  BoundedContinuousFunction.mk
    (ContinuousMap.mk
      (fun z : E p => min (⟪z - θ, W (z - θ)⟫) (k : ℝ)) (by fun_prop))
    ⟨(k : ℝ), by
      intro x y
      rw [Real.dist_eq]
      have hx0 : 0 ≤ min (⟪x - θ, W (x - θ)⟫) (k : ℝ) :=
        le_min (hW.2 _) (by positivity)
      have hy0 : 0 ≤ min (⟪y - θ, W (y - θ)⟫) (k : ℝ) :=
        le_min (hW.2 _) (by positivity)
      have hxk : min (⟪x - θ, W (x - θ)⟫) (k : ℝ) ≤ (k : ℝ) :=
        min_le_right _ _
      have hyk : min (⟪y - θ, W (y - θ)⟫) (k : ℝ) ≤ (k : ℝ) :=
        min_le_right _ _
      rw [abs_le]
      constructor <;> linarith⟩

theorem quadraticLossTruncBCF_apply
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W) (k : ℕ) (z : E p) :
    quadraticLossTruncBCF W θ hW k z = min (⟪z - θ, W (z - θ)⟫) (k : ℝ) := by
  rfl

theorem quadraticLossTruncBCF_nonneg
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W) (k : ℕ) (z : E p) :
    0 ≤ quadraticLossTruncBCF W θ hW k z := by
  rw [quadraticLossTruncBCF_apply]
  exact le_min (hW.2 _) (by positivity)

theorem quadraticLossTruncBCF_loss_eq
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W) (k : ℕ) (z : E p) :
    ENNReal.ofReal (quadraticLossTruncBCF W θ hW k z) =
      min (quadraticLoss W θ z) (k : ℝ≥0∞) := by
  rw [quadraticLossTruncBCF_apply, ENNReal.ofReal_min, quadraticLoss]
  congr 1
  exact ENNReal.ofReal_natCast k

private theorem quadraticLossTruncBCF_risk_eq
    (K : ProfileKernel κ (E d) (E p)) (P : ProbabilityMeasure (E d))
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W) (k : ℕ) :
    (profileRisk K (P : Measure (E d))
      (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal =
      ∫ z, quadraticLossTruncBCF W θ hW k z ∂
        (profileKernelOutputProbabilityMeasure K P : Measure (E p)) := by
  have hF := quadraticLossTruncBCF_nonneg W θ hW k
  have h := profileRisk_toReal_eq_integral_of_boundedContinuous_nonneg
    K P (quadraticLossTruncBCF W θ hW k) hF
  rw [show (fun z : E p => min (quadraticLoss W θ z) (k : ℝ≥0∞)) =
      (fun z => ENNReal.ofReal (quadraticLossTruncBCF W θ hW k z)) by
    funext z
    exact (quadraticLossTruncBCF_loss_eq W θ hW k z).symm]
  exact h

private theorem quadraticLossTruncBCF_risk_tendsto_of_output_weak
    (K : ProfileKernel κ (E d) (E p))
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hOutput : Tendsto
      (fun n => profileKernelOutputProbabilityMeasure K (P n)) atTop
        (𝓝 (profileKernelOutputProbabilityMeasure K P_lim)))
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W) (k : ℕ) :
    Tendsto
      (fun n => (profileRisk K (P n : Measure (E d))
        (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal) atTop
      (𝓝 ((profileRisk K (P_lim : Measure (E d))
        (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal)) := by
  have htest := MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hOutput
    (quadraticLossTruncBCF W θ hW k)
  have hleft :
      (fun n => (profileRisk K (P n : Measure (E d))
        (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal) =
      (fun n => ∫ z, quadraticLossTruncBCF W θ hW k z ∂
        (profileKernelOutputProbabilityMeasure K (P n) : Measure (E p))) := by
    funext n
    exact quadraticLossTruncBCF_risk_eq K (P n) W θ hW k
  have hright :
      (profileRisk K (P_lim : Measure (E d))
        (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal =
      ∫ z, quadraticLossTruncBCF W θ hW k z ∂
        (profileKernelOutputProbabilityMeasure K P_lim : Measure (E p)) :=
    quadraticLossTruncBCF_risk_eq K P_lim W θ hW k
  rw [hleft, hright]
  exact htest

/-! The same bounded truncation calculation remains valid when the profile
kernel varies with the index.  The output-law weak convergence is the only
continuity input: this lemma imposes no additional cross-index relation
between the individual kernels. -/

private theorem quadraticLossTruncBCF_risk_tendsto_of_varying_output_weak
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) (E p))
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim (E d) (E p))
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hOutput : Tendsto
      (fun n => profileKernelOutputProbabilityMeasure (K n) (P n)) atTop
        (𝓝 (profileKernelOutputProbabilityMeasure K_lim P_lim)))
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W) (k : ℕ) :
    Tendsto
      (fun n => (profileRisk (K n) (P n : Measure (E d))
        (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal) atTop
      (𝓝 ((profileRisk K_lim (P_lim : Measure (E d))
        (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal)) := by
  have htest := MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hOutput
    (quadraticLossTruncBCF W θ hW k)
  have hleft :
      (fun n => (profileRisk (K n) (P n : Measure (E d))
        (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal) =
      (fun n => ∫ z, quadraticLossTruncBCF W θ hW k z ∂
        (profileKernelOutputProbabilityMeasure (K n) (P n) : Measure (E p))) := by
    funext n
    exact quadraticLossTruncBCF_risk_eq (K n) (P n) W θ hW k
  have hright :
      (profileRisk K_lim (P_lim : Measure (E d))
        (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal =
      ∫ z, quadraticLossTruncBCF W θ hW k z ∂
        (profileKernelOutputProbabilityMeasure K_lim P_lim : Measure (E p)) :=
    quadraticLossTruncBCF_risk_eq K_lim P_lim W θ hW k
  rw [hleft, hright]
  exact htest

theorem tendsto_of_uniform_truncation
    (r : ℕ → ℝ) (r_lim : ℝ) (trunc : ℕ → ℕ → ℝ) (trunc_lim : ℕ → ℝ)
    (htrunc : ∀ k, Tendsto (fun n => trunc k n) atTop (𝓝 (trunc_lim k)))
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      |r_lim - trunc_lim k| < ε ∧
      ∀ᶠ n in atTop, |r n - trunc k n| < ε) :
    Tendsto r atTop (𝓝 r_lim) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk_lim, hk⟩ := hTail (ε / 3) (by linarith)
  have hmid : ∀ᶠ n in atTop, |trunc k n - trunc_lim k| < ε / 3 := by
    have h := (htrunc k).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))
    simpa [Real.dist_eq] using h
  filter_upwards [hk, hmid] with n hn hm
  rw [Real.dist_eq]
  have htri := abs_sub_le (r n) (trunc k n) (trunc_lim k)
  have htri' := abs_sub_le (r n) (trunc_lim k) r_lim
  calc
    |r n - r_lim| ≤
        |r n - trunc k n| + |trunc k n - trunc_lim k| +
          |trunc_lim k - r_lim| := by
      linarith [htri, htri']
    _ < ε := by
      rw [abs_sub_comm (trunc_lim k) r_lim]
      linarith

/-- A weak output-law limit passes to an unbounded quadratic profile risk when
all bounded quadratic truncations converge and their tails are uniformly small.
The tail condition is stated directly on the real risks, making the required
uniform-integrability input explicit; weak convergence alone is not used to
control the unbounded loss. -/
theorem profileQuadraticRisk_toReal_tendsto_of_output_weak_of_uniform_tail
    (K : ProfileKernel κ (E d) (E p))
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hOutput : Tendsto
      (fun n => profileKernelOutputProbabilityMeasure K (P n)) atTop
        (𝓝 (profileKernelOutputProbabilityMeasure K P_lim)))
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W)
    (_hfinite : ∀ n, (profileRisk K (P n : Measure (E d))
      (quadraticLoss W θ)) ≠ ∞)
    (_hfinite_lim : (profileRisk K (P_lim : Measure (E d))
      (quadraticLoss W θ)) ≠ ∞)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      |(profileRisk K (P_lim : Measure (E d)) (quadraticLoss W θ)).toReal -
          (profileRisk K (P_lim : Measure (E d))
            (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal| < ε ∧
      ∀ᶠ n in atTop,
        |(profileRisk K (P n : Measure (E d)) (quadraticLoss W θ)).toReal -
          (profileRisk K (P n : Measure (E d))
            (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal| < ε) :
    Tendsto
      (fun n => (profileRisk K (P n : Measure (E d))
        (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk K (P_lim : Measure (E d))
        (quadraticLoss W θ)).toReal)) := by
  let r : ℕ → ℝ := fun n =>
    (profileRisk K (P n : Measure (E d)) (quadraticLoss W θ)).toReal
  let r_lim : ℝ :=
    (profileRisk K (P_lim : Measure (E d)) (quadraticLoss W θ)).toReal
  let trunc : ℕ → ℕ → ℝ := fun k n =>
    (profileRisk K (P n : Measure (E d))
      (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal
  let trunc_lim : ℕ → ℝ := fun k =>
    (profileRisk K (P_lim : Measure (E d))
      (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal
  have htrunc : ∀ k, Tendsto (fun n => trunc k n) atTop (𝓝 (trunc_lim k)) := by
    intro k
    dsimp [trunc, trunc_lim]
    exact quadraticLossTruncBCF_risk_tendsto_of_output_weak
      K P P_lim hOutput W θ hW k
  have hconv := tendsto_of_uniform_truncation r r_lim trunc trunc_lim htrunc ?_
  · simpa [r, r_lim] using hconv
  · intro ε hε
    obtain ⟨k, hk_lim, hk⟩ := hTail ε hε
    refine ⟨k, ?_, ?_⟩
    · simpa [r_lim, trunc_lim] using hk_lim
    · simpa [r, trunc] using hk

/-! ## Varying profile kernels -/

/-- A weak output-law limit for a sequence of profile kernels passes to an
unbounded quadratic profile risk under the same explicit uniform truncation
tail condition as the fixed-kernel theorem.  The finite risks, limiting risk,
and all truncation errors are retained as hypotheses; in particular, kernel
variation and unbounded-loss integrability are never inferred from the
profile parameter limit. -/
theorem profileQuadraticRisk_toReal_tendsto_of_varying_output_weak_of_uniform_tail
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) (E p))
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim (E d) (E p))
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hOutput : Tendsto
      (fun n => profileKernelOutputProbabilityMeasure (K n) (P n)) atTop
        (𝓝 (profileKernelOutputProbabilityMeasure K_lim P_lim)))
    (W : E p →L[ℝ] E p) (θ : E p) (hW : PositiveSemidefinite W)
    (_hfinite : ∀ n, (profileRisk (K n) (P n : Measure (E d))
      (quadraticLoss W θ)) ≠ ∞)
    (_hfinite_lim : (profileRisk K_lim (P_lim : Measure (E d))
      (quadraticLoss W θ)) ≠ ∞)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      |(profileRisk K_lim (P_lim : Measure (E d)) (quadraticLoss W θ)).toReal -
          (profileRisk K_lim (P_lim : Measure (E d))
            (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal| < ε ∧
      ∀ᶠ n in atTop,
        |(profileRisk (K n) (P n : Measure (E d)) (quadraticLoss W θ)).toReal -
          (profileRisk (K n) (P n : Measure (E d))
            (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal| < ε) :
    Tendsto
      (fun n => (profileRisk (K n) (P n : Measure (E d))
        (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk K_lim (P_lim : Measure (E d))
        (quadraticLoss W θ)).toReal)) := by
  let r : ℕ → ℝ := fun n =>
    (profileRisk (K n) (P n : Measure (E d)) (quadraticLoss W θ)).toReal
  let r_lim : ℝ :=
    (profileRisk K_lim (P_lim : Measure (E d)) (quadraticLoss W θ)).toReal
  let trunc : ℕ → ℕ → ℝ := fun k n =>
    (profileRisk (K n) (P n : Measure (E d))
      (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal
  let trunc_lim : ℕ → ℝ := fun k =>
    (profileRisk K_lim (P_lim : Measure (E d))
      (fun z => min (quadraticLoss W θ z) (k : ℝ≥0∞))).toReal
  have htrunc : ∀ k, Tendsto (fun n => trunc k n) atTop (𝓝 (trunc_lim k)) := by
    intro k
    dsimp [trunc, trunc_lim]
    exact quadraticLossTruncBCF_risk_tendsto_of_varying_output_weak
      K K_lim P P_lim hOutput W θ hW k
  have hconv := tendsto_of_uniform_truncation r r_lim trunc trunc_lim htrunc ?_
  · simpa [r, r_lim] using hconv
  · intro ε hε
    obtain ⟨k, hk_lim, hk⟩ := hTail ε hε
    refine ⟨k, ?_, ?_⟩
    · simpa [r_lim, trunc_lim] using hk_lim
    · simpa [r, trunc] using hk

/-- The categorical count CLT supplies the weak output limit used by the
preceding uniform-tail bridge.  The tail and finiteness hypotheses remain
explicit, so this theorem does not promote weak convergence to a quadratic
risk limit by itself. -/
theorem normalizedCategoricalCount_profileQuadraticRisk_toReal_tendsto_of_uniform_tail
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
      (fun n => (profileRisk K (normalizedCategoricalCountLaw q n : Measure (E d))
        (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk K
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d))
        (quadraticLoss W θ)).toReal)) := by
  have hOutput := normalizedCategoricalCount_profileOutputProbabilityMeasure_tendsto
    q K hK A hA
  exact profileQuadraticRisk_toReal_tendsto_of_output_weak_of_uniform_tail
    K (fun n => normalizedCategoricalCountLaw q n)
    (⟨(stdGaussian (E d)).map A,
      (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
      ProbabilityMeasure (E d)) hOutput W θ hW hfinite hfinite_lim hTail

/-! The count specialization with a moving profile kernel leaves its output
law convergence explicit.  This is the direct finite-categorical endpoint for
applications where the privacy profile changes with the sample size. -/

/-- The normalized categorical count laws pass to an unbounded quadratic
profile risk for a varying profile-kernel sequence, provided the complete
output laws converge weakly and the displayed finite and limiting risks have
uniformly small quadratic truncation tails. -/
theorem normalizedCategoricalCount_profileQuadraticRisk_toReal_tendsto_of_varying_output_weak_of_uniform_tail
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
      (fun n => (profileRisk (K n)
        (normalizedCategoricalCountLaw q n : Measure (E d))
        (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((profileRisk K_lim
        (⟨(stdGaussian (E d)).map A,
          (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure (E d))
        (quadraticLoss W θ)).toReal)) := by
  exact profileQuadraticRisk_toReal_tendsto_of_varying_output_weak_of_uniform_tail
    K K_lim (fun n => normalizedCategoricalCountLaw q n)
    (⟨(stdGaussian (E d)).map A,
      (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩ :
      ProbabilityMeasure (E d)) hOutput W θ hW hfinite hfinite_lim hTail


end FormalDP
