import FormalDP.PrivateStatistics.Risk.CountProfile

/-!
# PrivateStatistics / ProfileWeakConvergence

Weak convergence for a sequence of profile kernels is separated into the two
continuity inputs that are actually needed: convergence of every output fiber
and weak convergence of the input laws.  The profile inequalities provide a
uniform bounded-Lipschitz constant for the input lifts; they do not construct
the fiberwise convergence hypothesis.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter BoundedContinuousFunction
open scoped Topology ENNReal BoundedContinuousFunction NNReal RealInnerProductSpace

namespace FormalDP

variable {d : ℕ} {Z : Type*}

variable [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]

private theorem profileWeak_integral_test_norm_le
    {κ : ℝ} (K : ProfileKernel κ (E d) Z) (F : Z →ᵇ ℝ) (x : E d) :
    ‖∫ z, F z ∂K.kernel x‖ ≤ ‖F‖ := by
  have h := norm_integral_le_of_norm_le_const
    (μ := K.kernel x)
    (Filter.Eventually.of_forall (fun z => F.norm_coe_le_norm z))
  simpa using h

private theorem profileWeak_lift_norm_le
    {κ : ℝ} (K : ProfileKernel κ (E d) Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (F : Z →ᵇ ℝ) :
    ‖K.boundedLipschitzLift hκ hκ1 F‖ ≤ ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro x
  simpa [ProfileKernel.boundedLipschitzLift_apply] using
    profileWeak_integral_test_norm_le K F x

private theorem profileWeak_fiber_integral_tendsto
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim (E d) Z)
    (hfiber : ∀ x : E d,
      Tendsto (β := ProbabilityMeasure Z)
        (fun n =>
          (⟨(K n).kernel x, by infer_instance⟩ : ProbabilityMeasure Z))
        atTop
        (𝓝 (⟨K_lim.kernel x, by infer_instance⟩ : ProbabilityMeasure Z)))
    (F : Z →ᵇ ℝ) :
    ∀ x : E d,
      Tendsto
        (fun n => ∫ z, F z ∂(K n).kernel x)
        atTop
        (𝓝 (∫ z, F z ∂K_lim.kernel x)) := by
  intro x
  exact MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hfiber x) F

/-! ## Varying profile kernels -/

/-- Weak convergence of input laws and pointwise weak convergence of the
profile fibers imply weak convergence of the bind laws.  The fiberwise
convergence is an explicit hypothesis: the event-wise profile inequalities
only supply the uniform bounded-Lipschitz modulus in the input variable.

The output topology is the canonical topology on probability measures induced
by bounded continuous tests.  It is written explicitly below because Lean's
instance elaborator does not always recover this topology from a bundled
`BorelSpace` while elaborating a theorem parameter. -/
theorem profileKernelOutputProbabilityMeasure_tendsto_of_varying_kernel
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim (E d) Z)
    (hκ : ∀ n, 0 ≤ κ n) (hκ1 : ∀ n, κ n ≤ 1)
    (hκ_lim : 0 ≤ κ_lim) (hκ_lim1 : κ_lim ≤ 1)
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hP : Tendsto P atTop (𝓝 P_lim))
    (hfiber : ∀ x : E d,
      Tendsto (β := ProbabilityMeasure Z)
        (fun n =>
          (⟨(K n).kernel x, by infer_instance⟩ : ProbabilityMeasure Z))
        atTop
        (@nhds (ProbabilityMeasure Z) ProbabilityMeasure.instTopologicalSpace
          (⟨K_lim.kernel x, by infer_instance⟩ : ProbabilityMeasure Z))) :
    Tendsto (β := ProbabilityMeasure Z)
      (fun n => profileKernelOutputProbabilityMeasure (K n) (P n)) atTop
      (@nhds (ProbabilityMeasure Z) ProbabilityMeasure.instTopologicalSpace
        (profileKernelOutputProbabilityMeasure K_lim P_lim)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hbounded hlip
  obtain ⟨L, hL⟩ := hlip
  let F : Z →ᵇ ℝ :=
    BoundedContinuousFunction.mk (ContinuousMap.mk f hL.continuous) hbounded
  have hF : (F : Z → ℝ) = f := by
    rfl
  let G : ∀ n, E d →ᵇ ℝ := fun n =>
    (K n).boundedLipschitzLift (hκ n) (hκ1 n) F
  let G_lim : E d →ᵇ ℝ :=
    K_lim.boundedLipschitzLift hκ_lim hκ_lim1 F
  let C : ℝ := 1 + 2 * ‖F‖ * Real.exp 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  let H : ∀ n, E d →ᵇ ℝ := fun n => (C⁻¹ : ℝ) • G n
  have hGnorm (n : ℕ) : ‖G n‖ ≤ ‖F‖ := by
    dsimp [G]
    exact profileWeak_lift_norm_le (K n) (hκ n) (hκ1 n) F
  have hHnorm (n : ℕ) : ‖H n‖ ≤ 1 := by
    have hGn : ‖G n‖ ≤ C :=
      (hGnorm n).trans (by
        dsimp [C]
        have hmul : ‖F‖ ≤ 2 * ‖F‖ * Real.exp 1 := by
          calc
            ‖F‖ ≤ 2 * ‖F‖ := by nlinarith [norm_nonneg F]
            _ = (2 * ‖F‖) * 1 := by ring
            _ ≤ (2 * ‖F‖) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp (by norm_num))
                (by positivity)
            _ = 2 * ‖F‖ * Real.exp 1 := by ring
        linarith)
    have hdiv : C⁻¹ * ‖G n‖ ≤ 1 := by
      apply (inv_mul_le_iff₀ hC).2
      simpa using hGn
    change ‖(C⁻¹ : ℝ) • G n‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC)]
    exact hdiv
  have hHLip (n : ℕ) : LipschitzWith (1 : NNReal) (H n) := by
    have hGn := (K n).boundedLipschitzLift_lipschitzWith (hκ n) (hκ1 n) F
    have hLnonneg : 0 ≤ 2 * ‖F‖ * Real.exp 1 := by positivity
    have hcoef : C⁻¹ * (2 * ‖F‖ * Real.exp 1) ≤ 1 := by
      apply (inv_mul_le_iff₀ hC).2
      dsimp [C]
      linarith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (H n x) (H n y) ≤ (1 : ℝ) * dist x y
    change dist ((C⁻¹ : ℝ) • G n x) ((C⁻¹ : ℝ) • G n y) ≤ (1 : ℝ) * dist x y
    change dist (C⁻¹ * G n x) (C⁻¹ * G n y) ≤ (1 : ℝ) * dist x y
    rw [Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hC)]
    have hxy := hGn.dist_le_mul x y
    rw [Real.dist_eq] at hxy
    calc
      C⁻¹ * |G n x - G n y| ≤
          C⁻¹ * ((2 * ‖F‖ * Real.exp 1) * dist x y) :=
        mul_le_mul_of_nonneg_left hxy (le_of_lt (inv_pos.mpr hC))
      _ = (C⁻¹ * (2 * ‖F‖ * Real.exp 1)) * dist x y := by ring
      _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right hcoef dist_nonneg
  have hscale_point (n : ℕ) (x : E d) : G n x = C * H n x := by
    change G n x = C * ((C⁻¹ : ℝ) • G n) x
    rw [BoundedContinuousFunction.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hC]
  have hscale (n : ℕ) (R : ProbabilityMeasure (E d)) :
      (∫ x, G n x ∂(R : Measure (E d))) =
        C * ∫ x, H n x ∂(R : Measure (E d)) := by
    calc
      (∫ x, G n x ∂(R : Measure (E d))) =
          ∫ x, C * H n x ∂(R : Measure (E d)) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (hscale_point n)
      _ = C * ∫ x, H n x ∂(R : Measure (E d)) := integral_const_mul _ _
  have hInputBound (n : ℕ) :
      |(∫ x, G n x ∂(P n : Measure (E d))) -
          ∫ x, G n x ∂(P_lim : Measure (E d))| ≤
        C * boundedLipschitzDist (P n) P_lim := by
    have hdist := unitBoundedLipschitz_integral_le_dist (P n) P_lim
      (⟨H n, hHnorm n, hHLip n⟩ : UnitBoundedLipschitz (E d))
    have hdist' :
        |(∫ x, H n x ∂(P n : Measure (E d))) -
          ∫ x, H n x ∂(P_lim : Measure (E d))| ≤
        boundedLipschitzDist (P n) P_lim := by
      exact hdist
    rw [hscale n (P n), hscale n P_lim]
    calc
      |C * ∫ x, H n x ∂(P n : Measure (E d)) -
          C * ∫ x, H n x ∂(P_lim : Measure (E d))| =
          |C * ((∫ x, H n x ∂(P n : Measure (E d))) -
            ∫ x, H n x ∂(P_lim : Measure (E d)))| := by
              congr 1
              ring
      _ = C * |(∫ x, H n x ∂(P n : Measure (E d))) -
          ∫ x, H n x ∂(P_lim : Measure (E d))| := by
            rw [abs_mul, abs_of_pos hC]
      _ ≤ C * boundedLipschitzDist (P n) P_lim :=
        mul_le_mul_of_nonneg_left hdist' (le_of_lt hC)
  have hbd : Tendsto (fun n => boundedLipschitzDist (P n) P_lim)
      atTop (𝓝 0) := boundedLipschitzDist_tendsto_zero P P_lim hP
  have hInput :
      Tendsto
        (fun n =>
          (∫ x, G n x ∂(P n : Measure (E d))) -
            ∫ x, G n x ∂(P_lim : Measure (E d)))
        atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · exact hInputBound
    · simpa using hbd.const_mul C
  have hFixed :
      Tendsto (fun n => ∫ x, G n x ∂(P_lim : Measure (E d))) atTop
        (𝓝 (∫ x, G_lim x ∂(P_lim : Measure (E d)))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : E d => ‖F‖)
    · intro n
      exact (G n).continuous.aestronglyMeasurable
    · exact integrable_const ‖F‖
    · intro n
      exact Filter.Eventually.of_forall (fun x => by
        exact ((G n).norm_coe_le_norm x).trans (hGnorm n))
    · filter_upwards [] with x
      simpa [G, G_lim, ProfileKernel.boundedLipschitzLift_apply] using
        profileWeak_fiber_integral_tendsto K K_lim hfiber F x
  have hInputFixed :
      Tendsto (fun n => ∫ x, G n x ∂(P n : Measure (E d))) atTop
        (𝓝 (∫ x, G_lim x ∂(P_lim : Measure (E d)))) := by
    have hsum := hInput.add hFixed
    simpa only [sub_add_cancel, zero_add] using hsum
  have hEq (n : ℕ) :
      (∫ z, f z ∂(profileKernelOutputProbabilityMeasure (K n) (P n) :
        Measure Z)) = ∫ x, G n x ∂(P n : Measure (E d)) := by
    rw [profileKernelOutputProbabilityMeasure_coe]
    simpa [G, hF] using
      (K n).boundedLipschitzLift_integral_eq (hκ n) (hκ1 n) F (P n)
  have hEq_lim :
      (∫ z, f z ∂(profileKernelOutputProbabilityMeasure K_lim P_lim :
        Measure Z)) = ∫ x, G_lim x ∂(P_lim : Measure (E d)) := by
    rw [profileKernelOutputProbabilityMeasure_coe]
    simpa [G_lim, hF] using
      K_lim.boundedLipschitzLift_integral_eq hκ_lim hκ_lim1 F P_lim
  rw [hEq_lim]
  apply hInputFixed.congr'
  exact Filter.Eventually.of_forall (fun n => (hEq n).symm)

end FormalDP
