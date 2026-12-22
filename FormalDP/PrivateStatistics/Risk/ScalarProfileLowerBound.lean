import FormalDP.Privacy.Profile

/-!
# Scalar profile survival certificates

This file records the event-level lower-bound step in the scalar profile
minimax argument.  It deliberately stops at the survival function: the
subsequent layer-cake/moment argument and truncated-Laplace attainment remain
separate obligations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

variable {κ : ℝ}

/-- A symmetric atomless probability law puts half of its mass on either open
half-line.  The statement is at the `toReal` level so it can be used directly
in profile inequalities. -/
theorem Measure.symmetric_openHalf_toReal_eq_half
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : ∀ A : Set ℝ, MeasurableSet A →
      μ A = μ ((fun z : ℝ => -z) ⁻¹' A))
    (hzero : μ ({0} : Set ℝ) = 0) :
    (μ (Ioi (0 : ℝ))).toReal = (1 / 2 : ℝ) := by
  have hpre : (fun z : ℝ => -z) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
    ext z
    simp only [Set.mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro hz <;> linarith
  have hsym' : μ (Ioi (0 : ℝ)) = μ (Iio 0) := by
    simpa [hpre] using hsym (Ioi (0 : ℝ)) measurableSet_Ioi
  have hIic : Iic (0 : ℝ) = Iio 0 ∪ ({0} : Set ℝ) := by
    ext z
    constructor
    · intro hz
      change z ≤ 0 at hz
      by_cases hzo : z = 0
      · exact Or.inr (by simpa [hzo])
      · exact Or.inl (by simpa [hzo] using lt_of_le_of_ne hz hzo)
    · intro hz
      rcases hz with hz | hz
      · change z < 0 at hz
        exact le_of_lt hz
      · change z = 0 at hz
        simpa [hz]
  have hdis : Disjoint (Iio (0 : ℝ)) ({0} : Set ℝ) := by
    refine Set.disjoint_left.2 ?_
    intro z hzlt hzzero
    change z < 0 at hzlt
    change z = 0 at hzzero
    have : z = 0 := by simpa using hzzero
    linarith [hzlt]
  have hIic_measure : μ (Iic (0 : ℝ)) = μ (Iio 0) := by
    rw [hIic, measure_union hdis (measurableSet_singleton 0), hzero, add_zero]
  have hsum : μ (Ioi (0 : ℝ)) + μ (Iio 0) = μ Set.univ := by
    calc
      μ (Ioi (0 : ℝ)) + μ (Iio 0) =
          μ (Ioi (0 : ℝ)) + μ (Iic 0) := by rw [hIic_measure]
      _ = μ (Ioi (0 : ℝ)) + μ (Ioi (0 : ℝ))ᶜ := by
        rw [compl_Ioi]
      _ = μ Set.univ := measure_add_measure_compl measurableSet_Ioi
  have htop_pos : μ (Ioi (0 : ℝ)) ≠ ∞ := measure_ne_top μ _
  have htop_neg : μ (Iio (0 : ℝ)) ≠ ∞ := measure_ne_top μ _
  have hsum_real :
      (μ (Ioi (0 : ℝ))).toReal + (μ (Iio 0)).toReal = 1 := by
    calc
      (μ (Ioi (0 : ℝ))).toReal + (μ (Iio 0)).toReal =
          (μ (Ioi (0 : ℝ)) + μ (Iio 0)).toReal :=
        (ENNReal.toReal_add htop_pos htop_neg).symm
      _ = (μ Set.univ).toReal := by rw [hsum]
      _ = 1 := by simp
  have hEq : (μ (Iio (0 : ℝ))).toReal =
      (μ (Ioi (0 : ℝ))).toReal := by
    exact congrArg ENNReal.toReal hsym'.symm
  linarith

/-- The half-line profile bound with its actual positive mass. No symmetry
or centering is assumed, as required for the scalar equality case. -/
theorem additiveProfile_survival_lower_bound_of_mass
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    max 0 (((μ (Ioi (0 : ℝ))).toReal - dpProfileDelta κ x) / Real.exp (κ * x)) ≤
      (μ (Ioi x)).toReal := by
  have hprof := K.profile x 0 (Ioi x) measurableSet_Ioi
  rw [hK x, hK 0,
    Measure.map_apply (by fun_prop) measurableSet_Ioi,
    Measure.map_apply (by fun_prop) measurableSet_Ioi] at hprof
  have hprex : (fun z : ℝ => x + z) ⁻¹' Ioi x = Ioi 0 := by
    ext z
    simp only [Set.mem_preimage, mem_Ioi]
    constructor <;> intro hz <;> linarith
  have hpre0 : (fun z : ℝ => (0 : ℝ) + z) ⁻¹' Ioi x = Ioi x := by
    ext z
    simp only [Set.mem_preimage, mem_Ioi, zero_add]
  rw [hprex, hpre0] at hprof
  have htop0 : μ (Ioi (0 : ℝ)) ≠ ∞ := measure_ne_top μ _
  have htopx : μ (Ioi x) ≠ ∞ := measure_ne_top μ _
  have hfactor_top : profileFactor κ (dist x 0) ≠ ∞ := by
    simp [profileFactor]
  have hdefect_top : profileDefect κ (dist x 0) ≠ ∞ := by
    simp [profileDefect]
  have hright_top :
      profileFactor κ (dist x 0) * μ (Ioi x) +
          profileDefect κ (dist x 0) ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨
      ENNReal.mul_ne_top hfactor_top htopx, hdefect_top⟩
  have hreal :
      (μ (Ioi (0 : ℝ))).toReal ≤ Real.exp (κ * x) * (μ (Ioi x)).toReal +
        dpProfileDelta κ x := by
    calc
      (μ (Ioi (0 : ℝ))).toReal ≤ (profileFactor κ (dist x 0) * μ (Ioi x) +
          profileDefect κ (dist x 0)).toReal :=
        (ENNReal.toReal_le_toReal htop0 hright_top).mpr hprof
      _ = Real.exp (κ * x) * (μ (Ioi x)).toReal +
          dpProfileDelta κ x := by
        rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top hfactor_top htopx) hdefect_top,
          ENNReal.toReal_mul]
        rw [show dist x 0 = x by simp [Real.dist_eq, abs_of_nonneg hx]]
        rw [show (profileFactor κ x).toReal = Real.exp (κ * x) by
          simp [profileFactor, ENNReal.toReal_ofReal (Real.exp_pos _).le]]
        rw [show (profileDefect κ x).toReal = dpProfileDelta κ x by
          exact ENNReal.toReal_ofReal (dpProfileDelta_nonneg hκ hκ1 hx)]
  have hbase :
      ((μ (Ioi (0 : ℝ))).toReal - dpProfileDelta κ x) / Real.exp (κ * x) ≤
        (μ (Ioi x)).toReal := by
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith
  exact max_le ENNReal.toReal_nonneg hbase


/-- The balanced half-line specialization used by the symmetric moment bound. -/
theorem additiveProfile_survival_lower_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hhalf : (μ (Ioi (0 : ℝ))).toReal = (1 / 2 : ℝ))
    {x : ℝ} (hx : 0 ≤ x) :
    max 0 ((1 / 2 - dpProfileDelta κ x) / Real.exp (κ * x)) ≤
      (μ (Ioi x)).toReal := by
  simpa only [hhalf] using additiveProfile_survival_lower_bound_of_mass μ K hK hκ hκ1 hx

end FormalDP
