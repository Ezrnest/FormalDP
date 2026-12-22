import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Analysis / SquareRoot

Quadratic paths under a square root admit integrated remainder bounds at zero and away from zero.
-/

section

/-! Scalar square-root quadratic paths used in conditional DQM marginalization. -/
noncomputable section
namespace FormalDP

/-- The positive-base conditional norm path has the expected cross-moment derivative. -/
theorem sqrt_quadratic_hasDerivAt {a b c : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => Real.sqrt (a + 2 * t * c + t ^ 2 * b))
      (c / Real.sqrt a) 0 := by
  have hp : HasDerivAt (fun t : ℝ => a + 2 * t * c + t ^ 2 * b) (2 * c) 0 := by
    convert! ((hasDerivAt_const (0 : ℝ) a).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const b) using 1
    simp
  have hs := hp.sqrt (by simpa using ha.ne')
  convert! hs using 1
  simp
  ring

/-- On a zero base with zero tangent energy, the path is constant rather than singular. -/
theorem sqrt_quadratic_zero_hasDerivAt :
    HasDerivAt (fun t : ℝ => Real.sqrt (0 + 2 * t * 0 + t ^ 2 * 0)) 0 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- The zero-base branch is differentiable when its perturbation energy also vanishes. -/
theorem sqrt_quadratic_hasDerivAt_of_support {a b c : ℝ} (ha : 0 ≤ a)
    (hc : c ^ 2 ≤ a * b) (hzero : a = 0 → b = 0) :
    HasDerivAt (fun t : ℝ => Real.sqrt (a + 2 * t * c + t ^ 2 * b))
      (c / Real.sqrt a) 0 := by
  by_cases hz : a = 0
  · have hb := hzero hz
    have hc0 : c = 0 := by
      rw [hz, zero_mul] at hc
      exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))
    subst a b c
    simpa using sqrt_quadratic_zero_hasDerivAt
  · exact sqrt_quadratic_hasDerivAt (lt_of_le_of_ne ha (Ne.symm hz))

/-- Cauchy–Schwarz of the moments gives a uniform reverse-triangle bound. -/
theorem sqrt_quadratic_reverse_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (t : ℝ) :
    |Real.sqrt (a + 2 * t * c + t ^ 2 * b) - Real.sqrt a| ≤ |t| * Real.sqrt b := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hna := Real.sqrt_nonneg a
  have hnb := Real.sqrt_nonneg b
  have hc' : |c| ≤ Real.sqrt a * Real.sqrt b :=
    le_of_sq_le_sq (by simpa only [sq_abs, mul_pow, hsa, hsb] using hc)
      (mul_nonneg hna hnb)
  have ht := mul_le_mul_of_nonneg_left hc' (abs_nonneg t)
  rw [← abs_mul] at ht
  have ht1 := (abs_le.mp ht).1
  have ht2 := (abs_le.mp ht).2
  have hlo : (Real.sqrt a - |t| * Real.sqrt b) ^ 2 ≤ a + 2 * t * c + t ^ 2 * b := by
    nlinarith [sq_abs t]
  have hhi : a + 2 * t * c + t ^ 2 * b ≤ (Real.sqrt a + |t| * Real.sqrt b) ^ 2 := by
    nlinarith [sq_abs t]
  have hq : 0 ≤ a + 2 * t * c + t ^ 2 * b := (sq_nonneg _).trans hlo
  have hs := Real.sq_sqrt hq
  have hu := mul_nonneg (abs_nonneg t) hnb
  have hU : Real.sqrt (a + 2 * t * c + t ^ 2 * b) ≤ Real.sqrt a + |t| * Real.sqrt b :=
    le_of_sq_le_sq (hs.le.trans hhi) (add_nonneg hna hu)
  have hL : Real.sqrt a - |t| * Real.sqrt b ≤ Real.sqrt (a + 2 * t * c + t ^ 2 * b) :=
    le_of_sq_le_sq (hlo.trans_eq hs.symm) (Real.sqrt_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The candidate derivative has energy bounded by the perturbation second moment. -/
theorem sqrt_quadratic_tangent_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) : |c / Real.sqrt a| ≤ Real.sqrt b := by
  by_cases hz : a = 0
  · simp [hz, Real.sqrt_nonneg b]
  · have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm hz))
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact le_of_sq_le_sq (by simpa only [sq_abs, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_comm] using hc) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- A uniform linear envelope for the remainder, suitable for later dominated convergence. -/
theorem sqrt_quadratic_remainder_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (t : ℝ) :
    |Real.sqrt (a + 2 * t * c + t ^ 2 * b) - Real.sqrt a - t * (c / Real.sqrt a)| ≤
      2 * |t| * Real.sqrt b := by
  calc
    _ ≤ |Real.sqrt (a + 2 * t * c + t ^ 2 * b) - Real.sqrt a| + |t * (c / Real.sqrt a)| :=
      abs_sub _ _
    _ ≤ |t| * Real.sqrt b + |t| * Real.sqrt b := by
      apply add_le_add (sqrt_quadratic_reverse_triangle ha hb hc t)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (sqrt_quadratic_tangent_bound ha hb hc) (abs_nonneg t)
    _ = _ := by ring

/-- After division by the increment, the squared remainder is dominated by 4b. -/
theorem sqrt_quadratic_normalized_remainder_sq_le {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) {t : ℝ} (ht : t ≠ 0) :
    ((Real.sqrt (a + 2 * t * c + t ^ 2 * b) - Real.sqrt a - t * (c / Real.sqrt a)) / t) ^ 2 ≤
      4 * b := by
  have hbound := sqrt_quadratic_remainder_bound ha hb hc t
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * |t| * Real.sqrt b)).mpr hbound
  simp only [sq_abs, mul_pow, Real.sq_sqrt hb] at hsq
  rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero ht)]
  nlinarith

end FormalDP
end

end

section

/-! Integrated quadratic-path remainders for the marginal DQM proof (`lem:markov-dqm`). -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP

/-- The normalized squared scalar remainder tends to zero, including a zero base. -/
theorem sqrt_quadratic_normalized_remainder_tendsto {a b c : ℝ} (ha : 0 ≤ a)
    (hc : c ^ 2 ≤ a * b) (hz : a = 0 → b = 0) :
    Tendsto (fun t : ℝ =>
      ((Real.sqrt (a + 2 * t * c + t ^ 2 * b) - Real.sqrt a -
        t * (c / Real.sqrt a)) / t) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have hd := (sqrt_quadratic_hasDerivAt_of_support ha hc hz).tendsto_slope
  have he := (hd.sub (tendsto_const_nhds (x := c / Real.sqrt a))).pow 2
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0)] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp only [slope, vsub_eq_sub, sub_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    add_zero, smul_eq_mul]
  congr 1
  field_simp [ht0]
  ring_nf

/-- Integrable tangent energy dominates the squared normalized remainder uniformly in t. -/
theorem integral_sqrt_quadratic_normalized_remainder_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b c : X → ℝ}
    (ha_meas : AEMeasurable a μ) (hb_meas : AEMeasurable b μ)
    (hc_meas : AEMeasurable c μ) (hb_int : Integrable b μ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hb : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hc : ∀ᵐ x ∂μ, c x ^ 2 ≤ a x * b x)
    (hz : ∀ᵐ x ∂μ, a x = 0 → b x = 0) :
    Tendsto (fun t : ℝ => ∫ x,
      ((Real.sqrt (a x + 2 * t * c x + t ^ 2 * b x) - Real.sqrt (a x) -
        t * (c x / Real.sqrt (a x))) / t) ^ 2 ∂μ) (𝓝[≠] 0) (𝓝 0) := by
  have hm (t : ℝ) : AEStronglyMeasurable (fun x =>
      ((Real.sqrt (a x + 2 * t * c x + t ^ 2 * b x) - Real.sqrt (a x) -
        t * (c x / Real.sqrt (a x))) / t) ^ 2) μ := by
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ x ∂μ,
      ‖((Real.sqrt (a x + 2 * t * c x + t ^ 2 * b x) - Real.sqrt (a x) -
        t * (c x / Real.sqrt (a x))) / t) ^ 2‖ ≤ 4 * b x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ha, hb, hc] with x hax hbx hcx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sqrt_quadratic_normalized_remainder_sq_le hax hbx hcx ht
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun x => 4 * b x)
    (Filter.Eventually.of_forall hm) hbound (hb_int.const_mul 4)
    (show ∀ᵐ x ∂μ, Tendsto (fun t : ℝ =>
      ((Real.sqrt (a x + 2 * t * c x + t ^ 2 * b x) - Real.sqrt (a x) -
        t * (c x / Real.sqrt (a x))) / t) ^ 2) (𝓝[≠] 0) (𝓝 (0 : ℝ)) from by
      filter_upwards [ha, hc, hz] with x hax hcx hzx
      exact sqrt_quadratic_normalized_remainder_tendsto hax hcx hzx)
  simpa using hlim

end FormalDP
end

end
