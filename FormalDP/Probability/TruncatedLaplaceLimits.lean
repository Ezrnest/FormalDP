import FormalDP.Probability.TruncatedLaplace
import FormalDP.Probability.UniformInterval
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Limits for truncated Laplace moments

The finite-support law is the release law used by the approximate-DP
construction. This file records its moment limits and the zero-rate density
limit to a uniform law. Budget-specific parameter limits belong to the paper
layer; actual weak convergence is in `TruncatedLaplaceWeakConvergence`.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace FormalDP

/-- The dimensionless second-moment profile of a truncated Laplace law. -/
def truncatedLaplaceMomentProfile (t : ℝ) : ℝ :=
  (2 - Real.exp (-t) * (t ^ 2 + 2 * t + 2)) / (1 - Real.exp (-t))

/-- At fixed positive decay, the centred truncated-Laplace second moment
converges to the untruncated Laplace variance as the support radius diverges.
The sequence form makes the required positivity and divergence of radii
explicit, so no hidden division by a possibly invalid radius is used. -/
theorem truncatedLaplaceLaw_integral_sq_tendsto_of_tendsto
    (κ : ℝ) (hκ : 0 < κ) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) :
    Tendsto
      (fun n => ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ (L n))
      atTop (𝓝 (2 / κ ^ 2)) := by
  have hκL : Tendsto (fun n => κ * L n) atTop atTop :=
    hL.const_mul_atTop hκ
  have hzero : Tendsto (fun n => Real.exp (-(κ * L n))) atTop (𝓝 0) := by
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hκL
  have hquad : Tendsto
      (fun n => Real.exp (-(κ * L n)) *
        ((κ * L n) ^ 2 + 2 * (κ * L n) + 2))
      atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hκL
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hκL
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hκL
    have hsum := h2.add ((h1.const_mul 2).add (h0.const_mul 2))
    convert hsum using 1 <;> simp [Function.comp_def] <;> ring
  have hnum : Tendsto
      (fun n => 2 - Real.exp (-(κ * L n)) *
        ((κ * L n) ^ 2 + 2 * (κ * L n) + 2))
      atTop (𝓝 (2 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hquad)
  have hden : Tendsto
      (fun n => κ ^ 2 * (1 - Real.exp (-(κ * L n))))
      atTop (𝓝 (κ ^ 2)) := by
    have hone : Tendsto (fun n => 1 - Real.exp (-(κ * L n))) atTop (𝓝 1) :=
      by
        simpa using
          ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hzero)
    simpa using (tendsto_const_nhds.mul hone)
  have hratio : Tendsto
      (fun n =>
        (2 - Real.exp (-(κ * L n)) *
          ((κ * L n) ^ 2 + 2 * (κ * L n) + 2)) /
          (κ ^ 2 * (1 - Real.exp (-(κ * L n)))))
      atTop (𝓝 (2 / κ ^ 2)) := by
    exact hnum.div hden (by positivity)
  refine hratio.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  rw [truncatedLaplaceLaw_integral_sq κ (L n) hκ hn]
  rw [show -(κ * L n) = -κ * L n by ring]

/-- The same endpoint is stable when both the decay rate and the support
radius vary: a positive limiting decay rate and diverging radii give the
second moment `2 / κ²`. -/
theorem truncatedLaplaceLaw_integral_sq_tendsto_of_rate_tendsto
    (κ : ℝ) (hκ : 0 < κ) (κseq L : ℕ → ℝ)
    (hκseq : Tendsto κseq atTop (𝓝 κ))
    (hL : Tendsto L atTop atTop) :
    Tendsto
      (fun n => ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (κseq n) (L n))
      atTop (𝓝 (2 / κ ^ 2)) := by
  have hκevent : ∀ᶠ n in atTop, κ / 2 ≤ κseq n :=
    hκseq.eventually (eventually_ge_nhds (by linarith : κ / 2 < κ))
  have hκposseq : ∀ᶠ n in atTop, 0 < κseq n := by
    filter_upwards [hκevent] with n hn
    exact lt_of_lt_of_le (by linarith) hn
  have hκL_lower : Tendsto (fun n => (κ / 2) * L n) atTop atTop :=
    hL.const_mul_atTop (by linarith)
  have hL_nonneg : ∀ᶠ n in atTop, 0 ≤ L n :=
    hL.eventually (eventually_ge_atTop (0 : ℝ))
  have hκL_bound : ∀ᶠ n in atTop,
      (κ / 2) * L n ≤ κseq n * L n := by
    filter_upwards [hκevent, hL_nonneg] with n hnκ hnL
    exact mul_le_mul_of_nonneg_right hnκ hnL
  have hκL : Tendsto (fun n => κseq n * L n) atTop atTop :=
    tendsto_atTop_mono' atTop hκL_bound hκL_lower
  have hzero : Tendsto (fun n => Real.exp (-(κseq n * L n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hκL
  have hquad : Tendsto
      (fun n => Real.exp (-(κseq n * L n)) *
        ((κseq n * L n) ^ 2 + 2 * (κseq n * L n) + 2))
      atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hκL
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hκL
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hκL
    have hsum := h2.add ((h1.const_mul 2).add (h0.const_mul 2))
    convert hsum using 1 <;> simp <;> ring
  have hnum : Tendsto
      (fun n => 2 - Real.exp (-(κseq n * L n)) *
        ((κseq n * L n) ^ 2 + 2 * (κseq n * L n) + 2))
      atTop (𝓝 (2 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hquad)
  have hκsq : Tendsto (fun n => (κseq n) ^ 2) atTop (𝓝 (κ ^ 2)) :=
    hκseq.pow 2
  have hone : Tendsto (fun n => 1 - Real.exp (-(κseq n * L n))) atTop (𝓝 1) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hzero)
  have hden : Tendsto
      (fun n => (κseq n) ^ 2 * (1 - Real.exp (-(κseq n * L n))))
      atTop (𝓝 (κ ^ 2)) := by
    simpa using hκsq.mul hone
  have hratio : Tendsto
      (fun n =>
        (2 - Real.exp (-(κseq n * L n)) *
          ((κseq n * L n) ^ 2 + 2 * (κseq n * L n) + 2)) /
          ((κseq n) ^ 2 * (1 - Real.exp (-(κseq n * L n)))))
      atTop (𝓝 (2 / κ ^ 2)) := by
    exact hnum.div hden (by positivity)
  refine hratio.congr' ?_
  filter_upwards [hκposseq, hL.eventually (eventually_gt_atTop (0 : ℝ))] with n hnκ hnL
  rw [truncatedLaplaceLaw_integral_sq (κseq n) (L n) hnκ hnL]
  rw [show -(κseq n * L n) = -κseq n * L n by ring]

/-- A scaled second-moment transfer principle.  Once the product
`κₙLₙ` and the ratio `κₙ/γₙ` have limits, the normalized moment follows by
continuity of the explicit finite-radius formula. -/
theorem truncatedLaplaceLaw_scaled_integral_sq_tendsto
    (κseq γseq Lseq : ℕ → ℝ) (t c : ℝ)
    (hκ : ∀ᶠ n in atTop, 0 < κseq n)
    (hγ : ∀ᶠ n in atTop, γseq n ≠ 0)
    (hL : ∀ᶠ n in atTop, 0 < Lseq n)
    (hprod : Tendsto (fun n => κseq n * Lseq n) atTop (𝓝 t))
    (hratio : Tendsto (fun n => κseq n / γseq n) atTop (𝓝 c))
    (ht : 0 < t) (hc : c ≠ 0) :
    Tendsto
      (fun n => (γseq n) ^ 2 *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (κseq n) (Lseq n)))
      atTop (𝓝 (truncatedLaplaceMomentProfile t / c ^ 2)) := by
  have hnum : Tendsto
      (fun n => 2 - Real.exp (-(κseq n * Lseq n)) *
        ((κseq n * Lseq n) ^ 2 + 2 * (κseq n * Lseq n) + 2))
      atTop (𝓝 (2 - Real.exp (-t) * (t ^ 2 + 2 * t + 2))) := by
    have hf : Continuous (fun x : ℝ =>
        2 - Real.exp (-x) * (x ^ 2 + 2 * x + 2)) := by fun_prop
    have hcomp := hf.continuousAt.tendsto.comp hprod
    apply Filter.Tendsto.congr' ?_ hcomp
    filter_upwards [] with n
    dsimp
  have hden0 : Tendsto
      (fun n => 1 - Real.exp (-(κseq n * Lseq n))) atTop
        (𝓝 (1 - Real.exp (-t))) := by
    have hf : Continuous (fun x : ℝ => 1 - Real.exp (-x)) := by fun_prop
    have hcomp := hf.continuousAt.tendsto.comp hprod
    apply Filter.Tendsto.congr' ?_ hcomp
    filter_upwards [] with n
    dsimp
  have hden : Tendsto
      (fun n => (κseq n / γseq n) ^ 2 *
        (1 - Real.exp (-(κseq n * Lseq n)))) atTop
        (𝓝 (c ^ 2 * (1 - Real.exp (-t)))) := by
    exact (hratio.pow 2).mul hden0
  have hden_ne : c ^ 2 * (1 - Real.exp (-t)) ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero 2 hc)
    have hexp : Real.exp (-t) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hquot : Tendsto
      (fun n =>
        (2 - Real.exp (-(κseq n * Lseq n)) *
          ((κseq n * Lseq n) ^ 2 + 2 * (κseq n * Lseq n) + 2)) /
          ((κseq n / γseq n) ^ 2 *
            (1 - Real.exp (-(κseq n * Lseq n)))))
      atTop (𝓝 (truncatedLaplaceMomentProfile t / c ^ 2)) := by
    have h := hnum.div hden hden_ne
    have hlimval :
        (2 - Real.exp (-t) * (t ^ 2 + 2 * t + 2)) /
            (c ^ 2 * (1 - Real.exp (-t))) =
          truncatedLaplaceMomentProfile t / c ^ 2 := by
      unfold truncatedLaplaceMomentProfile
      field_simp [hden_ne]
    rw [hlimval] at h
    exact h
  apply Filter.Tendsto.congr' ?_ hquot
  filter_upwards [hκ, hγ, hL] with n hκn hγn hLn
  rw [truncatedLaplaceLaw_integral_sq (κseq n) (Lseq n) hκn hLn]
  have hκn0 : κseq n ≠ 0 := ne_of_gt hκn
  have htn : 0 < κseq n * Lseq n := mul_pos hκn hLn
  have hstrip : 0 < 1 - Real.exp (-(κseq n * Lseq n)) := by
    have hexp : Real.exp (-(κseq n * Lseq n)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  field_simp [hγn, hκn0, hstrip.ne']

end FormalDP

namespace FormalDP

open Set

/-! ## The zero-rate, finite-radius endpoint -/

/-- The exponential quotient entering the truncated-Laplace normalizer has
limit one at the zero-rate endpoint. -/
theorem truncatedLaplace_exp_ratio_tendsto_one :
    Tendsto (fun t : ℝ => t / (1 - Real.exp (-t))) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg).exp).const_sub 1
  have hslope := hderiv.tendsto_slope_zero
  have hbase : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t)
      (𝓝[≠] 0) (𝓝 1) := by
    convert hslope using 1
    funext t
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  simpa only [inv_div, inv_inv, inv_one] using
    hbase.inv₀ (by norm_num : (1 : ℝ) ≠ 0)

/-- If the decay rate tends to zero while the positive support radii converge
to `L₀`, the actual finite-radius normalizer converges to the uniform density
normalizer `1/(2L₀)`. -/
theorem truncatedLaplaceNormalizer_tendsto_zero
    {L₀ : ℝ} (hL₀ : 0 < L₀) (r L : ℕ → ℝ)
    (hr_pos : ∀ n, 0 < r n) (hL_pos : ∀ n, 0 < L n)
    (hr : Tendsto r atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 L₀)) :
    Tendsto (fun n => truncatedLaplaceNormalizer (r n) (L n)) atTop
      (𝓝 (1 / (2 * L₀))) := by
  have hprod : Tendsto (fun n => r n * L n) atTop (𝓝 0) := by
    simpa using hr.mul hL
  have hprod_ne : ∀ᶠ n in atTop, r n * L n ≠ 0 :=
    Filter.Eventually.of_forall (fun n => (mul_pos (hr_pos n) (hL_pos n)).ne')
  have hprodWithin : Tendsto (fun n => r n * L n) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hprod, hprod_ne⟩
  have hratio : Tendsto (fun n => (r n * L n) /
      (1 - Real.exp (-(r n * L n)))) atTop (𝓝 1) :=
    truncatedLaplace_exp_ratio_tendsto_one.comp hprodWithin
  have hfactor : Tendsto (fun n => (2 * L n)⁻¹) atTop
      (𝓝 ((2 * L₀)⁻¹)) := by
    have htwo : Tendsto (fun n => 2 * L n) atTop (𝓝 (2 * L₀)) := by
      simpa using (tendsto_const_nhds.mul hL)
    exact htwo.inv₀ (by positivity)
  have hlim : Tendsto (fun n => (2 * L n)⁻¹ *
      ((r n * L n) / (1 - Real.exp (-(r n * L n))))) atTop
      (𝓝 ((2 * L₀)⁻¹)) := by
    simpa using hfactor.mul hratio
  have heq : (fun n => (2 * L n)⁻¹ *
      ((r n * L n) / (1 - Real.exp (-(r n * L n))))) =ᶠ[atTop]
      (fun n => truncatedLaplaceNormalizer (r n) (L n)) := by
    filter_upwards [Filter.Eventually.of_forall hL_pos] with n hnL
    unfold truncatedLaplaceNormalizer
    have ht : 0 < r n * L n := mul_pos (hr_pos n) hnL
    have hden : 1 - Real.exp (-(r n * L n)) ≠ 0 := by
      have he : Real.exp (-(r n * L n)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    field_simp [hden, (ne_of_gt hnL)]
  convert hlim.congr' heq using 1
  ring

/-- Away from the two moving support endpoints, the finite truncated-Laplace
density converges pointwise to the uniform density on `[-L₀,L₀]`. -/
theorem truncatedLaplacePDF_tendsto_uniformRadiusPDF
    {L₀ x : ℝ} (hL₀ : 0 < L₀) (r L : ℕ → ℝ)
    (hr_pos : ∀ n, 0 < r n) (hL_pos : ∀ n, 0 < L n)
    (hr : Tendsto r atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 L₀))
    (hxneg : x ≠ -L₀) (hxpos : x ≠ L₀) :
    Tendsto (fun n => truncatedLaplacePDF (r n) (L n) x) atTop
    (𝓝 (uniformRadiusPDF L₀ x)) := by
  have hnorm : Tendsto (fun n => truncatedLaplaceNormalizer (r n) (L n))
      atTop (𝓝 (1 / (2 * L₀))) :=
    truncatedLaplaceNormalizer_tendsto_zero hL₀ r L hr_pos hL_pos hr hL
  have hweight : Tendsto (fun n => Real.exp (-(r n * |x|)))
      atTop (𝓝 1) := by
    have hrx : Tendsto (fun n => r n * |x|) atTop (𝓝 0) := by
      simpa using hr.mul_const |x|
    have hexp := (Real.continuous_exp.continuousAt.tendsto.comp hrx.neg)
    simpa [Function.comp_def] using hexp
  have hinside : Tendsto
      (fun n => truncatedLaplaceNormalizer (r n) (L n) *
        Real.exp (-(r n * |x|))) atTop
      (𝓝 (1 / (2 * L₀))) := by
    simpa using hnorm.mul hweight
  by_cases hleft : x < -L₀
  · have hev : ∀ᶠ n in atTop, L n < -x :=
      hL.eventually (Iio_mem_nhds (by linarith : L₀ < -x))
    have hout : ∀ᶠ n in atTop, x ∉ Set.Icc (-L n) (L n) := by
      filter_upwards [hev] with n hn hmem
      exact (not_le_of_gt hn) (by linarith [hmem.1])
    have htarget : x ∉ Set.Icc (-L₀) L₀ := by
      intro hmem
      exact (not_le_of_gt hleft) hmem.1
    have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds
    have hz := hzero.congr' (show
        (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop]
          (fun n => truncatedLaplacePDF (r n) (L n) x) by
      filter_upwards [hout] with n hn
      simp [truncatedLaplacePDF, hn])
    simpa [uniformRadiusPDF, htarget] using hz
  · have hleft' : -L₀ < x :=
      lt_of_le_of_ne (le_of_not_gt hleft) (Ne.symm hxneg)
    by_cases hright : L₀ < x
    · have hev : ∀ᶠ n in atTop, L n < x :=
        hL.eventually (Iio_mem_nhds hright)
      have hout : ∀ᶠ n in atTop, x ∉ Set.Icc (-L n) (L n) := by
        filter_upwards [hev] with n hn hmem
        exact (not_le_of_gt hn) hmem.2
      have htarget : x ∉ Set.Icc (-L₀) L₀ := by
        intro hmem
        exact (not_le_of_gt hright) hmem.2
      have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds
      have hz := hzero.congr' (show
          (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop]
            (fun n => truncatedLaplacePDF (r n) (L n) x) by
        filter_upwards [hout] with n hn
        simp [truncatedLaplacePDF, hn])
      simpa [uniformRadiusPDF, htarget] using hz
    · have hright' : x < L₀ :=
        lt_of_le_of_ne (le_of_not_gt hright) hxpos
      have hevleft : ∀ᶠ n in atTop, -x < L n :=
        hL.eventually (Ioi_mem_nhds (by linarith))
      have hevright : ∀ᶠ n in atTop, x < L n :=
        hL.eventually (Ioi_mem_nhds hright')
      have hin : ∀ᶠ n in atTop, x ∈ Set.Icc (-L n) (L n) := by
        filter_upwards [hevleft, hevright] with n hnleft hnright
        constructor <;> linarith
      have htarget : x ∈ Set.Icc (-L₀) L₀ := by
        constructor <;> linarith
      have hconv := hinside.congr' (show
          (fun n => truncatedLaplaceNormalizer (r n) (L n) *
            Real.exp (-(r n * |x|))) =ᶠ[atTop]
            (fun n => truncatedLaplacePDF (r n) (L n) x) by
          filter_upwards [hin] with n hn
          simp [truncatedLaplacePDF, truncatedLaplaceWeight, hn])
      simpa [uniformRadiusPDF, htarget] using hconv

end FormalDP

namespace FormalDP
open Asymptotics


private theorem exp_cubic_remainder :
    (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
      =O[𝓝 0] (fun t => t ^ 4) := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := ℝ)).isBigO_sub_partialSum_pow 4
  simp only [FormalMultilinearSeries.partialSum, NormedSpace.expSeries_apply_eq_div,
    zero_add, ← Real.exp_eq_exp_ℝ] at h
  norm_num [Finset.sum_range_succ] at h
  have he : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := by
    intro t
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
    ring
  simpa only [he] using h


/-- The unnumbered zero-share Taylor formula in DP supplement S3:
G(t) = t²/3 + O(t³), on a full neighborhood of zero including the total value at zero. -/
theorem truncatedLaplaceMomentProfile_taylor_zero :
    (fun t : ℝ => truncatedLaplaceMomentProfile t - t ^ 2 / 3)
      =O[𝓝 0] (fun t => t ^ 3) := by
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  let R : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hR : R =O[𝓝[≠] 0] (fun t => t ^ 4) := by
    have h := exp_cubic_remainder.comp_tendsto (show Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝 0) by simpa using ht0.neg)
    convert! h using 1 <;> (ext t; dsimp [R]; ring)
  have hRdiv : (fun t => R t / t) =O[𝓝[≠] 0] (fun t => t ^ 3) := by
    calc
      _ =O[𝓝[≠] 0] (fun t : ℝ => t ^ 4 * t⁻¹) := by
        simpa only [div_eq_mul_inv] using hR.mul (isBigO_refl (fun t : ℝ => t⁻¹) _)
      _ =ᶠ[𝓝[≠] 0] (fun t : ℝ => t ^ 3) := by
        filter_upwards [htne] with t ht
        field_simp [ht]
      _ =O[𝓝[≠] 0] _ := isBigO_refl _ _
  have hP : (fun t : ℝ => 2 + 2 * t + (2 / 3 : ℝ) * t ^ 2)
      =O[𝓝[≠] 0] (fun _ => (1 : ℝ)) := by
    apply isBigO_const_of_tendsto (y := (2 : ℝ)) _ one_ne_zero
    simpa [← add_assoc] using
      (tendsto_const_nhds (x := (2 : ℝ))).add
        ((ht0.const_mul 2).add ((ht0.pow 2).const_mul (2 / 3)))
  have h4 : (fun t : ℝ => t ^ 4 / 9) =O[𝓝[≠] 0] (fun t => t ^ 3) := by
    have h := (isBigO_const_of_tendsto ht0 (one_ne_zero (α := ℝ))).mul
      (isBigO_refl (fun t : ℝ => t ^ 3) (𝓝[≠] 0))
    have h' := h.const_mul_left (1 / 9 : ℝ)
    convert! h' using 1 <;> ring
  have hN : (fun t => t ^ 4 / 9 - (R t / t) * (2 + 2 * t + (2 / 3 : ℝ) * t ^ 2))
      =O[𝓝[≠] 0] (fun t => t ^ 3) := by
    exact h4.sub (by simpa only [mul_one] using hRdiv.mul hP)
  have hquot : (fun t : ℝ => t / (1 - Real.exp (-t)))
      =O[𝓝[≠] 0] (fun _ => (1 : ℝ)) :=
    isBigO_const_of_tendsto truncatedLaplace_exp_ratio_tendsto_one one_ne_zero
  have hmain : (fun t : ℝ => truncatedLaplaceMomentProfile t - t ^ 2 / 3)
      =O[𝓝[≠] 0] (fun t => t ^ 3) := by
    have h := hN.mul hquot
    simp only [mul_one] at h
    apply h.congr_left
    intro t
    by_cases ht : t = 0
    · subst t
      simp [truncatedLaplaceMomentProfile, R]
    · have hd : 1 - Real.exp (-t) ≠ 0 := by
        intro hd
        have : Real.exp (-t) = 1 := by linarith
        have : -t = 0 := by simpa only [Real.exp_eq_one_iff] using this
        exact ht (by linarith)
      dsimp [R, truncatedLaplaceMomentProfile]
      field_simp [ht, hd]
      ring
  have hpure : (fun t : ℝ => truncatedLaplaceMomentProfile t - t ^ 2 / 3)
      =O[pure (0 : ℝ)] (fun t => t ^ 3) := by
    apply isBigO_pure.mpr
    simp [truncatedLaplaceMomentProfile]
  simpa only [nhdsNE_sup_pure] using hmain.sup hpure

end FormalDP
