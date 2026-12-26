import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import FormalDP.Analysis.Clipping
import FormalDP.Probability.BoundedStatistics
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import FormalDP.LinearAlgebra.Euclidean
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Analysis.Convex.Mul

/-!
# Probability / ConditionalMoments

Conditional expectation contracts second moments and yields ellipsoid bounds.
-/

section

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} {m m₁ m₂ m₀ : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
/-- Scalar L² contraction, with no sign restriction on the random variable. -/
theorem integral_condExp_sq_le (hm : m ≤ m₀)
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (μ[f | m] x) ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ := by
  have hj := (show Even (2 : ℕ) from by decide).convexOn_pow.map_condExp_le_univ
    hm (continuous_id.pow 2).lowerSemicontinuous
    (hf.integrable (by norm_num)) hf.integrable_sq
  calc
    _ ≤ ∫ x, μ[(fun x => f x ^ 2) | m] x ∂μ :=
      integral_mono_ae (hf.condExp (by norm_num)).integrable_sq integrable_condExp hj
    _ = _ := integral_condExp hm

section L1Contraction
variable {X : Type*} [mX : MeasurableSpace X] {P : Measure X} {p : ℕ}

/-- Conditional expectation is an L¹ contraction for vector-valued functions. -/
theorem integral_norm_condExp_le {m : MeasurableSpace X} (hm : m ≤ mX)
    [IsFiniteMeasure P] (s : X → E p) :
    (∫ x, ‖P[s | m] x‖ ∂P) ≤ ∫ x, ‖s x‖ ∂P := by
  calc
    _ ≤ ∫ x, P[(fun x => ‖s x‖) | m] x ∂P :=
      integral_mono_ae integrable_condExp.norm integrable_condExp (norm_condExp_le s)
    _ = _ := integral_condExp hm

end L1Contraction
end FormalDP
end

end

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [mX : MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Conditioning a scalar bounded statistic has a globally diameter-one
realization on the observation space. Null observation values are clamped,
rather than allowed to break the global sensitivity bound. -/
theorem exists_observed_scalarStatistic (Φ : UnitDiameterStatistic X ℝ)
    (T : X → Y) (hT : Measurable T) :
    ∃ ψ : UnitDiameterStatistic Y ℝ,
      (fun x => ψ.toFun (T x)) =ᵐ[μ] μ[Φ.toFun | MeasurableSpace.comap T inferInstance] := by
  classical
  letI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨c, hc⟩ := exists_scalar_center Φ.diameter_le
  let f : X → ℝ := Φ.toFun
  have hf : MemLp f 2 μ := Φ.memLp μ 2
  let m := MeasurableSpace.comap T inferInstance
  have hm : m ≤ mX := hT.comap_le
  have hfm : StronglyMeasurable[m] (condExp (m₀ := mX) m μ f) := stronglyMeasurable_condExp
  obtain ⟨g, hg, he⟩ := hfm.exists_eq_measurable_comp
  let ψ : UnitDiameterStatistic Y ℝ :=
    ⟨fun y => max (c-1/2) (min (c+1/2) (g y)),
      measurable_const.max (measurable_const.min hg.measurable), by
        intro x y
        rw [Real.norm_eq_abs, abs_le]
        have hl z : c-1/2 ≤ max (c-1/2) (min (c+1/2) (g z)) := le_max_left _ _
        have hu z : max (c-1/2) (min (c+1/2) (g z)) ≤ c+1/2 :=
          max_le (by linarith) (min_le_left _ _)
        constructor <;> linarith [hl x, hl y, hu x, hu y]⟩
  refine ⟨ψ, ?_⟩
  have hl := condExp_mono (m₀ := mX) (m := m) (integrable_const (c-1/2))
    (hf.integrable (by norm_num))
    (Filter.Eventually.of_forall fun x => show c-1/2 ≤ f x from by
      have hh := (abs_le.mp (hc x)).1; linarith)
  have hu := condExp_mono (m₀ := mX) (m := m) (hf.integrable (by norm_num))
    (integrable_const (c+1/2))
    (Filter.Eventually.of_forall fun x => show f x ≤ c+1/2 from by
      have hh := (abs_le.mp (hc x)).2; linarith)
  rw [condExp_const hm] at hl hu
  filter_upwards [hl, hu] with x hxl hxu
  change max (c-1/2) (min (c+1/2) (g (T x))) = _
  have he' : g (T x) = μ[f | m] x := (congrFun he x).symm
  rw [he', min_eq_right hxu, max_eq_right hxl]

/-- The observed scalar statistic keeps the mean and its cross moment with a
square-integrable observation, while decreasing variance. -/
theorem exists_scalarStatistic_conditioned_moments (Φ : UnitDiameterStatistic X ℝ)
    (S : X → ℝ) (hS : Measurable S) (hSLp : MemLp S 2 μ) :
    ∃ ψ : UnitDiameterStatistic ℝ ℝ,
      (∫ x, ψ.toFun (S x) ∂μ) = ∫ x, Φ.toFun x ∂μ ∧
      (∫ x, S x * ψ.toFun (S x) ∂μ) = ∫ x, S x * Φ.toFun x ∂μ ∧
      variance (fun x => ψ.toFun (S x)) μ ≤ variance Φ.toFun μ := by
  obtain ⟨ψ, he⟩ := exists_observed_scalarStatistic (μ := μ) Φ S hS
  let f : X → ℝ := Φ.toFun
  have hΦ : MemLp f 2 μ := Φ.memLp μ 2
  let m := MeasurableSpace.comap S inferInstance
  have hm : m ≤ mX := hS.comap_le
  change (fun x => ψ.toFun (S x)) =ᵐ[μ] μ[f | m] at he
  have hψ : MemLp (fun x => ψ.toFun (S x)) 2 μ := MemLp.ae_eq he.symm (hΦ.condExp (by norm_num))
  have hmean : (∫ x, ψ.toFun (S x) ∂μ) = ∫ x, f x ∂μ := by
    rw [integral_congr_ae he, integral_condExp hm]
  refine ⟨ψ, hmean, ?_, ?_⟩
  · have hSm : StronglyMeasurable[m] S := (show @Measurable X ℝ m inferInstance S from measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
    have hprod : Integrable (S * f) μ := memLp_one_iff_integrable.mp (hSLp.mul hΦ)
    have hpull := condExp_mul_of_stronglyMeasurable_left hSm hprod (hΦ.integrable (by norm_num))
    calc
      _ = ∫ x, S x * μ[f | m] x ∂μ := integral_congr_ae (he.mono fun x hx => congrArg (fun t : ℝ => S x * t) hx)
      _ = ∫ x, μ[S * f | m] x ∂μ := integral_congr_ae hpull.symm
      _ = _ := integral_condExp hm
  · rw [variance_eq_sub hψ, variance_eq_sub hΦ, hmean]
    apply sub_le_sub_right
    simp only [Pi.pow_apply]
    rw [integral_congr_ae (he.mono fun x hx => congrArg (fun t : ℝ => t^2) hx)]
    exact integral_condExp_sq_le hm hΦ

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

/-- The residual of interval projection has nonpositive pairing with every
feasible direction, including both endpoints and a degenerate interval. -/
theorem intervalProjection_residual_nonpos {l u z y : ℝ}
    (hlu : l ≤ u) (hy : l ≤ y ∧ y ≤ u) :
    (z - min (max z l) u) * (y - min (max z l) u) ≤ 0 := by
  by_cases hl : z ≤ l
  · rw [max_eq_right hl, min_eq_left hlu]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sub_nonneg.mpr hy.1)
  · by_cases hu : u ≤ z
    · rw [max_eq_left (le_of_not_ge hl), min_eq_right hu]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (sub_nonpos.mpr hy.2)
    · rw [max_eq_left (le_of_not_ge hl), min_eq_left (le_of_not_ge hu)]
      simp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- An affine function projected onto an interval minimizes the second moment
among interval-valued functions with the same mean and score cross moment.
The squared L² distance is bounded by the excess second moment. This is an
optimality certificate, not an existence assertion for the affine parameters. -/
theorem intervalProjection_secondMoment_min {S f g : X → ℝ}
    (hS : MemLp S 2 μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {l u α γ : ℝ} (hlu : l ≤ u)
    (hf_bounds : ∀ᵐ x ∂μ, l ≤ f x ∧ f x ≤ u)
    (hg_proj : ∀ᵐ x ∂μ, g x = min (max (α + γ * S x) l) u)
    (hmean : (∫ x, f x ∂μ) = ∫ x, g x ∂μ)
    (hcross : (∫ x, S x * f x ∂μ) = ∫ x, S x * g x ∂μ) :
    (∫ x, (f x - g x)^2 ∂μ) + (∫ x, (g x)^2 ∂μ) ≤ ∫ x, (f x)^2 ∂μ := by
  have hfI := hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hgI := hg.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hSf : Integrable (fun x => S x * f x) μ := memLp_one_iff_integrable.mp (hS.mul hf)
  have hSg : Integrable (fun x => S x * g x) μ := memLp_one_iff_integrable.mp (hS.mul hg)
  have hlin : Integrable (fun x => (α + γ * S x) * (f x - g x)) μ := by
    have he : (fun x => (α + γ * S x) * (f x - g x)) =
        (fun x => α * (f x - g x) + γ * (S x * f x - S x * g x)) := by
      funext x; ring
    rw [he]
    exact ((hfI.sub hgI).const_mul α).add ((hSf.sub hSg).const_mul γ)
  have hz : (∫ x, (α + γ * S x) * (f x - g x) ∂μ) = 0 := by
    have he : (fun x => (α + γ * S x) * (f x - g x)) =
        (fun x => α * (f x - g x) + γ * (S x * f x - S x * g x)) := by
      funext x; ring
    have hadd := integral_add ((hfI.sub hgI).const_mul α) ((hSf.sub hSg).const_mul γ)
    have hsub := integral_sub hfI hgI
    have hsubS := integral_sub hSf hSg
    simp only [Pi.sub_apply] at hadd hsub hsubS
    rw [he, hadd, integral_const_mul, integral_const_mul, hsub, hsubS, hmean, hcross]
    ring
  have hp : (∫ x, (f x - g x)^2 + (g x)^2 ∂μ) ≤
      ∫ x, (f x)^2 - 2 * ((α + γ * S x) * (f x - g x)) ∂μ := by
    apply integral_mono_ae ((hf.sub hg).integrable_sq.add hg.integrable_sq)
      (hf.integrable_sq.sub (hlin.const_mul 2))
    filter_upwards [hf_bounds, hg_proj] with x hfx hgx
    have hh := intervalProjection_residual_nonpos hlu hfx (z := α + γ * S x)
    rw [← hgx] at hh
    change (f x - g x)^2 + (g x)^2 ≤ (f x)^2 - 2 * ((α + γ * S x) * (f x - g x))
    nlinarith only [hh]
  have hadd := integral_add (hf.sub hg).integrable_sq hg.integrable_sq
  have hsub := integral_sub hf.integrable_sq (hlin.const_mul 2)
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul, hz] at hp
  simpa using hp

/-- With equal means, the same interval-projection certificate minimizes variance. -/
theorem intervalProjection_variance_min {S f g : X → ℝ}
    (hS : MemLp S 2 μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {l u α γ : ℝ} (hlu : l ≤ u)
    (hf_bounds : ∀ᵐ x ∂μ, l ≤ f x ∧ f x ≤ u)
    (hg_proj : ∀ᵐ x ∂μ, g x = min (max (α + γ * S x) l) u)
    (hmean : (∫ x, f x ∂μ) = ∫ x, g x ∂μ)
    (hcross : (∫ x, S x * f x ∂μ) = ∫ x, S x * g x ∂μ) :
    variance g μ ≤ variance f μ := by
  have hh := intervalProjection_secondMoment_min hS hf hg hlu hf_bounds hg_proj hmean hcross
  have hn : 0 ≤ ∫ x, (f x - g x)^2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [variance_eq_sub hg, variance_eq_sub hf, hmean]
  simp only [Pi.pow_apply]
  linarith

/-- Equality in the second-moment bound determines the calibrated projection
uniquely up to null sets. -/
theorem intervalProjection_unique {S f g : X → ℝ}
    (hS : MemLp S 2 μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {l u α γ : ℝ} (hlu : l ≤ u)
    (hf_bounds : ∀ᵐ x ∂μ, l ≤ f x ∧ f x ≤ u)
    (hg_proj : ∀ᵐ x ∂μ, g x = min (max (α + γ * S x) l) u)
    (hmean : (∫ x, f x ∂μ) = ∫ x, g x ∂μ)
    (hcross : (∫ x, S x * f x ∂μ) = ∫ x, S x * g x ∂μ)
    (heq : (∫ x, (f x)^2 ∂μ) = ∫ x, (g x)^2 ∂μ) : f =ᵐ[μ] g := by
  have hh := intervalProjection_secondMoment_min hS hf hg hlu hf_bounds hg_proj hmean hcross
  have hn : 0 ≤ ∫ x, (f x - g x)^2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hz : (∫ x, (f x - g x)^2 ∂μ) = 0 := by linarith
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x - g x))
    (hf.sub hg).integrable_sq).mp hz
  filter_upwards [ha] with x hx
  have hs : (f x - g x)^2 = 0 := hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- For uniformly [0,1]-valued statistics, pointwise almost-everywhere
convergence preserves means, cross moments with any integrable score, and
variances. All statistics remain actual globally measurable functions. -/
theorem unitIntervalStatistic_moments_tendsto
    (Φ : ℕ → UnitDiameterStatistic X ℝ) (ψ : UnitDiameterStatistic X ℝ)
    (S : X → ℝ) (hS : Integrable S μ)
    (hΦ : ∀ n, ∀ᵐ x ∂μ, 0 ≤ (Φ n).toFun x ∧ (Φ n).toFun x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => (Φ n).toFun x) atTop (𝓝 (ψ.toFun x))) :
    Tendsto (fun n => ∫ x, (Φ n).toFun x ∂μ) atTop (𝓝 (∫ x, ψ.toFun x ∂μ)) ∧
    Tendsto (fun n => ∫ x, S x * (Φ n).toFun x ∂μ) atTop
      (𝓝 (∫ x, S x * ψ.toFun x ∂μ)) ∧
    Tendsto (fun n => variance (Φ n).toFun μ) atTop (𝓝 (variance ψ.toFun μ)) := by
  have hm := tendsto_integral_of_dominated_convergence (fun _ : X => (1 : ℝ))
    (fun n => (Φ n).measurable_toFun.aestronglyMeasurable) (integrable_const 1)
    (fun n => (hΦ n).mono fun x hx => by simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2) hlim
  have hc := tendsto_integral_of_dominated_convergence (fun x => ‖S x‖)
    (fun n => hS.aestronglyMeasurable.mul (Φ n).measurable_toFun.aestronglyMeasurable)
    hS.norm
    (fun n => (hΦ n).mono fun x hx => by
      change ‖S x * (Φ n).toFun x‖ ≤ ‖S x‖
      rw [norm_mul, Real.norm_eq_abs ((Φ n).toFun x), abs_of_nonneg hx.1]
      exact (mul_le_mul_of_nonneg_left hx.2 (norm_nonneg _)).trans_eq (mul_one _))
    (hlim.mono fun x hx => tendsto_const_nhds.mul hx)
  have hs := tendsto_integral_of_dominated_convergence (fun _ : X => (1 : ℝ))
    (fun n => (Φ n).measurable_toFun.aestronglyMeasurable.pow 2) (integrable_const 1)
    (fun n => (hΦ n).mono fun x hx => by
      change ‖((Φ n).toFun x)^2‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith)
    (hlim.mono fun x hx => hx.pow 2)
  refine ⟨hm, hc, ?_⟩
  have hv n : variance (Φ n).toFun μ =
      (∫ x, ((Φ n).toFun x)^2 ∂μ) - (∫ x, (Φ n).toFun x ∂μ)^2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub ((Φ n).memLp μ 2)
  have hw : variance ψ.toFun μ = (∫ x, (ψ.toFun x)^2 ∂μ) - (∫ x, ψ.toFun x ∂μ)^2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub (ψ.memLp μ 2)
  simp_rw [hv, hw]
  exact hs.sub (hm.pow 2)

end FormalDP
end

noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The clipping dual potential needs only a first moment, despite its
quadratic formula inside the clipping interval. -/
theorem clippingPotential_integrable {Z : X → ℝ} (hZ : Integrable Z μ) :
    Integrable (fun x => clippingPotential (Z x)) μ := by
  apply (hZ.norm.const_mul 2).mono'
    (continuous_clippingPotential.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using clippingPotential_norm_le (Z x)

/-- Integration of the strict-interior dual bound; the linear pairing is
legitimate by L² and is not a formal cancellation of divergent integrals. -/
theorem integral_clippingPotential_interior_lower {Z f : X → ℝ}
    (hZ : MemLp Z 2 μ) (hf : MemLp f 2 μ) {δ : ℝ}
    (hinterior : ∀ᵐ x ∂μ, δ ≤ f x ∧ f x ≤ 1-δ) :
    2*δ*(∫ x, |Z x| ∂μ)-1 ≤
      (∫ x, clippingPotential (Z x) ∂μ) - 2*(∫ x, Z x * f x ∂μ) := by
  have hZi := hZ.integrable (by norm_num)
  have hprod : Integrable (fun x => Z x * f x) μ := memLp_one_iff_integrable.mp (hZ.mul hf)
  have hleft : Integrable (fun x => 2*δ*|Z x|-1) μ :=
    (hZi.abs.const_mul _).sub (integrable_const 1)
  have hright : Integrable (fun x => clippingPotential (Z x)-2*(Z x*f x)) μ :=
    (clippingPotential_integrable hZi).sub (hprod.const_mul 2)
  have hh := integral_mono_ae hleft hright
    (hinterior.mono fun x hx => by simpa only [mul_assoc] using clippingPotential_interior_lower hx (Z x))
  have hl := integral_sub (hZi.abs.const_mul (2*δ)) (integrable_const (1 : ℝ))
  have hr := integral_sub (clippingPotential_integrable hZi) (hprod.const_mul 2)
  rw [hl, hr, integral_const_mul, integral_const_mul] at hh
  simpa using hh

/-- Centering identifies the intercept, and the triangle inequality identifies
the slope, from the L¹ norm of an affine score function. -/
theorem affineScore_abs_moment_bounds {S : X → ℝ} (hS : Integrable S μ)
    (hzero : (∫ x, S x ∂μ) = 0) (α γ : ℝ) :
    |α| ≤ (∫ x, |α+γ*S x| ∂μ) ∧
      |γ| * (∫ x, |S x| ∂μ) ≤ 2*(∫ x, |α+γ*S x| ∂μ) := by
  have hZ : Integrable (fun x => α+γ*S x) μ := (integrable_const α).add (hS.const_mul γ)
  have hmean : (∫ x, α+γ*S x ∂μ) = α := by
    rw [integral_add (integrable_const α) (hS.const_mul γ), integral_const_mul, hzero]
    simp
  have ha : |α| ≤ (∫ x, |α+γ*S x| ∂μ) := by
    have hh := norm_integral_le_integral_norm (μ := μ) (fun x => α+γ*S x)
    simpa only [hmean, Real.norm_eq_abs] using hh
  refine ⟨ha, ?_⟩
  have hb : (∫ x, |γ*S x| ∂μ) ≤ (∫ x, |α+γ*S x|+|α| ∂μ) := by
    apply integral_mono_ae (hS.const_mul γ).abs (hZ.abs.add (integrable_const |α|))
    exact Filter.Eventually.of_forall fun x => by
      change |γ*S x| ≤ |α+γ*S x| + |α|
      have hh := abs_sub (α+γ*S x) α
      simpa only [add_sub_cancel_left] using hh
  simp_rw [abs_mul] at hb
  rw [integral_const_mul, integral_add hZ.abs (integrable_const |α|)] at hb
  simp only [integral_const, probReal_univ, one_smul] at hb
  linarith

end FormalDP
end

noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A nondegenerate centered scalar variable gives quantitative control of
both affine parameters by the affine function's absolute first moment. -/
theorem affineScore_norm_control {S : X → ℝ} (hS : Integrable S μ)
    (hzero : (∫ x, S x ∂μ) = 0) (α γ : ℝ) :
    min 1 ((∫ x, |S x| ∂μ)/2) * ‖(α, γ)‖ ≤ (∫ x, |α+γ*S x| ∂μ) := by
  obtain ⟨ha, hg⟩ := affineScore_abs_moment_bounds hS hzero α γ
  have h1 : min 1 ((∫ x, |S x| ∂μ)/2) ≤ (1 : ℝ) := min_le_left _ _
  have h2 : min 1 ((∫ x, |S x| ∂μ)/2) ≤ (∫ x, |S x| ∂μ)/2 := min_le_right _ _
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |α| |γ| with h | h
  · rw [max_eq_right h]
    nlinarith [abs_nonneg γ]
  · rw [max_eq_left h]
    nlinarith [abs_nonneg α]

/-- Finite-dimensional dual objective for the mean and score-moment constraints.
The moments come from the actual feasible function f. -/
def clippingDualObjective (μ : Measure X) (S f : X → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ x, clippingPotential (p.1+p.2*S x) ∂μ) -
    2*p.1*(∫ x, f x ∂μ) - 2*p.2*(∫ x, S x*f x ∂μ)

/-- A feasible function uniformly separated from both bounds forces linear
growth of the actual dual objective in both parameters. The coefficient is
strictly positive when δ>0 and the centered score is nondegenerate. -/
theorem clippingDualObjective_coercive_lower {S f : X → ℝ}
    (hS : MemLp S 2 μ) (hf : MemLp f 2 μ) (hzero : (∫ x, S x ∂μ) = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hinterior : ∀ᵐ x ∂μ, δ ≤ f x ∧ f x ≤ 1-δ)
    (p : ℝ × ℝ) :
    2*δ*min 1 ((∫ x, |S x| ∂μ)/2)*‖p‖-1 ≤ clippingDualObjective μ S f p := by
  have hSLp : MemLp (fun x => p.1+p.2*S x) 2 μ :=
    (memLp_const p.1).add (hS.const_mul p.2)
  have hfi := hf.integrable (by norm_num)
  have hprod : Integrable (fun x => S x*f x) μ := memLp_one_iff_integrable.mp (hS.mul hf)
  have hpair : (∫ x, (p.1+p.2*S x)*f x ∂μ) =
      p.1*(∫ x, f x ∂μ) + p.2*(∫ x, S x*f x ∂μ) := by
    have he : (fun x => (p.1+p.2*S x)*f x) =
        (fun x => p.1*f x + p.2*(S x*f x)) := by funext x; ring
    rw [he, integral_add (hfi.const_mul p.1) (hprod.const_mul p.2),
      integral_const_mul, integral_const_mul]
  have hb := integral_clippingPotential_interior_lower hSLp hf hinterior
  rw [hpair] at hb
  have hn := affineScore_norm_control (hS.integrable (by norm_num)) hzero p.1 p.2
  have hh := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ)
  unfold clippingDualObjective
  nlinarith only [hb, hh]

end FormalDP
end

noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Every bounded dual sublevel has bounded affine parameters, with an explicit
bound. Nondegeneracy and strict interior feasibility are used quantitatively. -/
theorem clippingDualObjective_norm_le {S f : X → ℝ}
    (hS : MemLp S 2 μ) (hf : MemLp f 2 μ) (hzero : (∫ x, S x ∂μ) = 0)
    (habs : 0 < ∫ x, |S x| ∂μ) {δ : ℝ} (hδ : 0 < δ)
    (hinterior : ∀ᵐ x ∂μ, δ ≤ f x ∧ f x ≤ 1-δ)
    (p : ℝ × ℝ) {L : ℝ} (hp : clippingDualObjective μ S f p ≤ L) :
    ‖p‖ ≤ (L+1) / (2*δ*min 1 ((∫ x, |S x| ∂μ)/2)) := by
  have hk : 0 < 2*δ*min 1 ((∫ x, |S x| ∂μ)/2) := by positivity
  have hh := clippingDualObjective_coercive_lower hS hf hzero hδ.le hinterior p
  apply (le_div_iff₀ hk).mpr
  nlinarith only [hh, hp]

end FormalDP
end

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Continuity of the actual dual integral in both affine parameters. A
convergent parameter sequence has bounded norms, giving an integrable linear
rather than quadratic envelope for the potential. -/
theorem continuous_integral_clippingPotential_affine {S : X → ℝ} (hS : Integrable S μ) :
    Continuous (fun p : ℝ × ℝ => ∫ x, clippingPotential (p.1+p.2*S x) ∂μ) := by
  apply continuous_iff_seqContinuous.mpr
  intro u p hu
  change Tendsto (fun n => ∫ x, clippingPotential ((u n).1+(u n).2*S x) ∂μ) atTop
    (𝓝 (∫ x, clippingPotential (p.1+p.2*S x) ∂μ))
  obtain ⟨R, hRpos, hR⟩ := (Metric.isBounded_range_of_tendsto u hu).exists_pos_norm_le
  have hb n : |(u n).1| ≤ R ∧ |(u n).2| ≤ R := by
    have hn := hR (u n) (Set.mem_range_self n)
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hn
  apply tendsto_integral_of_dominated_convergence (fun x => 2*R*(1+|S x|))
  · intro n
    exact continuous_clippingPotential.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hS.aestronglyMeasurable.const_mul _))
  · exact ((integrable_const 1).add hS.abs).const_mul _
  · intro n
    exact Eventually.of_forall fun x => by
      have hh := clippingPotential_norm_le ((u n).1+(u n).2*S x)
      have ha := abs_add_le (u n).1 ((u n).2*S x)
      rw [abs_mul] at ha
      have hm := mul_le_mul_of_nonneg_right (hb n).2 (abs_nonneg (S x))
      nlinarith [(hb n).1]
  · exact Eventually.of_forall fun x =>
      (continuous_clippingPotential.tendsto _).comp (((continuous_fst.tendsto p).comp hu).add (((continuous_snd.tendsto p).comp hu).mul_const (S x)))

/-- The finite-dimensional dual objective is continuous; no minimum or
multiplier is hidden in its definition. -/
theorem continuous_clippingDualObjective {S : X → ℝ} (hS : Integrable S μ) (f : X → ℝ) :
    Continuous (clippingDualObjective μ S f) := by
  unfold clippingDualObjective
  exact ((continuous_integral_clippingPotential_affine hS).sub
    ((continuous_const.mul continuous_fst).mul continuous_const)).sub
    ((continuous_const.mul continuous_snd).mul continuous_const)

/-- Strict interior feasibility and nondegeneracy imply existence of actual
finite affine dual parameters. The proof minimizes on an explicit compact
ball and compares its minimum to every point outside the ball. -/
theorem exists_clippingDual_minimizer {S f : X → ℝ}
    (hS : MemLp S 2 μ) (hf : MemLp f 2 μ) (hzero : (∫ x, S x ∂μ) = 0)
    (habs : 0 < ∫ x, |S x| ∂μ) {δ : ℝ} (hδ : 0 < δ)
    (hinterior : ∀ᵐ x ∂μ, δ ≤ f x ∧ f x ≤ 1-δ) :
    ∃ p : ℝ × ℝ, ∀ q : ℝ × ℝ,
      clippingDualObjective μ S f p ≤ clippingDualObjective μ S f q := by
  let R : ℝ := 1 / (2*δ*min 1 ((∫ x, |S x| ∂μ)/2))
  have hR : 0 < R := by dsimp [R]; positivity
  have h0 : (0 : ℝ × ℝ) ∈ Metric.closedBall 0 R := by
    simp only [Metric.mem_closedBall, dist_self]; exact hR.le
  have hz : clippingDualObjective μ S f (0 : ℝ × ℝ) = 0 := by
    simp [clippingDualObjective, clippingPotential]
  obtain ⟨p, hp, hmin⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_isMinOn
    ⟨0, h0⟩ (continuous_clippingDualObjective (hS.integrable (by norm_num)) f).continuousOn
  refine ⟨p, fun q => ?_⟩
  by_cases hq : clippingDualObjective μ S f q ≤ 0
  · have hqb : q ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa only [zero_add] using clippingDualObjective_norm_le hS hf hzero habs hδ hinterior q hq
    exact hmin hqb
  · have hp0 := hmin h0
    change clippingDualObjective μ S f p ≤ clippingDualObjective μ S f 0 at hp0
    rw [hz] at hp0
    exact hp0.trans (le_of_not_ge hq)

end FormalDP
end

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Differentiation of the clipping integral along any integrable direction.
The derivative is bounded by twice the absolute direction, uniformly in the
parameter, including crossings of both clipping joins. -/
theorem hasDerivAt_integral_clippingPotential {Z T : X → ℝ}
    (hZ : Integrable Z μ) (hT : Integrable T μ) (t : ℝ) :
    HasDerivAt (fun a : ℝ => ∫ x, clippingPotential (Z x+a*T x) ∂μ)
      (∫ x, 2*unitClip (Z x+t*T x)*T x ∂μ) t := by
  have hm a : AEStronglyMeasurable (fun x => Z x+a*T x) μ :=
    hZ.aestronglyMeasurable.add (hT.aestronglyMeasurable.const_mul a)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Set.univ) (bound := fun x => 2*|T x|)
    (F := fun a x => clippingPotential (Z x+a*T x))
    (F' := fun a x => 2*unitClip (Z x+a*T x)*T x)
    (by simp) ?_ ?_ ?_ ?_ (hT.abs.const_mul 2) ?_).2
  · exact Eventually.of_forall fun a => continuous_clippingPotential.comp_aestronglyMeasurable (hm a)
  · exact clippingPotential_integrable (hZ.add (hT.const_mul t))
  · exact ((continuous_unitClip.comp_aestronglyMeasurable (hm t)).const_mul 2).mul hT.aestronglyMeasurable
  · exact Eventually.of_forall fun x a _ => by
      have hb := unitClip_bounds (Z x+a*T x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hb.1)]
      nlinarith [abs_nonneg (T x)]
  · exact Eventually.of_forall fun x a _ => by
      simpa only [zero_add, one_mul, Function.comp_def, Pi.add_apply, id_eq] using
        (hasDerivAt_clippingPotential (Z x+a*T x)).comp a
          ((hasDerivAt_const a (Z x)).add ((hasDerivAt_id a).mul_const (T x)))

end FormalDP
end

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The two moment constraints follow from actual first-order conditions at a
dual minimizer. They are conclusions, rather than fields of a certificate. -/
theorem clippingDual_minimizer_moments {S : X → ℝ} (hS : Integrable S μ)
    (f : X → ℝ) (p : ℝ × ℝ)
    (hp : ∀ q : ℝ × ℝ, clippingDualObjective μ S f p ≤ clippingDualObjective μ S f q) :
    (∫ x, unitClip (p.1+p.2*S x) ∂μ) = (∫ x, f x ∂μ) ∧
    (∫ x, S x*unitClip (p.1+p.2*S x) ∂μ) = (∫ x, S x*f x ∂μ) := by
  have hIa : HasDerivAt (fun a : ℝ => ∫ x, clippingPotential (a+p.2*S x) ∂μ)
      (2*(∫ x, unitClip (p.1+p.2*S x) ∂μ)) p.1 := by
    have hh := hasDerivAt_integral_clippingPotential (hS.const_mul p.2) (integrable_const (1 : ℝ)) p.1
    simpa only [mul_one, add_comm, integral_const_mul] using hh
  have hPa : HasDerivAt (fun a : ℝ => 2*a*(∫ x, f x ∂μ))
      (2*(∫ x, f x ∂μ)) p.1 := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id p.1).const_mul 2).mul_const (∫ x, f x ∂μ)
  have hDa : HasDerivAt (fun a : ℝ => clippingDualObjective μ S f (a,p.2))
      (2*(∫ x, unitClip (p.1+p.2*S x) ∂μ)-2*(∫ x, f x ∂μ)) p.1 := by
    simpa only [clippingDualObjective, Pi.sub_def] using
      (hIa.sub hPa).sub_const (2*p.2*(∫ x, S x*f x ∂μ))
  have hmina : IsLocalMin (fun a : ℝ => clippingDualObjective μ S f (a,p.2)) p.1 :=
    Eventually.of_forall fun a => hp (a,p.2)
  have hma := hmina.hasDerivAt_eq_zero hDa
  have hIg : HasDerivAt (fun a : ℝ => ∫ x, clippingPotential (p.1+a*S x) ∂μ)
      (2*(∫ x, S x*unitClip (p.1+p.2*S x) ∂μ)) p.2 := by
    have hh := hasDerivAt_integral_clippingPotential (integrable_const p.1) hS p.2
    have he : (∫ x, 2*unitClip (p.1+p.2*S x)*S x ∂μ) =
        2*(∫ x, S x*unitClip (p.1+p.2*S x) ∂μ) := by
      calc
        _ = ∫ x, 2*(S x*unitClip (p.1+p.2*S x)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x => by ring)
        _ = _ := integral_const_mul _ _
    exact hh.congr_deriv he
  have hPg : HasDerivAt (fun a : ℝ => 2*a*(∫ x, S x*f x ∂μ))
      (2*(∫ x, S x*f x ∂μ)) p.2 := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id p.2).const_mul 2).mul_const (∫ x, S x*f x ∂μ)
  have hDg : HasDerivAt (fun a : ℝ => clippingDualObjective μ S f (p.1,a))
      (2*(∫ x, S x*unitClip (p.1+p.2*S x) ∂μ)-2*(∫ x, S x*f x ∂μ)) p.2 := by
    simpa only [clippingDualObjective, Pi.sub_def] using
      (hIg.sub_const (2*p.1*(∫ x, f x ∂μ))).sub hPg
  have hming : IsLocalMin (fun a : ℝ => clippingDualObjective μ S f (p.1,a)) p.2 :=
    Eventually.of_forall fun a => hp (p.1,a)
  have hmg := hming.hasDerivAt_eq_zero hDg
  constructor <;> linarith

/-- Strictly interior feasible moments admit finite calibrated affine
parameters, even when the score distribution has atoms. -/
theorem exists_unitClip_matching_moments {S f : X → ℝ}
    (hS : MemLp S 2 μ) (hf : MemLp f 2 μ) (hzero : (∫ x, S x ∂μ) = 0)
    (habs : 0 < ∫ x, |S x| ∂μ) {δ : ℝ} (hδ : 0 < δ)
    (hinterior : ∀ᵐ x ∂μ, δ ≤ f x ∧ f x ≤ 1-δ) :
    ∃ α γ : ℝ, (∫ x, unitClip (α+γ*S x) ∂μ) = (∫ x, f x ∂μ) ∧
      (∫ x, S x*unitClip (α+γ*S x) ∂μ) = (∫ x, S x*f x ∂μ) := by
  obtain ⟨p, hp⟩ := exists_clippingDual_minimizer hS hf hzero habs hδ hinterior
  exact ⟨p.1, p.2, clippingDual_minimizer_moments (hS.integrable (by norm_num)) f p hp⟩

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Affine clipping is bounded in L² for every measurable score representative. -/
theorem unitClip_affine_memLp {S : X → ℝ} (hS : MemLp S 2 μ) (α γ : ℝ) :
    MemLp (fun x => unitClip (α+γ*S x)) 2 μ := by
  apply MemLp.of_bound (continuous_unitClip.comp_aestronglyMeasurable
    (aestronglyMeasurable_const.add (hS.aestronglyMeasurable.const_mul γ))) 1
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (unitClip_bounds _).1]
    exact (unitClip_bounds _).2

/-- A nonpositive clipping slope cannot have positive cross moment with a
centered score. No distributional density or absence of atoms is required. -/
theorem unitClip_cross_nonpos_of_slope_nonpos {S : X → ℝ} (hS : MemLp S 2 μ)
    (hzero : (∫ x, S x ∂μ) = 0) (α : ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    (∫ x, S x*unitClip (α+γ*S x) ∂μ) ≤ 0 := by
  have hg := unitClip_affine_memLp hS α γ
  have hprod : Integrable (fun x => S x*unitClip (α+γ*S x)) μ :=
    memLp_one_iff_integrable.mp (hS.mul hg)
  have hconst := (hS.integrable (by norm_num : (1 : ENNReal) ≤ 2)).mul_const (unitClip α)
  have hmono : Monotone unitClip := fun a b hab => min_le_min (max_le_max hab le_rfl) le_rfl
  have hp : ∀ x, S x*(unitClip (α+γ*S x)-unitClip α) ≤ 0 := by
    intro x
    rcases le_total (S x) 0 with hx | hx
    · apply mul_nonpos_of_nonpos_of_nonneg hx
      apply sub_nonneg.mpr
      apply hmono
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hγ hx]
    · apply mul_nonpos_of_nonneg_of_nonpos hx
      apply sub_nonpos.mpr
      apply hmono
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hγ hx]
  have hh := integral_nonpos hp (μ := μ)
  simp_rw [mul_sub] at hh
  rw [integral_sub hprod hconst, integral_mul_const, hzero] at hh
  simpa using hh

/-- Positive feasible cross moment forces a strictly positive finite slope.
The resulting clipped affine function matches both moments and improves
variance. This completes the strictly interior constrained optimization step. -/
theorem exists_positive_unitClip_matching_moments {S f : X → ℝ}
    (hS : MemLp S 2 μ) (hf : MemLp f 2 μ) (hzero : (∫ x, S x ∂μ) = 0)
    (habs : 0 < ∫ x, |S x| ∂μ) {δ : ℝ} (hδ : 0 < δ)
    (hinterior : ∀ᵐ x ∂μ, δ ≤ f x ∧ f x ≤ 1-δ)
    (hcross : 0 < ∫ x, S x*f x ∂μ) :
    ∃ α γ : ℝ, 0 < γ ∧
      (∫ x, unitClip (α+γ*S x) ∂μ) = (∫ x, f x ∂μ) ∧
      (∫ x, S x*unitClip (α+γ*S x) ∂μ) = (∫ x, S x*f x ∂μ) ∧
      variance (fun x => unitClip (α+γ*S x)) μ ≤ variance f μ := by
  obtain ⟨α, γ, hm, hc⟩ := exists_unitClip_matching_moments hS hf hzero habs hδ hinterior
  have hγ : 0 < γ := by
    by_contra hn
    have hh := unitClip_cross_nonpos_of_slope_nonpos hS hzero α (le_of_not_gt hn)
    rw [hc] at hh
    exact (not_le_of_gt hcross) hh
  refine ⟨α, γ, hγ, hm, hc, ?_⟩
  apply intervalProjection_variance_min (α := α) (γ := γ) hS hf (unitClip_affine_memLp hS α γ)
    (by norm_num : (0 : ℝ) ≤ 1) _ _ hm.symm hc.symm
  · exact hinterior.mono fun x hx => by constructor <;> linarith
  · exact Eventually.of_forall fun _ => rfl

end FormalDP
end

open MeasureTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {p : ℕ}
theorem exists_observed_condExp_in_closedConvexHull (P : Measure X) [IsProbabilityMeasure P]
    (f : X → E p) (hi : Integrable f P) (T : X → Y) (hT : Measurable T) :
    ∃ g : Y → E p, StronglyMeasurable g ∧
      (∀ y, g y ∈ closure (convexHull ℝ (Set.range f))) ∧
      (fun x => g (T x)) =ᵐ[P] P[f | MeasurableSpace.comap T inferInstance] := by
  classical
  let K := closure (convexHull ℝ (Set.range f))
  have hK : IsClosed K := isClosed_closure
  have hcv : Convex ℝ K := (convex_convexHull ℝ (Set.range f)).closure
  have hr (x : X) : f x ∈ K := subset_closure (subset_convexHull ℝ _ (Set.mem_range_self x))
  have hh : ∀ᵐ x ∂P, P[f | MeasurableSpace.comap T inferInstance] x ∈ K :=
    hcv.condExp_mem hT.comap_le hi hK (Filter.Eventually.of_forall hr)
  obtain ⟨g₀, hg₀, he⟩ :=
    (stronglyMeasurable_condExp (μ := P) (m := MeasurableSpace.comap T inferInstance) (f := f)).exists_eq_measurable_comp
  letI : Nonempty X := nonempty_of_isProbabilityMeasure P
  let x₀ : X := Classical.choice inferInstance
  let g : Y → E p := fun y => if g₀ y ∈ K then g₀ y else f x₀
  have hg : StronglyMeasurable g := hg₀.piecewise (hK.measurableSet.preimage hg₀.measurable) stronglyMeasurable_const
  refine ⟨g, hg, ?_, ?_⟩
  · intro y
    dsimp [g]
    split_ifs with h
    · exact h
    · exact hr x₀
  · filter_upwards [hh] with x hx
    have he' : g₀ (T x) = P[f | MeasurableSpace.comap T inferInstance] x :=
      (congrFun he x).symm
    have hm : g₀ (T x) ∈ K := he' ▸ hx
    simp only [g, ite_eq_left hm, he']
end FormalDP
namespace FormalDP
open scoped ENNReal
variable {X Y : Type*} {p : ℕ}

variable [MeasurableSpace X] [MeasurableSpace Y]
theorem UnitDiameterStatistic.exists_observed_condExp (Φ : UnitDiameterStatistic X (E p))
    (P : Measure X) [IsProbabilityMeasure P] (T : X → Y) (hT : Measurable T) :
    ∃ Ψ : UnitDiameterStatistic Y (E p),
      (∀ y, Ψ.toFun y ∈ closure (convexHull ℝ (Set.range Φ.toFun))) ∧
      (fun x => Ψ.toFun (T x)) =ᵐ[P] P[Φ.toFun | MeasurableSpace.comap T inferInstance] := by
  obtain ⟨g, hg, hr, he⟩ := exists_observed_condExp_in_closedConvexHull P Φ.toFun
    ((Φ.memLp P 1).integrable le_rfl) T hT
  exact ⟨⟨g, hg.measurable, diameterLE_of_mem_closedConvexHull Φ.toFun (by norm_num)
    Φ.diameter_le g hr⟩, hr, he⟩
end FormalDP
namespace FormalDP
open scoped RealInnerProductSpace
variable {X Y : Type*} {p : ℕ}

variable [MeasurableSpace X] [MeasurableSpace Y]
theorem exists_observed_ellipsoid_condExp (P : Measure X) [IsProbabilityMeasure P]
    (f : X → E p) (hm : Measurable f) (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (hd : ∀ x y, ⟪f x-f y, (operatorMatrix p).symm Q⁻¹ (f x-f y)⟫ ≤ 1)
    (T : X → Y) (hT : Measurable T) :
    ∃ g : Y → E p, StronglyMeasurable g ∧
      (∀ y, g y ∈ closure (convexHull ℝ (Set.range f))) ∧
      (∀ x y, ⟪g x-g y, (operatorMatrix p).symm Q⁻¹ (g x-g y)⟫ ≤ 1) ∧
      (fun x => g (T x)) =ᵐ[P] P[f | MeasurableSpace.comap T inferInstance] := by
  have hi : Integrable f P := (memLp_of_ellipsoid_diameter f hm Q hQ hd 1).integrable le_rfl
  obtain ⟨g, hg, hr, he⟩ := exists_observed_condExp_in_closedConvexHull P f hi T hT
  exact ⟨g, hg, hr, ellipsoid_bound_of_mem_closedConvexHull f Q hQ hd g hr, he⟩
end FormalDP

open MeasureTheory
namespace FormalDP
variable {X : Type*} [mX : MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}
theorem integral_norm_sq_condExp_le {m : MeasurableSpace X} (hm : m ≤ mX)
    {f : X → E p} (hf : MemLp f 2 P) :
    (∫ x, ‖P[f | m] x‖^2 ∂P) ≤ ∫ x, ‖f x‖^2 ∂P := by
  calc
    _ ≤ ∫ x, (P[(fun x => ‖f x‖) | m] x)^2 ∂P := by
      apply integral_mono_ae (hf.condExp (by norm_num)).norm.integrable_sq (hf.norm.condExp (by norm_num)).integrable_sq
      filter_upwards [norm_condExp_le (μ := P) (m := m) (f := f)] with x hx
      exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hx)).mpr hx
    _ ≤ _ := integral_condExp_sq_le hm hf.norm
end FormalDP
