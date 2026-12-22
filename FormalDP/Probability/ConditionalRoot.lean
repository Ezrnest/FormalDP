import FormalDP.Probability.ConditionalMoments
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Instances.Rat
import FormalDP.Analysis.Lp
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Probability / ConditionalRoot

Conditional square roots satisfy L² estimates derived from conditional Cauchy–Schwarz.
-/

section

/-! The nonlinear conditional square-root operation needed for DQM marginalization.
This module establishes its L² realization and a squared-error bound, not differentiability. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}
  [IsProbabilityMeasure μ]

def conditionalRoot (f : X → ℝ) (m : MeasurableSpace X) (μ : @Measure X m₀) : X → ℝ :=
  fun x => Real.sqrt (μ[(fun x => f x ^ 2) | m] x)

omit [IsProbabilityMeasure μ] in
theorem conditionalRoot_nonneg (f : X → ℝ) (x : X) :
    0 ≤ conditionalRoot f m μ x := Real.sqrt_nonneg _

omit [IsProbabilityMeasure μ] in
theorem conditionalRoot_sq (f : X → ℝ) :
    (fun x => conditionalRoot f m μ x ^ 2) =ᵐ[μ] μ[(fun x => f x ^ 2) | m] := by
  filter_upwards [condExp_nonneg (μ := μ) (m := m)
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x))] with x hx
  exact Real.sq_sqrt hx

omit [IsProbabilityMeasure μ] in
theorem conditionalRoot_memLp (f : X → ℝ) (hm : m ≤ m₀) :
    MemLp (conditionalRoot f m μ) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_stronglyMeasurable
      (stronglyMeasurable_condExp.mono hm)).aestronglyMeasurable).mpr
  exact integrable_condExp.congr (conditionalRoot_sq f).symm

theorem conditionalRoot_integral_sq (hm : m ≤ m₀) (f : X → ℝ) :
    (∫ x, conditionalRoot f m μ x ^ 2 ∂μ) = ∫ x, f x ^ 2 ∂μ := by
  rw [integral_congr_ae (conditionalRoot_sq f), integral_condExp hm]

/-- A scalar bound valid at zero as well as at positive square-root arguments. -/
theorem sqrt_sub_sq_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hna := Real.sqrt_nonneg a
  have hnb := Real.sqrt_nonneg b
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    have hs := Real.sqrt_le_sqrt hab
    nlinarith [mul_nonneg hna (sub_nonneg.mpr hs)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have hs := Real.sqrt_le_sqrt hba
    nlinarith [mul_nonneg hnb (sub_nonneg.mpr hs)]

omit [IsProbabilityMeasure μ] in
/-- Conditional square roots admit a pointwise squared-error bound from second moments. -/
theorem conditionalRoot_sub_sq_le (f g : X → ℝ) :
    (fun x => (conditionalRoot f m μ x - conditionalRoot g m μ x) ^ 2) ≤ᵐ[μ]
      (fun x => |μ[(fun x => f x ^ 2) | m] x - μ[(fun x => g x ^ 2) | m] x|) := by
  filter_upwards [condExp_nonneg (μ := μ) (m := m)
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x)),
    condExp_nonneg (μ := μ) (m := m)
    (Filter.Eventually.of_forall fun x => sq_nonneg (g x))] with x hx hy
  exact sqrt_sub_sq_le_abs_sub hx hy

/-- An integrated perturbation bound requiring only the original L² hypotheses. -/
theorem conditionalRoot_integral_sub_sq_le (hm : m ≤ m₀) {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (conditionalRoot f m μ x - conditionalRoot g m μ x) ^ 2 ∂μ) ≤
      ∫ x, |f x ^ 2 - g x ^ 2| ∂μ := by
  have hc := condExp_sub hf.integrable_sq hg.integrable_sq m
  have hn := norm_condExp_le (μ := μ) (m := m) (f := fun x => f x ^ 2 - g x ^ 2)
  have hle : (fun x => (conditionalRoot f m μ x - conditionalRoot g m μ x) ^ 2) ≤ᵐ[μ]
      μ[(fun x => |f x ^ 2 - g x ^ 2|) | m] := by
    filter_upwards [conditionalRoot_sub_sq_le f g, hc, hn] with x hx hc hn
    simp only [Pi.sub_apply] at hc
    rw [← hc] at hx
    simp only [Real.norm_eq_abs] at hn
    convert! hx.trans hn using 1
  calc
    _ ≤ ∫ x, μ[(fun x => |f x ^ 2 - g x ^ 2|) | m] x ∂μ :=
      integral_mono_ae ((conditionalRoot_memLp f hm).sub
        (conditionalRoot_memLp g hm)).integrable_sq integrable_condExp hle
    _ = _ := integral_condExp hm

end FormalDP
end

end

section

/-! Conditional Cauchy–Schwarz for the nonlinear square-root step of DQM marginalization. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}

theorem integrable_product_of_memLp_two {f g : X → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ := by
  convert! (memLp_one_iff_integrable.mp (show MemLp (g * f) 1 μ from hf.mul hg)) using 1
  funext x
  exact mul_comm _ _

/-- Conditional second moments of every real linear combination have the expected quadratic expansion. -/
theorem conditional_quadratic_eq {f g : X → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (r : ℝ) :
    (μ[(fun x => (f x + r * g x) ^ 2) | m]) =ᵐ[μ] fun x => μ[(fun x => f x ^ 2) | m] x +
      (2 * r) * μ[(fun x => f x * g x) | m] x +
        r ^ 2 * μ[(fun x => g x ^ 2) | m] x := by
  have hfg : Integrable (fun x => f x * g x) μ :=
    integrable_product_of_memLp_two hf hg
  have heq : (fun x => (f x + r * g x) ^ 2) =
      ((fun x => f x ^ 2) + (2 * r) • (fun x => f x * g x)) +
        r ^ 2 • (fun x => g x ^ 2) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  filter_upwards [
    condExp_add (hf.integrable_sq.add (hfg.smul (2 * r))) (hg.integrable_sq.smul (r ^ 2)) m,
    condExp_add hf.integrable_sq (hfg.smul (2 * r)) m,
    condExp_smul (μ := μ) (2 * r) (fun x => f x * g x) m,
    condExp_smul (μ := μ) (r ^ 2) (fun x => g x ^ 2) m] with x h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem conditional_quadratic_nonneg {f g : X → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (r : ℝ) :
    ∀ᵐ x ∂μ, 0 ≤ μ[(fun x => f x ^ 2) | m] x +
      (2 * r) * μ[(fun x => f x * g x) | m] x +
        r ^ 2 * μ[(fun x => g x ^ 2) | m] x := by
  filter_upwards [conditional_quadratic_eq hf hg r,
    condExp_nonneg (μ := μ) (m := m)
      (Filter.Eventually.of_forall fun x => sq_nonneg (f x + r * g x))] with x he hp
  rwa [← he]

/-- Squared conditional Cauchy–Schwarz, including vanishing conditional second moments. -/
theorem conditional_cauchySchwarz_sq {f g : X → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ∀ᵐ x ∂μ, (μ[(fun x => f x * g x) | m] x) ^ 2 ≤
      μ[(fun x => f x ^ 2) | m] x * μ[(fun x => g x ^ 2) | m] x := by
  have hrat : ∀ᵐ x ∂μ, ∀ q : ℚ,
      0 ≤ μ[(fun x => f x ^ 2) | m] x + (2 * (q : ℝ)) *
        μ[(fun x => f x * g x) | m] x + (q : ℝ) ^ 2 *
          μ[(fun x => g x ^ 2) | m] x :=
    (ae_all_iff).mpr (fun q => conditional_quadratic_nonneg hf hg q)
  filter_upwards [hrat] with x hx
  have hr (r : ℝ) : 0 ≤ μ[(fun x => f x ^ 2) | m] x + (2 * r) *
      μ[(fun x => f x * g x) | m] x + r ^ 2 * μ[(fun x => g x ^ 2) | m] x :=
    Rat.denseRange_cast.induction_on r (isClosed_le continuous_const (by fun_prop)) hx
  have hd := discrim_le_zero (fun r : ℝ => show
    0 ≤ μ[(fun x => g x ^ 2) | m] x * (r * r) +
      (2 * μ[(fun x => f x * g x) | m] x) * r + μ[(fun x => f x ^ 2) | m] x from
      by nlinarith [hr r])
  unfold discrim at hd
  nlinarith

end FormalDP
end

end

section

/-! Sharp L² contraction of the conditional square-root operation for DQM marginalization. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}

/-- Conditional reverse triangle inequality in squared form, valid at zero second moments. -/
theorem conditionalRoot_sub_sq_le_condExp {f g : X → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    (fun x => (conditionalRoot f m μ x - conditionalRoot g m μ x) ^ 2) ≤ᵐ[μ]
      μ[(fun x => (f x - g x) ^ 2) | m] := by
  have he := conditional_quadratic_eq (m := m) hf hg (-1)
  simp only [neg_mul, one_mul, ← sub_eq_add_neg, neg_one_sq, one_mul] at he
  filter_upwards [he, conditionalRoot_sq (m := m) f, conditionalRoot_sq (m := m) g,
    conditional_cauchySchwarz_sq (m := m) hf hg] with x he ha hb hc
  have hprod : (conditionalRoot f m μ x * conditionalRoot g m μ x) ^ 2 =
      μ[(fun x => f x ^ 2) | m] x * μ[(fun x => g x ^ 2) | m] x := by
    rw [mul_pow, ha, hb]
  have hcross : μ[(fun x => f x * g x) | m] x ≤
      conditionalRoot f m μ x * conditionalRoot g m μ x :=
    le_of_sq_le_sq (hc.trans_eq hprod.symm)
      (mul_nonneg (conditionalRoot_nonneg f x) (conditionalRoot_nonneg g x))
  nlinarith

variable [IsProbabilityMeasure μ]

/-- An input L² remainder passes through the conditional square root without enlargement. -/
theorem conditionalRoot_l2_contraction (hm : m ≤ m₀) {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (conditionalRoot f m μ x - conditionalRoot g m μ x) ^ 2 ∂μ) ≤
      ∫ x, (f x - g x) ^ 2 ∂μ := by
  calc
    _ ≤ ∫ x, μ[(fun x => (f x - g x) ^ 2) | m] x ∂μ :=
      integral_mono_ae ((conditionalRoot_memLp f hm).sub
        (conditionalRoot_memLp g hm)).integrable_sq integrable_condExp
        (conditionalRoot_sub_sq_le_condExp hf hg)
    _ = _ := integral_condExp hm

end FormalDP
end

end

section

/-! The candidate tangent to the conditional square root in DQM marginalization.
Its boundedness and linearity do not yet assert differentiability. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}

/-- Division by zero is zero; conditional Cauchy–Schwarz also forces the numerator to vanish. -/
def conditionalRootTangent (f g : X → ℝ) (m : MeasurableSpace X)
    (μ : @Measure X m₀) : X → ℝ :=
  fun x => μ[(fun x => f x * g x) | m] x / conditionalRoot f m μ x

theorem conditional_cross_zero_of_root_zero {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∀ᵐ x ∂μ, conditionalRoot f m μ x = 0 → μ[(fun x => f x * g x) | m] x = 0 := by
  filter_upwards [conditional_cauchySchwarz_sq (m := m) hf hg,
    conditionalRoot_sq (m := m) f] with x hc hs hz
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at hs
  rw [← hs, zero_mul] at hc
  exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))

theorem conditionalRootTangent_zero (f g : X → ℝ) (x : X)
    (hx : conditionalRoot f m μ x = 0) : conditionalRootTangent f g m μ x = 0 := by
  simp [conditionalRootTangent, hx]

/-- The conditional tangent energy is bounded by the conditional perturbation energy. -/
theorem conditionalRootTangent_sq_le {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∀ᵐ x ∂μ, conditionalRootTangent f g m μ x ^ 2 ≤ μ[(fun x => g x ^ 2) | m] x := by
  filter_upwards [conditional_cauchySchwarz_sq (m := m) hf hg,
    conditionalRoot_sq (m := m) f,
    condExp_nonneg (μ := μ) (m := m)
      (Filter.Eventually.of_forall fun x => sq_nonneg (g x))] with x hc hs hg0
  by_cases hz : conditionalRoot f m μ x = 0
  · simpa [conditionalRootTangent_zero f g x hz] using hg0
  · have hp : 0 < conditionalRoot f m μ x ^ 2 := sq_pos_of_ne_zero hz
    change (μ[(fun x => f x * g x) | m] x / conditionalRoot f m μ x) ^ 2 ≤ _
    rw [div_pow, div_le_iff₀ hp]
    rw [hs]
    nlinarith

theorem conditionalRootTangent_memLp (hm : m ≤ m₀) {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (conditionalRootTangent f g m μ) 2 μ := by
  apply (conditionalRoot_memLp g hm).mono'
  · exact ((stronglyMeasurable_condExp.mono hm).measurable.div
      (Real.continuous_sqrt.measurable.comp (stronglyMeasurable_condExp.mono hm).measurable)).aestronglyMeasurable
  · filter_upwards [conditionalRootTangent_sq_le (m := m) hf hg,
      conditionalRoot_sq (m := m) g] with x hc hs
    rw [← hs] at hc
    simpa only [Real.norm_eq_abs] using
      le_of_sq_le_sq (by simpa only [sq_abs] using hc)
        (conditionalRoot_nonneg g x)

/-- Linearity in the perturbation direction holds for almost-everywhere representatives. -/
theorem conditionalRootTangent_add {f g k : X → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hk : MemLp k 2 μ) :
    conditionalRootTangent f (g + k) m μ =ᵐ[μ]
      conditionalRootTangent f g m μ + conditionalRootTangent f k m μ := by
  have he : (fun x => f x * (g + k) x) =
      (fun x => f x * g x) + (fun x => f x * k x) := by
    funext x
    simp only [Pi.add_apply, mul_add]
  filter_upwards [condExp_add (integrable_product_of_memLp_two hf hg)
    (integrable_product_of_memLp_two hf hk) m] with x hx
  simp only [conditionalRootTangent, Pi.add_apply]
  simp only [Pi.add_apply] at he
  rw [he, hx]
  exact add_div _ _ _

theorem conditionalRootTangent_smul (f g : X → ℝ) (r : ℝ) :
    conditionalRootTangent f (r • g) m μ =ᵐ[μ] r • conditionalRootTangent f g m μ := by
  have he : (fun x => f x * (r • g) x) = r • (fun x => f x * g x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  filter_upwards [condExp_smul (μ := μ) r (fun x => f x * g x) m] with x hx
  simp only [conditionalRootTangent, Pi.smul_apply, smul_eq_mul]
  simp only [Pi.smul_apply, smul_eq_mul] at he
  rw [he, hx]
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

variable [IsProbabilityMeasure μ]

theorem conditionalRootTangent_integral_sq_le (hm : m ≤ m₀) {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, conditionalRootTangent f g m μ x ^ 2 ∂μ) ≤ ∫ x, g x ^ 2 ∂μ := by
  calc
    _ ≤ ∫ x, μ[(fun x => g x ^ 2) | m] x ∂μ :=
      integral_mono_ae (conditionalRootTangent_memLp hm hf hg).integrable_sq
        integrable_condExp (conditionalRootTangent_sq_le hf hg)
    _ = _ := integral_condExp hm

end FormalDP
end

end

section

/-! L²-space realization of conditional square roots and their tangent candidates. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- Conditional square root as an actual L² element. -/
def conditionalRootLp (hm : m ≤ m₀) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (conditionalRoot_memLp f hm).toLp (conditionalRoot f m μ)

omit [IsProbabilityMeasure μ] in
theorem conditionalRootLp_coe (hm : m ≤ m₀) (f : Lp ℝ 2 μ) :
    conditionalRootLp hm f =ᵐ[μ] conditionalRoot f m μ :=
  MemLp.coeFn_toLp _

/-- The nonlinear conditional square root preserves the norm. -/
theorem conditionalRootLp_norm (hm : m ≤ m₀) (f : Lp ℝ 2 μ) :
    ‖conditionalRootLp hm f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [real_l2_norm_sq, real_l2_norm_sq]
  calc
    _ = ∫ x, conditionalRoot f m μ x ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [conditionalRootLp_coe hm f] with x hx
      rw [hx]
    _ = _ := conditionalRoot_integral_sq hm f

/-- The nonlinear conditional square root is nonexpansive in L². -/
theorem conditionalRootLp_norm_sub_le (hm : m ≤ m₀) (f g : Lp ℝ 2 μ) :
    ‖conditionalRootLp hm f - conditionalRootLp hm g‖ ≤ ‖f - g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [real_l2_norm_sq, real_l2_norm_sq]
  have hleft : (∫ x, (conditionalRootLp hm f - conditionalRootLp hm g) x ^ 2 ∂μ) =
      ∫ x, (conditionalRoot f m μ x - conditionalRoot g m μ x) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (conditionalRootLp hm f) (conditionalRootLp hm g),
      conditionalRootLp_coe hm f, conditionalRootLp_coe hm g] with x hx hf hg
    simp only [hx, Pi.sub_apply, hf, hg]
  have hright : (∫ x, (f - g) x ^ 2 ∂μ) = ∫ x, (f x - g x) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx]
    rfl
  rw [hleft, hright]
  exact conditionalRoot_l2_contraction hm (Lp.memLp _) (Lp.memLp _)

theorem conditionalRootLp_lipschitz (hm : m ≤ m₀) :
    LipschitzWith 1 (conditionalRootLp (μ := μ) hm) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using conditionalRootLp_norm_sub_le hm f g

/-- The candidate tangent is an L² element before imposing directional support conditions. -/
def conditionalRootTangentLp (hm : m ≤ m₀) (f g : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (conditionalRootTangent_memLp hm (Lp.memLp f) (Lp.memLp g)).toLp
    (conditionalRootTangent f g m μ)

omit [IsProbabilityMeasure μ] in
theorem conditionalRootTangentLp_coe (hm : m ≤ m₀) (f g : Lp ℝ 2 μ) :
    conditionalRootTangentLp hm f g =ᵐ[μ] conditionalRootTangent f g m μ :=
  MemLp.coeFn_toLp _

theorem conditionalRootTangentLp_norm_le (hm : m ≤ m₀) (f g : Lp ℝ 2 μ) :
    ‖conditionalRootTangentLp hm f g‖ ≤ ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [real_l2_norm_sq, real_l2_norm_sq]
  calc
    _ = ∫ x, conditionalRootTangent f g m μ x ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [conditionalRootTangentLp_coe hm f g] with x hx
      rw [hx]
    _ ≤ _ := conditionalRootTangent_integral_sq_le hm (Lp.memLp _) (Lp.memLp _)

omit [IsProbabilityMeasure μ] in
/-- Changing the perturbation representative does not change the conditional tangent. -/
theorem conditionalRootTangent_congr_right {f g k : X → ℝ} (h : g =ᵐ[μ] k) :
    conditionalRootTangent f g m μ =ᵐ[μ] conditionalRootTangent f k m μ := by
  have he : (fun x => f x * g x) =ᵐ[μ] (fun x => f x * k x) := by
    filter_upwards [h] with x hx
    rw [hx]
  filter_upwards [condExp_congr_ae (m := m) he] with x hx
  simp only [conditionalRootTangent, hx]

omit [IsProbabilityMeasure μ] in
theorem conditionalRootTangentLp_add (hm : m ≤ m₀) (f g k : Lp ℝ 2 μ) :
    conditionalRootTangentLp hm f (g + k) =
      conditionalRootTangentLp hm f g + conditionalRootTangentLp hm f k := by
  apply Lp.ext
  filter_upwards [conditionalRootTangentLp_coe hm f (g + k),
    conditionalRootTangent_congr_right (m := m) (f := (f : X → ℝ)) (Lp.coeFn_add g k),
    conditionalRootTangent_add (m := m) (Lp.memLp f) (Lp.memLp g) (Lp.memLp k),
    Lp.coeFn_add (conditionalRootTangentLp hm f g) (conditionalRootTangentLp hm f k),
    conditionalRootTangentLp_coe hm f g, conditionalRootTangentLp_coe hm f k]
    with x h1 h2 h3 h4 h5 h6
  simp only [h1, h2, h3, h4, Pi.add_apply, h5, h6]

omit [IsProbabilityMeasure μ] in
theorem conditionalRootTangentLp_smul (hm : m ≤ m₀) (f g : Lp ℝ 2 μ) (r : ℝ) :
    conditionalRootTangentLp hm f (r • g) = r • conditionalRootTangentLp hm f g := by
  apply Lp.ext
  filter_upwards [conditionalRootTangentLp_coe hm f (r • g),
    conditionalRootTangent_congr_right (m := m) (f := (f : X → ℝ)) (Lp.coeFn_smul r g),
    conditionalRootTangent_smul (m := m) (μ := μ) f g r,
    Lp.coeFn_smul r (conditionalRootTangentLp hm f g), conditionalRootTangentLp_coe hm f g]
    with x h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, Pi.smul_apply, h5]

/-- The candidate derivative is a bounded linear operator on the full ambient L² space. -/
def conditionalRootTangentCLM (hm : m ≤ m₀) (f : Lp ℝ 2 μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ({ toFun := conditionalRootTangentLp hm f
     map_add' := conditionalRootTangentLp_add hm f
     map_smul' := fun r g => by
       simpa using conditionalRootTangentLp_smul hm f g r } :
       Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).mkContinuous 1
    (fun g => by simpa using conditionalRootTangentLp_norm_le hm f g)

theorem conditionalRootTangentCLM_apply (hm : m ≤ m₀) (f g : Lp ℝ 2 μ) :
    conditionalRootTangentCLM hm f g = conditionalRootTangentLp hm f g := rfl

theorem conditionalRootTangentCLM_norm_le (hm : m ≤ m₀) (f : Lp ℝ 2 μ) :
    ‖conditionalRootTangentCLM hm f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro g
  simpa only [conditionalRootTangentCLM_apply, one_mul] using
    conditionalRootTangentLp_norm_le hm f g

end FormalDP
end

end

section

/-! Strong measurability of L² families represented by jointly measurable functions. -/
noncomputable section
open MeasureTheory TopologicalSpace
namespace FormalDP

/-- Distances to fixed points detect measurability in a second-countable metric space. -/
theorem measurable_of_dist_sections {T H : Type*} [MeasurableSpace T]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (f : T → H) (h : ∀ v, Measurable (fun t => dist (f t) v)) : Measurable f := by
  have hb : IsTopologicalBasis {s : Set H | ∃ v r, s = Metric.ball v r} := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨v, r, rfl⟩
      exact Metric.isOpen_ball
    · intro a u ha hu
      obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp hu a ha
      exact ⟨Metric.ball a r, ⟨a, r, rfl⟩, Metric.mem_ball_self hr, hru⟩
  convert! measurable_generateFrom (α := T) _
  · exact BorelSpace.measurable_eq.trans hb.borel_eq_generateFrom
  · rintro _ ⟨v, r, rfl⟩
    exact measurableSet_lt (h v) measurable_const

variable {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    {Q : Measure Y} [SFinite Q]

/-- Joint representatives make the squared distance to each fixed L² element measurable. -/
theorem l2Family_dist_sq_measurable (F : T → Lp ℝ 2 Q) (f : T → Y → ℝ)
    (hf : Measurable (fun z : T × Y => f z.1 z.2))
    (hF : ∀ t, (fun y => F t y) =ᵐ[Q] f t) (g : Lp ℝ 2 Q) :
    Measurable (fun t => dist (F t) g ^ 2) := by
  have hm : Measurable (fun z : T × Y => (f z.1 z.2 - g z.2)^2) :=
    (hf.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).pow_const 2
  have he (t : T) : dist (F t) g ^ 2 = ∫ y, (f t y - g y)^2 ∂Q := by
    rw [dist_eq_norm, real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F t) g, hF t] with y hy hz
    simp only [hy, Pi.sub_apply, hz]
  simp_rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- A jointly measurable representative defines a strongly measurable L²-valued map.
The countable generation condition is used only through separability of the reference measure. -/
theorem l2Family_stronglyMeasurable [IsSeparable Q]
    (F : T → Lp ℝ 2 Q) (f : T → Y → ℝ)
    (hf : Measurable (fun z : T × Y => f z.1 z.2))
    (hF : ∀ t, (fun y => F t y) =ᵐ[Q] f t) : StronglyMeasurable F := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : MeasurableSpace (Lp ℝ 2 Q) := borel _
  letI : BorelSpace (Lp ℝ 2 Q) := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_dist_sections
  intro g
  have hm := (l2Family_dist_sq_measurable F f hf hF g).sqrt
  simpa only [Real.sqrt_sq (dist_nonneg)] using hm
end FormalDP
end

end
