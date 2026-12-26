import Mathlib.Probability.Moments.Variance
import FormalDP.LinearAlgebra.Euclidean
import FormalDP.LinearAlgebra.Factorization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Probability.Independence.Integration

/-!
# Probability / BoundedStatistics

Diameter bounds control the range and variance of globally measurable statistics.
-/

section

/-! Convexity of variance for dependent statistics on the same probability space. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem variance_convexCombination {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    variance (fun x => t * f x + (1 - t) * g x) μ ≤
      t * variance f μ + (1 - t) * variance g μ := by
  rw [variance_fun_add (hf.const_mul t) (hg.const_mul (1 - t)),
    variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right]
  have hn := variance_nonneg (X := fun x => f x - g x) (μ := μ)
  rw [variance_fun_sub hf hg] at hn
  nlinarith [mul_nonneg (mul_nonneg ht₀ (sub_nonneg.mpr ht₁)) hn]
end FormalDP
end

end

section

/-! Actual globally measurable statistics; manuscript `eq:def-diameter`.
The bound is pointwise on the whole sample space, including null inputs. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X H K : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Global sensitivity bound, not an essential diameter. -/
def DiameterLE (Φ : X → H) (D : ℝ) : Prop := ∀ x y, ‖Φ x - Φ y‖ ≤ D

/-- Extended supremum of all pairwise distances; unbounded statistics have diameter ∞. -/
def diameter (Φ : X → H) : ℝ≥0∞ := ⨆ x, ⨆ y, ENNReal.ofReal ‖Φ x - Φ y‖

omit [MeasurableSpace X] [NormedSpace ℝ H] in
theorem diameter_le_iff (Φ : X → H) {D : ℝ} (hD : 0 ≤ D) :
    diameter Φ ≤ ENNReal.ofReal D ↔ DiameterLE Φ D := by
  simp only [diameter, DiameterLE, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hD]

omit [MeasurableSpace X] [NormedSpace ℝ H] in
@[simp] theorem diameter_translate (Φ : X → H) (c : H) :
    diameter (fun x => Φ x + c) = diameter Φ := by
  simp [diameter, add_sub_add_right_eq_sub]

omit [MeasurableSpace X] [NormedSpace ℝ H] in
@[simp] theorem diameterLE_translate (Φ : X → H) (c : H) (D : ℝ) :
    DiameterLE (fun x => Φ x + c) D ↔ DiameterLE Φ D := by
  simp only [DiameterLE, add_sub_add_right_eq_sub]

omit [MeasurableSpace X] [NormedSpace ℝ H] in
theorem diameterLE_const (c : H) : DiameterLE (fun _ : X => c) 1 := by
  intro x y
  simp

omit [MeasurableSpace X] in
theorem DiameterLE.linear_contraction {Φ : X → H} {D : ℝ}
    (hΦ : DiameterLE Φ D) (T : H →L[ℝ] K) (hT : ‖T‖ ≤ 1) :
    DiameterLE (fun x => T (Φ x)) D := by
  intro x y
  calc
    ‖T (Φ x) - T (Φ y)‖ = ‖T (Φ x - Φ y)‖ := by rw [map_sub]
    _ ≤ ‖T‖ * ‖Φ x - Φ y‖ := T.le_opNorm _
    _ ≤ 1 * ‖Φ x - Φ y‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    _ ≤ D := by simpa using hΦ x y

omit [MeasurableSpace X] in
/-- Contractions do not increase the extended global diameter, even for unbounded functions. -/
theorem diameter_linear_contraction (Φ : X → H) (T : H →L[ℝ] K) (hT : ‖T‖ ≤ 1) :
    diameter (fun x => T (Φ x)) ≤ diameter Φ := by
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  apply le_trans (show ENNReal.ofReal ‖T (Φ x) - T (Φ y)‖ ≤
    ENNReal.ofReal ‖Φ x - Φ y‖ from ENNReal.ofReal_le_ofReal ?_)
    (show ENNReal.ofReal ‖Φ x - Φ y‖ ≤ diameter Φ from le_iSup₂_of_le x y le_rfl)
  rw [← map_sub]
  exact (T.le_opNorm _).trans
    (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg (Φ x - Φ y)))

/-- Finite-dimensional generators instantiate this with `H = E d`. -/
structure UnitDiameterStatistic (X H : Type*) [MeasurableSpace X] [MeasurableSpace H]
    [NormedAddCommGroup H] where
  toFun : X → H
  measurable_toFun : Measurable toFun
  diameter_le : DiameterLE toFun 1

namespace UnitDiameterStatistic
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

omit [NormedSpace ℝ H] in
/-- A global diameter bound implies a genuine pointwise norm bound, including
an empty sample space. No almost-everywhere modification is used. -/
theorem exists_norm_bound (Φ : UnitDiameterStatistic X H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Φ.toFun x‖ ≤ C := by
  classical
  by_cases hx : Nonempty X
  · let x₀ := Classical.choice hx
    refine ⟨1 + ‖Φ.toFun x₀‖, by positivity, ?_⟩
    intro x
    calc
      ‖Φ.toFun x‖ ≤ ‖Φ.toFun x - Φ.toFun x₀‖ + ‖Φ.toFun x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + ‖Φ.toFun x₀‖ := add_le_add (Φ.diameter_le x x₀) le_rfl
  · exact ⟨0, le_rfl, fun x => (hx ⟨x⟩).elim⟩

omit [NormedSpace ℝ H] in
/-- Bounded diameter implies every finite moment under a finite measure.
No chosen base point is stored in the statistic. The empty domain is covered. -/
theorem memLp (Φ : UnitDiameterStatistic X H) (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℝ≥0∞) : MemLp Φ.toFun q μ := by
  obtain ⟨C, _, hC⟩ := Φ.exists_norm_bound
  exact MemLp.of_bound Φ.measurable_toFun.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

def const (c : H) : UnitDiameterStatistic X H :=
  ⟨fun _ => c, measurable_const, diameterLE_const c⟩

def translate (Φ : UnitDiameterStatistic X H) (c : H) : UnitDiameterStatistic X H :=
  ⟨fun x => Φ.toFun x + c, Φ.measurable_toFun.add measurable_const,
    (diameterLE_translate _ _ _).mpr Φ.diameter_le⟩

def map (Φ : UnitDiameterStatistic X H) (T : H →L[ℝ] K) (hT : ‖T‖ ≤ 1) : UnitDiameterStatistic X K :=
  ⟨fun x => T (Φ.toFun x), T.continuous.measurable.comp Φ.measurable_toFun,
    Φ.diameter_le.linear_contraction T hT⟩
end UnitDiameterStatistic
end FormalDP
end

end

section

/-! Turning a positive global diameter certificate into a unit-diameter statistic. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [MeasurableSpace X] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- Positive rescaling preserves the pointwise, rather than essential, diameter guarantee. -/
theorem diameterLE_normalize (f : X → H) {D : ℝ} (hD : 0 < D) (hf : DiameterLE f D) :
    DiameterLE (fun x => D⁻¹ • f x) 1 := by
  intro x y
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD.le)]
  exact (mul_le_mul_of_nonneg_left (hf x y) (inv_nonneg.mpr hD.le)).trans_eq
    (inv_mul_cancel₀ hD.ne')

/-- A reusable normalization constructor for globally measurable bounded-diameter maps. -/
def statisticOfDiameter (f : X → H) (hm : Measurable f) {D : ℝ}
    (hD : 0 < D) (hf : DiameterLE f D) : UnitDiameterStatistic X H where
  toFun := fun x => D⁻¹ • f x
  measurable_toFun := hm.const_smul D⁻¹
  diameter_le := diameterLE_normalize f hD hf
end FormalDP
end

end

section

/-! Scalar oscillation and centered covariance bounds used in
`prop:directional-envelope-tv`. These helpers are independent of the score model. -/
noncomputable section
open MeasureTheory
namespace FormalDP
/-- The manuscript convention is sign(0) = 0. -/
def halfSign (r : ℝ) : ℝ := Real.sign r / 2

theorem halfSign_abs_le (r : ℝ) : |halfSign r| ≤ 1 / 2 := by
  rcases Real.sign_apply_eq r with h | h | h <;> norm_num [halfSign, h]

theorem mul_halfSign (r : ℝ) : r * halfSign r = |r| / 2 := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [halfSign, Real.sign_of_neg h, abs_of_neg h]
    ring
  · simp [halfSign]
  · rw [halfSign, Real.sign_of_pos h, abs_of_pos h]
    ring

theorem measurable_halfSign : Measurable halfSign := by
  unfold halfSign Real.sign
  apply Measurable.div_const
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

variable {X : Type*}

/-- A scalar function of diameter at most `D` can be centered in `[-D/2,D/2]`.
The supremum need not be attained. -/
theorem exists_scalar_center [Nonempty X] {f : X → ℝ} {D : ℝ}
    (hf : DiameterLE f D) : ∃ c : ℝ, ∀ x, |f x - c| ≤ D / 2 := by
  classical
  let x₀ : X := Classical.arbitrary X
  have hb : BddAbove (Set.range f) := by
    refine ⟨f x₀ + D, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx := (abs_le.mp (hf x x₀)).2
    linarith
  refine ⟨sSup (Set.range f) - D / 2, ?_⟩
  intro x
  have hu : f x ≤ sSup (Set.range f) := le_csSup hb ⟨x, rfl⟩
  have hl : sSup (Set.range f) ≤ f x + D := by
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨y, rfl⟩
    have hy := (abs_le.mp (hf y x)).2
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Sharp diameter bound for a scalar statistic paired with a centered L² function. -/
theorem abs_integral_mul_le_half_diameter {f g : X → ℝ} {D : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hd : DiameterLE f D)
    (hcenter : ∫ x, g x ∂μ = 0) :
    |∫ x, g x * f x ∂μ| ≤ D / 2 * ∫ x, |g x| ∂μ := by
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨c, hc⟩ := exists_scalar_center hd
  have hi : Integrable (fun x => g x * (f x - c)) μ :=
    memLp_one_iff_integrable.mp (hg.mul (hf.sub (memLp_const c)))
  have hgf : Integrable (fun x => g x * f x) μ :=
    memLp_one_iff_integrable.mp (hg.mul hf)
  have heq : (∫ x, g x * (f x - c) ∂μ) = ∫ x, g x * f x ∂μ := by
    simp only [mul_sub]
    rw [integral_sub hgf
      ((hg.integrable (by norm_num)).mul_const c), integral_mul_const,
      hcenter, zero_mul, sub_zero]
  rw [← heq]
  calc
    |∫ x, g x * (f x - c) ∂μ| ≤ ∫ x, |g x * (f x - c)| ∂μ :=
      by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => g x * (f x - c)) (μ := μ)
    _ ≤ ∫ x, D / 2 * |g x| ∂μ := by
      apply integral_mono hi.norm ((hg.integrable (by norm_num)).norm.const_mul _)
      intro x
      change |g x * (f x - c)| ≤ D / 2 * |g x|
      rw [abs_mul, mul_comm (D / 2)]
      exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _)
    _ = D / 2 * ∫ x, |g x| ∂μ := integral_const_mul _ _

/-- Global range width of a bounded real statistic. -/
def scalarOscillation {X : Type*} (f : X → ℝ) : ℝ :=
  sSup (Set.range f) - sInf (Set.range f)

theorem scalarOscillation_nonneg {X : Type*} [Nonempty X] (f : X → ℝ)
    (hu : BddAbove (Set.range f)) (hl : BddBelow (Set.range f)) :
    0 ≤ scalarOscillation f := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact sub_nonneg.mpr ((csInf_le hl ⟨x, rfl⟩).trans (le_csSup hu ⟨x, rfl⟩))

theorem diameterLE_scalarOscillation {X : Type*} (f : X → ℝ)
    (hu : BddAbove (Set.range f)) (hl : BddBelow (Set.range f)) :
    DiameterLE f (scalarOscillation f) := by
  intro x y
  rw [Real.norm_eq_abs, abs_le]
  have hxu := le_csSup hu (Set.mem_range_self x)
  have hyu := le_csSup hu (Set.mem_range_self y)
  have hxl := csInf_le hl (Set.mem_range_self x)
  have hyl := csInf_le hl (Set.mem_range_self y)
  dsimp [scalarOscillation]
  constructor <;> linarith

theorem scalarOscillation_le_of_diameterLE {X : Type*} [Nonempty X]
    (f : X → ℝ) {D : ℝ} (hD : DiameterLE f D) : scalarOscillation f ≤ D := by
  have hsup (y : X) : sSup (Set.range f) ≤ f y + D := by
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨x, rfl⟩
    have h := (abs_le.mp (hD x y)).2
    linarith
  have hinf : sSup (Set.range f) - D ≤ sInf (Set.range f) := by
    apply le_csInf (Set.range_nonempty f)
    rintro _ ⟨y, rfl⟩
    linarith [hsup y]
  dsimp [scalarOscillation]
  linarith

/-- The sharp centered pairing bound requires only L¹ for the score. -/
theorem abs_integral_mul_le_half_diameter_of_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} {D : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ) (hd : DiameterLE f D)
    (hcenter : ∫ x, g x ∂μ = 0) :
    |∫ x, g x * f x ∂μ| ≤ D / 2 * ∫ x, |g x| ∂μ := by
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨c, hc⟩ := exists_scalar_center hd
  have hfb (x : X) : |f x| ≤ D / 2 + |c| := by
    calc
      _ = |f x - c + c| := by congr 1; ring
      _ ≤ |f x - c| + |c| := abs_add_le _ _
      _ ≤ _ := add_le_add (hc x) le_rfl
  have hi : Integrable (fun x => g x * (f x - c)) μ :=
    hg.mul_bdd (hf.sub aestronglyMeasurable_const)
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hc x))
  have hgf : Integrable (fun x => g x * f x) μ :=
    hg.mul_bdd hf (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hfb x))
  have heq : (∫ x, g x * (f x - c) ∂μ) = ∫ x, g x * f x ∂μ := by
    simp only [mul_sub]
    rw [integral_sub hgf (hg.mul_const c), integral_mul_const, hcenter, zero_mul, sub_zero]
  rw [← heq]
  calc
    _ ≤ ∫ x, |g x * (f x - c)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => g x * (f x - c)) (μ := μ)
    _ ≤ ∫ x, D / 2 * |g x| ∂μ := by
      apply integral_mono hi.norm (hg.norm.const_mul _)
      intro x
      change |g x * (f x - c)| ≤ D / 2 * |g x|
      rw [abs_mul, mul_comm (D / 2)]
      exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-- The second moment dominates the squared mean under a probability measure. -/
theorem sq_integral_le_integral_sq {g : X → ℝ} (hg : MemLp g 2 μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  let m := ∫ x, g x ∂μ
  have hg₁ := hg.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hiMul : Integrable (fun x => (2 * m) * g x) μ := hg₁.const_mul _
  have hiSub : Integrable (fun x => g x ^ 2 - (2 * m) * g x) μ := hg.integrable_sq.sub hiMul
  have heq : (∫ x, (g x - m) ^ 2 ∂μ) = (∫ x, g x ^ 2 ∂μ) - m ^ 2 := by
    calc
      _ = ∫ x, (g x ^ 2 - (2 * m) * g x) + m ^ 2 ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = _ := by
        rw [integral_add hiSub (integrable_const (m ^ 2)),
          integral_sub hg.integrable_sq hiMul, integral_const_mul]
        simp only [integral_const, probReal_univ, one_smul]
        change (∫ x, g x ^ 2 ∂μ) - 2 * m * m + m ^ 2 = _
        ring
  have hn : 0 ≤ ∫ x, (g x - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (g x - m)
  rw [heq] at hn
  exact sub_nonneg.mp hn
end FormalDP
end

end

section

/-! Centered independent sums: exact second/fourth moment recursion and finite-sum bounds.
These are the sampling-moment dependencies of the fixed-statistic local upper bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Fourth-moment integrability includes every lower nonnegative integer power. -/
theorem integrable_pow_of_memLp_four {f : Ω → ℝ} (hf : MemLp f 4 μ)
    {k : ℕ} (hk : k ≤ 4) : Integrable (fun x => f x ^ k) μ := by
  apply (integrable_norm_iff (hf.aestronglyMeasurable.pow k)).mp
  have h : MemLp f (k : ℝ≥0∞) μ := hf.mono_exponent (by exact_mod_cast hk)
  simpa only [Pi.pow_apply, norm_pow] using h.integrable_norm_pow'

/-- Independent centered summands have the exact second and fourth moment recursion. -/
theorem independent_centered_add_moments {f g : Ω → ℝ}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) (hi : IndepFun f g μ)
    (hf0 : ∫ x, f x ∂μ = 0) (hg0 : ∫ x, g x ∂μ = 0) :
    (∫ x, (f x + g x) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) + (∫ x, g x ^ 2 ∂μ) ∧
    (∫ x, (f x + g x) ^ 4 ∂μ) = (∫ x, f x ^ 4 ∂μ) +
      6 * (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) + (∫ x, g x ^ 4 ∂μ) := by
  have hfp (k : ℕ) (hk : k ≤ 4) := integrable_pow_of_memLp_four hf hk
  have hgp (k : ℕ) (hk : k ≤ 4) := integrable_pow_of_memLp_four hg hk
  have hprod (j k : ℕ) (hj : j ≤ 4) (hk : k ≤ 4) :
      Integrable (fun x => f x ^ j * g x ^ k) μ :=
    (hi.comp (by fun_prop : Measurable (fun x : ℝ => x ^ j))
      (by fun_prop : Measurable (fun x : ℝ => x ^ k))).integrable_mul (hfp j hj) (hgp k hk)
  have he (j k : ℕ) : (∫ x, f x ^ j * g x ^ k ∂μ) =
      (∫ x, f x ^ j ∂μ) * (∫ x, g x ^ k ∂μ) :=
    (hi.comp (by fun_prop : Measurable (fun x : ℝ => x ^ j))
      (by fun_prop : Measurable (fun x : ℝ => x ^ k))).integral_fun_mul_eq_mul_integral
      (hf.aestronglyMeasurable.pow j) (hg.aestronglyMeasurable.pow k)
  constructor
  · have hpoly : (fun x => (f x + g x) ^ 2) =
        fun x => f x ^ 2 + 2 * (f x ^ 1 * g x ^ 1) + g x ^ 2 := by funext x; ring
    have hsum : Integrable (fun x => f x ^ 2 + 2 * (f x ^ 1 * g x ^ 1)) μ :=
      (hfp 2 (by norm_num)).add ((hprod 1 1 (by norm_num) (by norm_num)).const_mul 2)
    rw [hpoly, integral_add hsum (hgp 2 (by norm_num)),
      integral_add (hfp 2 (by norm_num)) ((hprod 1 1 (by norm_num) (by norm_num)).const_mul 2),
      integral_const_mul, he]
    simp [hf0, hg0]
  · have hpoly : (fun x => (f x + g x) ^ 4) = fun x =>
        f x ^ 4 + 4 * (f x ^ 3 * g x ^ 1) + 6 * (f x ^ 2 * g x ^ 2) +
          4 * (f x ^ 1 * g x ^ 3) + g x ^ 4 := by funext x; ring
    rw [hpoly]
    have h31 := (hprod 3 1 (by norm_num) (by norm_num)).const_mul 4
    have h22 := (hprod 2 2 (by norm_num) (by norm_num)).const_mul 6
    have h13 := (hprod 1 3 (by norm_num) (by norm_num)).const_mul 4
    have hS1 : Integrable (fun x => f x ^ 4 + 4 * (f x ^ 3 * g x ^ 1)) μ := (hfp 4 le_rfl).add h31
    have hS2 : Integrable (fun x => f x ^ 4 + 4 * (f x ^ 3 * g x ^ 1) + 6 * (f x ^ 2 * g x ^ 2)) μ := hS1.add h22
    have hS3 : Integrable (fun x => f x ^ 4 + 4 * (f x ^ 3 * g x ^ 1) + 6 * (f x ^ 2 * g x ^ 2) + 4 * (f x ^ 1 * g x ^ 3)) μ := hS2.add h13
    rw [integral_add hS3 (hgp 4 le_rfl), integral_add hS2 h13,
      integral_add hS1 h22, integral_add (hfp 4 le_rfl) h31]
    simp only [integral_const_mul]
    rw [he 3 1, he 2 2, he 1 3]
    simp only [pow_one, hf0, hg0, mul_zero, zero_mul, add_zero]
    ring
/-- Independent centered summands with second and fourth moments at most one
have sum moments at most N and 3N². Identical distributions are not required. -/
theorem independent_centered_sum_moment_bounds {ι : Type*} (f : ι → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 4 μ) (hi : iIndepFun f μ)
    (h0 : ∀ i, ∫ x, f i x ∂μ = 0)
    (h2 : ∀ i, (∫ x, f i x ^ 2 ∂μ) ≤ 1)
    (h4 : ∀ i, (∫ x, f i x ^ 4 ∂μ) ≤ 1) (s : Finset ι) :
    (∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ) ≤ (s.card : ℝ) ∧
    (∫ x, (∑ i ∈ s, f i x) ^ 4 ∂μ) ≤ 3 * (s.card : ℝ) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : MemLp (fun x => ∑ i ∈ s, f i x) 4 μ := memLp_finsetSum s (fun i _ => hf i)
    have hs0 : (∫ x, ∑ i ∈ s, f i x ∂μ) = 0 := by
      rw [integral_finsetSum s (fun i _ => (hf i).integrable (by norm_num))]
      simp [h0]
    have hind : IndepFun (fun x => ∑ i ∈ s, f i x) (f a) μ := by
      convert hi.indepFun_finsetSum_of_notMem₀ (fun i => (hf i).aemeasurable) ha using 1
      funext x
      simp only [Finset.sum_apply]
    obtain ⟨he2, he4⟩ := independent_centered_add_moments hs (hf a) hind hs0 (h0 a)
    have hs2 : 0 ≤ ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have ha2 : 0 ≤ ∫ x, f a x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hm := mul_le_mul ih.1 (h2 a) ha2 (Nat.cast_nonneg s.card)
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have heq (k : ℕ) : (∫ x, (f a x + ∑ i ∈ s, f i x) ^ k ∂μ) =
        ∫ x, ((∑ i ∈ s, f i x) + f a x) ^ k ∂μ := by
      congr 1
      funext x
      rw [add_comm]
    rw [heq 2, heq 4, he2, he4]
    constructor
    · linarith [ih.1, h2 a]
    · nlinarith [ih.2, h4 a]

/-- Scaling the same independent centered sum gives the sample-mean moment rates.
The empty mean has zero moments and is included through totalized inverses. -/
theorem independent_centered_mean_moment_bounds {n : ℕ} (f : Fin n → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 4 μ) (hi : iIndepFun f μ)
    (h0 : ∀ i, ∫ x, f i x ∂μ = 0)
    (h2 : ∀ i, (∫ x, f i x ^ 2 ∂μ) ≤ 1)
    (h4 : ∀ i, (∫ x, f i x ^ 4 ∂μ) ≤ 1) :
    (∫ x, ((n : ℝ)⁻¹ * ∑ i, f i x) ^ 2 ∂μ) ≤ (n : ℝ)⁻¹ ∧
    (∫ x, ((n : ℝ)⁻¹ * ∑ i, f i x) ^ 4 ∂μ) ≤ 3 * (n : ℝ)⁻¹ ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨hb2, hb4⟩ := independent_centered_sum_moment_bounds f hf hi h0 h2 h4 Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hb2 hb4
  simp only [mul_pow, integral_const_mul]
  constructor
  · have hm := mul_le_mul_of_nonneg_left hb2 (sq_nonneg (n : ℝ)⁻¹)
    have he : (n : ℝ)⁻¹ ^ 2 * n = (n : ℝ)⁻¹ := by field_simp
    simpa only [he] using hm
  · have hm := mul_le_mul_of_nonneg_left hb4 (show 0 ≤ (n : ℝ)⁻¹ ^ 4 by positivity)
    have he : (n : ℝ)⁻¹ ^ 4 * (3 * (n : ℝ) ^ 2) = 3 * (n : ℝ)⁻¹ ^ 2 := by field_simp
    simpa only [he] using hm
/-- Exact second moments of centered independent sums require only L². -/
theorem independent_centered_sum_second_moment {ι : Type*} (f : ι → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 2 μ) (hi : iIndepFun f μ)
    (h0 : ∀ i, ∫ x, f i x ∂μ = 0) (s : Finset ι) :
    (∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ) = ∑ i ∈ s, ∫ x, f i x ^ 2 ∂μ := by
  have hs : MemLp (fun x => ∑ i ∈ s, f i x) 2 μ := memLp_finsetSum s (fun i _ => hf i)
  have hs0 : (∫ x, ∑ i ∈ s, f i x ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hf i).integrable (by norm_num))]
    simp [h0]
  have hv := IndepFun.variance_sum (s := s) (fun i _ => hf i)
    (fun i _ j _ hij => hi.indepFun hij)
  have hfun : (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x := by
    funext x
    simp only [Finset.sum_apply]
  rw [hfun, variance_eq_integral hs.aemeasurable, hs0] at hv
  simp only [sub_zero] at hv
  rw [hv]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_eq_integral (hf i).aemeasurable, h0 i]
  simp

end FormalDP
end

end

/-! Support functions of globally diameter-bounded statistics. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace NNReal
namespace FormalDP.UnitDiameterStatistic
variable {X H : Type*} [MeasurableSpace X] [Nonempty X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The support function of the statistic's actual range, not its essential range. -/
def support (Φ : UnitDiameterStatistic X H) (v : H) : ℝ := ⨆ x, ⟪v, Φ.toFun x⟫

omit [Nonempty X] in
theorem support_bddAbove (Φ : UnitDiameterStatistic X H) (v : H) :
    BddAbove (Set.range fun x => ⟪v, Φ.toFun x⟫) := by
  obtain ⟨C, hC, hb⟩ := Φ.exists_norm_bound
  refine ⟨‖v‖ * C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))

omit [Nonempty X] in
theorem inner_le_support (Φ : UnitDiameterStatistic X H) (v : H) (x : X) :
    ⟪v, Φ.toFun x⟫ ≤ Φ.support v := le_ciSup (Φ.support_bddAbove v) x

omit [BorelSpace H] [SecondCountableTopology H] in
theorem support_width_le (Φ : UnitDiameterStatistic X H) (v : H) :
    Φ.support v + Φ.support (-v) ≤ ‖v‖ := by
  have hxy (x y : X) : ⟪v, Φ.toFun x⟫ + ⟪-v, Φ.toFun y⟫ ≤ ‖v‖ := by
    rw [inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right]
    exact (real_inner_le_norm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left (Φ.diameter_le x y) (norm_nonneg v))
  have hy (y : X) : Φ.support v ≤ ‖v‖ - ⟪-v, Φ.toFun y⟫ :=
    ciSup_le fun x => by linarith [hxy x y]
  have hh : Φ.support (-v) ≤ ‖v‖ - Φ.support v :=
    ciSup_le fun y => by linarith [hy y]
  linarith

theorem support_sub_le (Φ : UnitDiameterStatistic X H) {C : ℝ}
    (hb : ∀ x, ‖Φ.toFun x‖ ≤ C) (v w : H) :
    Φ.support v - Φ.support w ≤ C * ‖v - w‖ := by
  have h : Φ.support v ≤ Φ.support w + C * ‖v - w‖ := by
    apply ciSup_le
    intro x
    have hi := Φ.inner_le_support w x
    have hn := (real_inner_le_norm (v - w) (Φ.toFun x)).trans
      (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg (v - w)))
    rw [inner_sub_left] at hn
    nlinarith
  linarith

theorem support_lipschitz (Φ : UnitDiameterStatistic X H) {C : ℝ≥0}
    (hb : ∀ x, ‖Φ.toFun x‖ ≤ C) : LipschitzWith C Φ.support := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [Real.dist_eq, dist_eq_norm]
  apply abs_le.mpr
  have h₁ := Φ.support_sub_le hb v w
  have h₂ := Φ.support_sub_le hb w v
  rw [norm_sub_rev] at h₂
  constructor <;> linarith

theorem support_continuous (Φ : UnitDiameterStatistic X H) : Continuous Φ.support := by
  obtain ⟨C, hC, hb⟩ := Φ.exists_norm_bound
  exact (Φ.support_lipschitz (C := ⟨C, hC⟩) hb).continuous

omit [BorelSpace H] [SecondCountableTopology H] in
@[simp] theorem support_zero (Φ : UnitDiameterStatistic X H) : Φ.support 0 = 0 := by
  simp [support]

/-- A common range bound also controls the absolute value of the support function. -/
theorem norm_support_le (Φ : UnitDiameterStatistic X H) {C : ℝ≥0}
    (hb : ∀ x, ‖Φ.toFun x‖ ≤ C) (v : H) : ‖Φ.support v‖ ≤ C * ‖v‖ := by
  simpa using (Φ.support_lipschitz hb).dist_le_mul v 0

end FormalDP.UnitDiameterStatistic
end

open scoped RealInnerProductSpace
namespace FormalDP
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
/-- The exact pairwise-distance identity for centered finite configurations. -/
theorem centeredConfiguration_pairwise_energy (v : Fin k → H) (hv : ∑ i, v i = 0) :
    (∑ i, ∑ j, ‖v i - v j‖^2) = 2 * (k : ℝ) * ∑ i, ‖v i‖^2 := by
  simp_rw [norm_sub_sq_real]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← inner_sum, hv, inner_zero_right, mul_zero, sub_zero]
  ring

/-- A centered diameter-one configuration has total energy at most (k-1)/2.
The output Hilbert dimension is arbitrary. -/
theorem centeredConfiguration_energy_le (v : Fin k → H) (hk : 0 < k)
    (hv : ∑ i, v i = 0) (hd : ∀ i j, ‖v i - v j‖ ≤ 1) :
    (∑ i, ‖v i‖^2) ≤ ((k : ℝ) - 1) / 2 := by
  have hp : ∀ i j, ‖v i - v j‖^2 ≤ 1 - (if i = j then 1 else 0 : ℝ) := by
    intro i j
    by_cases he : i = j
    · subst j; simp
    · simp only [he, ↓reduceIte, sub_zero]
      nlinarith [hd i j, norm_nonneg (v i - v j)]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hp i j))
  rw [centeredConfiguration_pairwise_energy v hv] at hh
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hh
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  nlinarith
end FormalDP
namespace FormalDP
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
/-- The sharp energy identity when every distinct pair has distance one. -/
theorem centeredConfiguration_energy_eq (v : Fin k → H) (hk : 0 < k)
    (hv : ∑ i, v i = 0) (hd : ∀ i j, i ≠ j → ‖v i - v j‖^2 = 1) :
    (∑ i, ‖v i‖^2) = ((k : ℝ) - 1) / 2 := by
  have hp : ∀ i j, ‖v i - v j‖^2 = 1 - (if i = j then 1 else 0 : ℝ) := by
    intro i j
    by_cases he : i = j
    · subst j; simp
    · simp [he, hd i j he]
  have hh := centeredConfiguration_pairwise_energy v hv
  simp_rw [hp] at hh
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hh
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  apply (mul_right_inj' hk'.ne').mp
  nlinarith

noncomputable def centerConfiguration (v : Fin k → H) : Fin k → H :=
  fun i => v i - (k : ℝ)⁻¹ • ∑ j, v j

theorem centerConfiguration_sum (v : Fin k → H) (hk : 0 < k) :
    ∑ i, centerConfiguration v i = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  simp [centerConfiguration, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, hk']

theorem centerConfiguration_sub (v : Fin k → H) (i j : Fin k) :
    centerConfiguration v i - centerConfiguration v j = v i - v j := by
  simp only [centerConfiguration]
  abel

theorem centerConfiguration_energy_le (v : Fin k → H) (hk : 0 < k)
    (hd : ∀ i j, ‖v i - v j‖ ≤ 1) :
    (∑ i, ‖centerConfiguration v i‖^2) ≤ ((k : ℝ) - 1) / 2 := by
  apply centeredConfiguration_energy_le _ hk (centerConfiguration_sum v hk)
  simpa only [centerConfiguration_sub] using hd
end FormalDP
namespace FormalDP
/-- Canonical centered regular-simplex vertices of unit pairwise distance. -/
noncomputable def regularSimplexVertex (k : ℕ) (i : Fin k) : E k :=
  (Real.sqrt 2)⁻¹ • centerConfiguration (EuclideanSpace.basisFun (Fin k) ℝ) i

theorem regularSimplexVertex_sum {k : ℕ} (hk : 0 < k) :
    ∑ i, regularSimplexVertex k i = 0 := by
  simp only [regularSimplexVertex, ← Finset.smul_sum, centerConfiguration_sum _ hk, smul_zero]

theorem regularSimplexVertex_dist_sq {k : ℕ} (i j : Fin k) :
    ‖regularSimplexVertex k i - regularSimplexVertex k j‖^2 =
      if i = j then 0 else 1 := by
  by_cases he : i = j
  · subst j; simp
  · have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    rw [ite_eq_right he]
    simp only [regularSimplexVertex, ← smul_sub, centerConfiguration_sub,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
    have hb : ‖EuclideanSpace.basisFun (Fin k) ℝ i - EuclideanSpace.basisFun (Fin k) ℝ j‖^2 = 2 := by
      rw [norm_sub_sq_real]
      norm_num [EuclideanSpace.basisFun_apply, he, EuclideanSpace.inner_single_right]
    rw [hb, hs]
    norm_num

theorem regularSimplexVertex_energy {k : ℕ} (hk : 0 < k) :
    (∑ i, ‖regularSimplexVertex k i‖^2) = ((k : ℝ) - 1) / 2 := by
  apply centeredConfiguration_energy_eq _ hk (regularSimplexVertex_sum hk)
  intro i j hij
  simpa [hij] using regularSimplexVertex_dist_sq i j
end FormalDP
namespace FormalDP
theorem regularSimplexVertex_diameter {k : ℕ} (i j : Fin k) :
    ‖regularSimplexVertex k i - regularSimplexVertex k j‖ ≤ 1 := by
  have hh := regularSimplexVertex_dist_sq i j
  split_ifs at hh <;> nlinarith [norm_nonneg (regularSimplexVertex k i - regularSimplexVertex k j)]
end FormalDP

namespace FormalDP
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {p : ℕ}
/-- Means under any two probability laws retain the statistic's global diameter bound. -/
theorem UnitDiameterStatistic.integral_sub_integral_le (Φ : UnitDiameterStatistic X (E p))
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ‖(∫ x, Φ.toFun x ∂P) - ∫ x, Φ.toFun x ∂Q‖ ≤ 1 := by
  have hiP := (Φ.memLp P 1).integrable le_rfl
  have hiQ := (Φ.memLp Q 1).integrable le_rfl
  have hx (x : X) : ‖Φ.toFun x - ∫ y, Φ.toFun y ∂Q‖ ≤ 1 := by
    have hh := norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun y => Φ.diameter_le x y)) (μ := Q)
    rw [integral_sub (integrable_const _) hiQ, integral_const] at hh
    simpa using hh
  have hh := norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hx) (μ := P)
  rw [integral_sub hiP (integrable_const _), integral_const] at hh
  simpa using hh

end FormalDP

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
theorem memLp_of_ellipsoid_diameter (ψ : X → E p) (hm : Measurable ψ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (hd : ∀ x y, ⟪ψ x-ψ y, (operatorMatrix p).symm Q⁻¹ (ψ x-ψ y)⟫ ≤ 1)
    (q : ℝ≥0∞) : MemLp ψ q μ := by
  have hpos : PositiveSemidefinite ((operatorMatrix p).symm Q⁻¹) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [(operatorMatrix p).apply_symm_apply]
    exact hQ.inv.posSemidef
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hpos
  let Φ : UnitDiameterStatistic X (E p) := {
    toFun := fun x => A (ψ x)
    measurable_toFun := A.continuous.measurable.comp hm
    diameter_le := by
      intro x y
      have hh := hd x y
      rw [← hA, gram_inner, real_inner_self_eq_norm_sq] at hh
      rw [← map_sub]
      nlinarith [norm_nonneg (A (ψ x-ψ y))] }
  have hg : (operatorMatrix p A).transpose * operatorMatrix p A = Q⁻¹ := by
    rw [← operatorMatrix_gram, hA, (operatorMatrix p).apply_symm_apply]
  have hi : (operatorMatrix p A).det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_transpose, hz, zero_mul] at hh
    exact hQ.inv.det_pos.ne' hh.symm
  let B := (operatorMatrix p).symm (operatorMatrix p A)⁻¹
  have hb : B.comp A = ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [operatorMatrix_comp]
    rw [show operatorMatrix p B = (operatorMatrix p A)⁻¹ from (operatorMatrix p).apply_symm_apply _]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi)]
    exact (LinearMap.toMatrix_id _).symm
  have he : (fun x => B (Φ.toFun x)) = ψ := by
    funext x
    exact congrArg (fun T : E p →L[ℝ] E p => T (ψ x)) hb
  simpa only [he] using (Φ.memLp μ q).continuousLinearMap_comp B
end FormalDP

namespace FormalDP
open scoped RealInnerProductSpace ENNReal
variable {X Y : Type*} {p : ℕ}
theorem diameterLE_of_mem_closedConvexHull (f : X → E p) {D : ℝ} (hD : 0 ≤ D)
    (hf : DiameterLE f D) (g : Y → E p)
    (hg : ∀ y, g y ∈ closure (convexHull ℝ (Set.range f))) : DiameterLE g D := by
  have hb : Metric.ediam (Set.range f) ≤ ENNReal.ofReal D := by
    apply Metric.ediam_le
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simpa only [edist_dist, dist_eq_norm] using ENNReal.ofReal_le_ofReal (hf x y)
  intro x y
  have hh := Metric.edist_le_ediam_of_mem (hg x) (hg y)
  rw [Metric.ediam_closure, convexHull_ediam] at hh
  have ht := hh.trans hb
  simpa only [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff hD] using ht

theorem ellipsoid_bound_of_mem_closedConvexHull (f : X → E p)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (hf : ∀ x y, ⟪f x-f y, (operatorMatrix p).symm Q⁻¹ (f x-f y)⟫ ≤ 1)
    (g : Y → E p) (hg : ∀ y, g y ∈ closure (convexHull ℝ (Set.range f))) :
    ∀ x y, ⟪g x-g y, (operatorMatrix p).symm Q⁻¹ (g x-g y)⟫ ≤ 1 := by
  have hpos : PositiveSemidefinite ((operatorMatrix p).symm Q⁻¹) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [(operatorMatrix p).apply_symm_apply]
    exact hQ.inv.posSemidef
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hpos
  have hd : DiameterLE (fun x => A (f x)) 1 := by
    intro x y
    have hh := hf x y
    rw [← hA, gram_inner, real_inner_self_eq_norm_sq] at hh
    rw [← map_sub]
    nlinarith [norm_nonneg (A (f x-f y))]
  have hm (y : Y) : A (g y) ∈ closure (convexHull ℝ (Set.range (fun x => A (f x)))) := by
    have hh := mem_closure_image A.continuous.continuousAt (hg y)
    have he : A '' convexHull ℝ (Set.range f) = convexHull ℝ (Set.range (fun x => A (f x))) := by
      simpa [← Set.range_comp, Function.comp_def] using A.toLinearMap.image_convexHull (Set.range f)
    rwa [he] at hh
  have hb := diameterLE_of_mem_closedConvexHull (fun x => A (f x)) (by norm_num) hd
    (fun y => A (g y)) hm
  intro x y
  rw [← hA, gram_inner, real_inner_self_eq_norm_sq, map_sub]
  exact pow_le_one₀ (norm_nonneg _) (hb x y)

end FormalDP

namespace FormalDP
open scoped RealInnerProductSpace
variable {p : ℕ}
/-- A full-input positive definite ellipsoid diameter constraint gives a uniform norm bound.
No measurability or probability hypothesis is needed. -/
theorem exists_norm_bound_of_ellipsoid_diameter {X : Type*} (ψ : X → E p) (x₀ : X)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (hd : ∀ x y, ⟪ψ x - ψ y, (operatorMatrix p).symm Q⁻¹ (ψ x - ψ y)⟫ ≤ 1) :
    ∃ C : ℝ, ∀ x, ‖ψ x‖ ≤ C := by
  have hpos : PositiveSemidefinite ((operatorMatrix p).symm Q⁻¹) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [(operatorMatrix p).apply_symm_apply]
    exact hQ.inv.posSemidef
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hpos
  have hg : (operatorMatrix p A).transpose * operatorMatrix p A = Q⁻¹ := by
    rw [← operatorMatrix_gram, hA, (operatorMatrix p).apply_symm_apply]
  have hi : (operatorMatrix p A).det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_transpose, hz, zero_mul] at hh
    exact hQ.inv.det_pos.ne' hh.symm
  let B := (operatorMatrix p).symm (operatorMatrix p A)⁻¹
  have hb : B.comp A = ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [operatorMatrix_comp]
    rw [show operatorMatrix p B = (operatorMatrix p A)⁻¹ from (operatorMatrix p).apply_symm_apply _]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi)]
    exact (LinearMap.toMatrix_id _).symm
  refine ⟨‖B‖ * (1 + ‖A (ψ x₀)‖), fun x => ?_⟩
  have hd' : ‖A (ψ x - ψ x₀)‖ ≤ 1 := by
    have hh := hd x x₀
    rw [← hA, gram_inner, real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (A (ψ x - ψ x₀))]
  have ha : ‖A (ψ x)‖ ≤ 1 + ‖A (ψ x₀)‖ := by
    have he : A (ψ x) = A (ψ x - ψ x₀) + A (ψ x₀) := by rw [map_sub]; abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hd' le_rfl)
  have he : B (A (ψ x)) = ψ x := congrArg (fun T : E p →L[ℝ] E p => T (ψ x)) hb
  rw [← he]
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg B))

end FormalDP

noncomputable section
open MeasureTheory
namespace FormalDP
/-! Shared full-sign counterparts of the bounded half-sign statistics. -/

theorem measurable_realSign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

theorem realSign_abs_le_one (z : ℝ) : |Real.sign z| ≤ 1 := by
  obtain hz | rfl | hz := lt_trichotomy z 0
  · rw [Real.sign_of_neg hz]
    norm_num
  · simp
  · rw [Real.sign_of_pos hz]
    norm_num

theorem realSign_mul_self (z : ℝ) : Real.sign z * z = |z| := by
  obtain hz | rfl | hz := lt_trichotomy z 0
  · rw [Real.sign_of_neg hz, abs_of_neg hz]
    ring
  · simp
  · rw [Real.sign_of_pos hz, abs_of_pos hz]
    simp

end FormalDP
end
