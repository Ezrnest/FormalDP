import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import FormalDP.Probability.IID
import FormalDP.Analysis.Asymptotics
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import FormalDP.LinearAlgebra.Factorization
import FormalDP.Probability.WeakConvergence

/-!
# Probability / LimitTheorems

Characteristic function estimates give Gaussian limits for bounded triangular arrays.
-/

section

/-! Uniform characteristic-function remainder for bounded centered observations.
The bound is independent of the observation law and is suitable for triangular arrays. -/
noncomputable section
open MeasureTheory Filter Complex
open scoped Topology
namespace FormalDP

/-- A quantitative third-order remainder, valid at every real argument. -/
theorem norm_exp_imaginary_remainder_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * I) - (1 + (x : ℂ) * I - (x : ℂ)^2 / 2)‖ ≤
      |x|^3 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((x : ℂ) * I) 3
  have he : (∑ m ∈ Finset.range 3, ((x : ℂ) * I)^m / m.factorial) =
      1 + (x : ℂ) * I - (x : ℂ)^2 / 2 := by
    norm_num [Finset.sum_range_succ, mul_pow, Complex.I_sq]
    ring
  rw [he] at h
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] using h

/-- Uniform cubic characteristic-function error with only a boundedness,
centering, and measurability assumption on each observation law. -/
theorem charFun_centered_bounded_remainder
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂P, |X x| ≤ B) (h0 : ∫ x, X x ∂P = 0) (t : ℝ) :
    ‖charFun (P.map X) t - (1 - (t : ℂ)^2 * (∫ x, X x ^ 2 ∂P) / 2)‖ ≤
      |t|^3 * B^3 * Real.exp (|t| * B) := by
  have hm : MemLp X 2 P := MemLp.of_bound hX.aestronglyMeasurable B (by simpa using hb)
  have hi : Integrable X P := hm.integrable (by norm_num)
  have hi2 : Integrable (fun x => X x ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using hm.integrable_norm_pow'
  let f := fun x => Complex.exp (((t * X x : ℝ) : ℂ) * I)
  let q := fun x => (1 + (t : ℂ) * X x * I - (t : ℂ)^2 * (X x : ℂ)^2 / 2)
  have hfi : Integrable f P := Integrable.of_bound (by fun_prop) 1
    (Eventually.of_forall fun x => by
      dsimp only [f]
      rw [Complex.norm_exp_ofReal_mul_I])
  have hlin : Integrable (fun x => (t : ℂ) * X x * I) P :=
    ((hi.ofReal (𝕜 := ℂ)).const_mul (t : ℂ)).mul_const I
  have hquad : Integrable (fun x => (t : ℂ)^2 * (X x : ℂ)^2 / 2) P := by
    have hh : Integrable (fun x => (t : ℂ)^2 * ((X x ^ 2 : ℝ) : ℂ) / (2 : ℂ)) P :=
      (((hi2.ofReal (𝕜 := ℂ)).const_mul ((t : ℂ)^2)).div_const (2 : ℂ))
    simpa only [Complex.ofReal_pow] using hh
  have hqi : Integrable q P := (integrable_const 1 |>.add hlin).sub hquad
  have heq : (∫ x, f x - q x ∂P) =
      charFun (P.map X) t - (1 - (t : ℂ)^2 * (∫ x, X x ^ 2 ∂P) / 2) := by
    rw [integral_sub hfi hqi]
    congr 1
    · rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
      simp only [f, Complex.ofReal_mul]
    · dsimp only [q]
      have hsum : Integrable (fun x => (1 : ℂ) + (t : ℂ) * X x * I) P :=
        (integrable_const 1).add hlin
      rw [integral_sub hsum hquad, integral_add (integrable_const (1 : ℂ)) hlin]
      simp only [integral_const_mul, integral_mul_const, integral_div,
        ← Complex.ofReal_pow, integral_complex_ofReal, h0]
      simp
  rw [← heq]
  suffices hh : ∀ᵐ x ∂P, ‖f x - q x‖ ≤ |t|^3 * B^3 * Real.exp (|t| * B) by
    simpa using norm_integral_le_of_norm_le_const hh
  filter_upwards [hb] with x hx
  have ht := norm_exp_imaginary_remainder_le (t * X x)
  have he : f x - q x = Complex.exp (((t * X x : ℝ) : ℂ) * I) -
      (1 + ((t * X x : ℝ) : ℂ) * I - ((t * X x : ℝ) : ℂ)^2 / 2) := by
    simp only [f, q, Complex.ofReal_mul]; ring
  rw [he]
  apply ht.trans
  rw [abs_mul, mul_pow]
  gcongr
/-- Characteristic-function limit for bounded centered triangular rows.
Both the observation law and its variance may vary with n; the row length
can be any diverging integer sequence and its variance limit may be zero. -/
theorem bounded_triangular_charFun_pow_tendsto_of_rowSize
    {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ∀ᵐ x ∂P n, |X n x| ≤ B) (h0 : ∀ n, ∫ x, X n x ∂P n = 0)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) {a v : ℝ}
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) * u n ^ 2) atTop (𝓝 a))
    (hv : Tendsto (fun n => ∫ x, X n x ^ 2 ∂P n) atTop (𝓝 v)) :
    Tendsto (fun n => (charFun ((P n).map (X n)) (u n)) ^ m n) atTop
      (𝓝 (Complex.exp (- (a : ℂ) * v / 2))) := by
  let c := fun n => charFun ((P n).map (X n)) (u n)
  let V := fun n => ∫ x, X n x ^ 2 ∂P n
  let e := fun n : ℕ => (m n : ℂ) * (c n - (1 - (u n : ℂ)^2 * V n / 2))
  have he : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro n
      have hh := charFun_centered_bounded_remainder (P n) (X n) (hX n) hB (hb n) (h0 n) (u n)
      calc
        ‖e n‖ = (m n : ℝ) * ‖c n - (1 - (u n : ℂ)^2 * V n / 2)‖ := by
          simp only [e, norm_mul, Complex.norm_natCast]
        _ ≤ (m n : ℝ) * (|u n|^3 * B^3 * Real.exp (|u n| * B)) :=
          mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
        _ = ((m n : ℝ) * u n ^ 2) * |u n| * B^3 * Real.exp (|u n| * B) := by
          rw [pow_succ, sq_abs]; ring
    · have hh := (((ha.mul hu.abs).mul_const (B^3)).mul (Real.continuous_exp.tendsto _ |>.comp (hu.abs.mul_const B)))
      simpa using hh
  have hmain : Tendsto (fun n : ℕ => - ((m n : ℂ) * (u n : ℂ)^2) * V n / 2) atTop
      (𝓝 (- (a : ℂ) * v / 2)) := by
    have hh := ((Complex.continuous_ofReal.tendsto _ |>.comp ha).neg.mul
      (Complex.continuous_ofReal.tendsto _ |>.comp hv)).div_const (2 : ℂ)
    simpa only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast] using hh
  have hprod : Tendsto (fun n : ℕ => (m n : ℂ) * (c n - 1)) atTop
      (𝓝 (- (a : ℂ) * v / 2)) := by
    have hh := he.add hmain
    simp only [zero_add] at hh
    convert hh using 1
    ext n
    dsimp only [e]
    ring
  simpa only [add_sub_cancel] using complex_one_add_pow_tendsto_of_rowSize m hm (fun n => c n - 1) hprod

/-- The ordinary index-length triangular CLT is the identity row-size specialization. -/
theorem bounded_triangular_charFun_pow_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ∀ᵐ x ∂P n, |X n x| ≤ B) (h0 : ∀ n, ∫ x, X n x ∂P n = 0)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) {a v : ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * u n ^ 2) atTop (𝓝 a))
    (hv : Tendsto (fun n => ∫ x, X n x ^ 2 ∂P n) atTop (𝓝 v)) :
    Tendsto (fun n => (charFun ((P n).map (X n)) (u n)) ^ n) atTop
      (𝓝 (Complex.exp (- (a : ℂ) * v / 2))) := by
  exact bounded_triangular_charFun_pow_tendsto_of_rowSize P X hX hB hb h0
    id tendsto_id u hu ha hv

end FormalDP
end

end

section

/-! Scalar bounded triangular-array CLT for the actual finite iid experiment.
The one-observation law, observation map and normalization may all vary with n. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology RealInnerProductSpace
namespace FormalDP
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The probability law of a scaled sum under the actual finite iid dataset law. -/
def scalarIIDSumLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) (c : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(iidLaw P n).map (fun S => c * ∑ i, X (S i)),
    Measure.isProbabilityMeasure_map
      ((show Measurable (fun S : Dataset Ω n => c * ∑ i, X (S i)) by fun_prop).aemeasurable)⟩

/-- Exact characteristic function of each finite triangular row, including n=0. -/
theorem scalarIIDSumLaw_charFun (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) (c t : ℝ) :
    charFun (scalarIIDSumLaw P X hX n c : Measure ℝ) t =
      (charFun (P.map X) (c * t)) ^ n := by
  change charFun ((iidLaw P n).map (fun S => c * ∑ i, X (S i))) t = _
  rw [charFun_map_mul_comp
    ((show Measurable (fun S : Dataset Ω n => ∑ i, X (S i)) by fun_prop).aemeasurable)]
  have hi : iIndepFun (fun i : Fin n => fun S : Dataset Ω n => X (S i)) (iidLaw P n) :=
    (iidLaw_independent P n).comp (fun _ => X) (fun _ => hX)
  have he := hi.charFun_map_fun_sum_eq_prod (fun i => (hX.comp (measurable_pi_apply i)).aemeasurable)
  simp only [Function.comp_def] at he
  rw [he]
  have hmap (i : Fin n) : (iidLaw P n).map (fun S => X (S i)) = P.map X := by
    have heval : Measurable (fun S : Dataset Ω n => S i) := measurable_pi_apply i
    calc
      _ = ((iidLaw P n).map (fun S => S i)).map X := (Measure.map_map hX heval).symm
      _ = _ := by rw [iidLaw_coordinate]
  simp [hmap]

/-- Bounded triangular-array CLT with moving laws and a possibly degenerate
limiting variance. No common infinite product realization is assumed. -/
theorem scalarIIDSumLaw_tendsto_gaussian
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ∀ᵐ x ∂P n, |X n x| ≤ B) (h0 : ∀ n, ∫ x, X n x ∂P n = 0)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) {a v : ℝ}
    (ha0 : 0 ≤ a) (hv0 : 0 ≤ v)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * c n ^ 2) atTop (𝓝 a))
    (hv : Tendsto (fun n => ∫ x, X n x ^ 2 ∂P n) atTop (𝓝 v)) :
    Tendsto (fun n => scalarIIDSumLaw (P n) (X n) (hX n) n (c n)) atTop
      (𝓝 (⟨gaussianReal 0 ⟨a * v, mul_nonneg ha0 hv0⟩, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  simp only [scalarIIDSumLaw_charFun]
  have hu : Tendsto (fun n => c n * t) atTop (𝓝 0) := by simpa using hc.mul_const t
  have hat : Tendsto (fun n : ℕ => (n : ℝ) * (c n * t)^2) atTop (𝓝 (a * t^2)) := by
    convert ha.mul_const (t^2) using 1
    simp only [mul_pow, mul_assoc]
  have hh := bounded_triangular_charFun_pow_tendsto P X hX hB hb h0
    (fun n => c n * t) hu hat hv
  convert hh using 1
  congr 1
  change charFun (gaussianReal 0 ⟨a * v, mul_nonneg ha0 hv0⟩) t =
    Complex.exp (- ((a * t^2 : ℝ) : ℂ) * v / 2)
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Complex.ofReal_mul, Complex.ofReal_pow]
  congr 2
  change - (((a * v : ℝ) : ℂ) * (t : ℂ)^2 / 2) = - ((a : ℂ) * (t : ℂ)^2) * v / 2
  push_cast
  ring
section Vector
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The corresponding vector-valued finite iid sum law. -/
def vectorIIDSumLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → H) (hX : Measurable X) (n : ℕ) (c : ℝ) : ProbabilityMeasure (H) :=
  ⟨(iidLaw P n).map (fun S => c • ∑ i, X (S i)),
    Measure.isProbabilityMeasure_map
      ((show Measurable (fun S : Dataset Ω n => c • ∑ i, X (S i)) by fun_prop).aemeasurable)⟩

/-- Every directional characteristic function is that of the actual scalar row. -/
theorem vectorIIDSumLaw_charFun (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → H) (hX : Measurable X) (n : ℕ) (c : ℝ) (t : H) :
    charFun (vectorIIDSumLaw P X hX n c : Measure (H)) t =
      (charFun (P.map (fun x => ⟪X x, t⟫)) c) ^ n := by
  have hp : Measurable (fun x => ⟪X x, t⟫) := hX.inner measurable_const
  rw [← mul_one c, ← scalarIIDSumLaw_charFun P (fun x => ⟪X x, t⟫) hp n c 1]
  simp only [mul_one]
  change charFun ((iidLaw P n).map (fun S => c • ∑ i, X (S i))) t =
    charFun ((iidLaw P n).map (fun S => c * ∑ i, ⟪X (S i), t⟫)) 1
  rw [charFun_apply, charFun_apply_real]
  have hm₁ : Measurable (fun S : Dataset Ω n => c • ∑ i, X (S i)) := by fun_prop
  have hm₂ : Measurable (fun S : Dataset Ω n => c * ∑ i, ⟪X (S i), t⟫) := by fun_prop
  rw [integral_map hm₁.aemeasurable (by fun_prop), integral_map hm₂.aemeasurable (by fun_prop)]
  simp only [inner_smul_left, sum_inner, RCLike.conj_to_real, Complex.ofReal_one, one_mul]

/-- Finite-dimensional bounded triangular-array CLT, including singular covariance.
The covariance factor is unrestricted, and all directional second moments converge to its Gram form. -/
theorem vectorIIDSumLaw_tendsto_scaled_gaussian_of_rowSize
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → H) (hX : ∀ n, Measurable (X n)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ∀ᵐ x ∂P n, ‖X n x‖ ≤ B) (h0 : ∀ n, ∫ x, X n x ∂P n = 0)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    {a : ℝ} (ha0 : 0 ≤ a)
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) * c n ^ 2) atTop (𝓝 a))
    (A : H →L[ℝ] H)
    (hv : ∀ t : H, Tendsto (fun n => ∫ x, ⟪X n x, t⟫ ^ 2 ∂P n) atTop
      (𝓝 (‖A.adjoint t‖^2))) :
    Tendsto (fun n => vectorIIDSumLaw (P n) (X n) (hX n) (m n) (c n)) atTop
      (𝓝 (⟨(stdGaussian (H)).map (fun z => Real.sqrt a • A z), Measure.isProbabilityMeasure_map (by fun_prop)⟩ : ProbabilityMeasure (H))) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have hproj (n : ℕ) : Measurable (fun x => ⟪X n x, t⟫) := (hX n).inner measurable_const
  have hbound (n : ℕ) : ∀ᵐ x ∂P n, |⟪X n x, t⟫| ≤ B * ‖t‖ := by
    filter_upwards [hb n] with x hx
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hmean (n : ℕ) : (∫ x, ⟪X n x, t⟫ ∂P n) = 0 := by
    have hi : Integrable (X n) (P n) := Integrable.of_bound (hX n).aestronglyMeasurable B (hb n)
    have hh := (innerSL ℝ t).integral_comp_comm hi
    simpa only [innerSL_apply_apply, real_inner_comm, h0 n, inner_zero_left, inner_zero_right] using hh
  have hh := bounded_triangular_charFun_pow_tendsto_of_rowSize P (fun n x => ⟪X n x, t⟫) hproj
    (mul_nonneg hB (norm_nonneg _)) hbound hmean m hm c hc ha (hv t)
  simp only [vectorIIDSumLaw_charFun]
  convert hh using 1
  congr 1
  change charFun ((stdGaussian (H)).map (fun z => Real.sqrt a • A z)) t = _
  have he : charFun ((stdGaussian H).map (fun z => Real.sqrt a • A z)) t =
      charFun (stdGaussian H) (Real.sqrt a • A.adjoint t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ContinuousLinearMap.adjoint_inner_right]
  rw [he, charFun_stdGaussian]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg a),
    mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [← Complex.ofReal_pow, Real.sq_sqrt ha0]
  congr 1
  ring

/-- The original vector CLT, keeping its public index-length interface. -/
theorem vectorIIDSumLaw_tendsto_scaled_gaussian
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → H) (hX : ∀ n, Measurable (X n)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ∀ᵐ x ∂P n, ‖X n x‖ ≤ B) (h0 : ∀ n, ∫ x, X n x ∂P n = 0)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    {a : ℝ} (ha0 : 0 ≤ a)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * c n ^ 2) atTop (𝓝 a))
    (A : H →L[ℝ] H)
    (hv : ∀ t : H, Tendsto (fun n => ∫ x, ⟪X n x, t⟫ ^ 2 ∂P n) atTop
      (𝓝 (‖A.adjoint t‖^2))) :
    Tendsto (fun n => vectorIIDSumLaw (P n) (X n) (hX n) n (c n)) atTop
      (𝓝 (⟨(stdGaussian (H)).map (fun z => Real.sqrt a • A z), Measure.isProbabilityMeasure_map (by fun_prop)⟩ : ProbabilityMeasure (H))) := by
  exact vectorIIDSumLaw_tendsto_scaled_gaussian_of_rowSize P X hX hB hb h0
    id tendsto_id c hc ha0 ha A hv

/-- Unit sampling normalization, as a specialization of the scaled CLT. -/
theorem vectorIIDSumLaw_tendsto_gaussian
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → H) (hX : ∀ n, Measurable (X n)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ∀ᵐ x ∂P n, ‖X n x‖ ≤ B) (h0 : ∀ n, ∫ x, X n x ∂P n = 0)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * c n ^ 2) atTop (𝓝 1))
    (A : H →L[ℝ] H)
    (hv : ∀ t : H, Tendsto (fun n => ∫ x, ⟪X n x, t⟫ ^ 2 ∂P n) atTop
      (𝓝 (‖A.adjoint t‖^2))) :
    Tendsto (fun n => vectorIIDSumLaw (P n) (X n) (hX n) n (c n)) atTop
      (𝓝 (⟨(stdGaussian (H)).map A, Measure.isProbabilityMeasure_map A.measurable.aemeasurable⟩ : ProbabilityMeasure (H))) := by
  have h := vectorIIDSumLaw_tendsto_scaled_gaussian P X hX hB hb h0 c hc zero_le_one ha A hv
  simpa using h
end Vector
end FormalDP
end

end

section

/-! Centered Gaussian laws with explicit covariance, using the standard Borel
instance. Convergence is proved by characteristic functions, without choosing
continuous matrix square roots. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- The centered Gaussian probability law with a given PSD covariance operator. -/
def covarianceGaussianLaw (C : E p →L[ℝ] E p) (hC : PositiveSemidefinite C) :
    ProbabilityMeasure (E p) :=
  ⟨(stdGaussian (E p)).map (Classical.choose (positiveSemidefinite_exists_gram hC)).adjoint,
    Measure.isProbabilityMeasure_map (by fun_prop)⟩

/-- Its characteristic function specifies the covariance exactly, including
singular, zero and zero-dimensional covariances. -/
theorem charFun_covarianceGaussianLaw (C : E p →L[ℝ] E p)
    (hC : PositiveSemidefinite C) (t : E p) :
    charFun (covarianceGaussianLaw C hC : Measure (E p)) t =
      Complex.exp (- (⟪t, C t⟫ : ℂ) / 2) := by
  let A := Classical.choose (positiveSemidefinite_exists_gram hC)
  have hA : gram A = C := Classical.choose_spec (positiveSemidefinite_exists_gram hC)
  have he : charFun (covarianceGaussianLaw C hC : Measure (E p)) t =
      charFun (stdGaussian (E p)) (A t) := by
    change charFun ((stdGaussian (E p)).map A.adjoint) t = _
    rw [charFun_apply, charFun_apply, integral_map A.adjoint.measurable.aemeasurable (by fun_prop)]
    simp only [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint]
  rw [he, charFun_stdGaussian, ← hA, gram_inner, real_inner_self_eq_norm_sq]
  push_cast
  rfl

/-- Covariance convergence implies Gaussian weak convergence even at a singular limit. -/
theorem covarianceGaussianLaw_tendsto
    (C : ℕ → E p →L[ℝ] E p) (hC : ∀ n, PositiveSemidefinite (C n))
    (D : E p →L[ℝ] E p) (hD : PositiveSemidefinite D)
    (hlim : Tendsto C atTop (𝓝 D)) :
    Tendsto (fun n => covarianceGaussianLaw (C n) (hC n)) atTop
      (𝓝 (covarianceGaussianLaw D hD)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  simp only [charFun_covarianceGaussianLaw]
  have hq : Tendsto (fun n => ⟪t, C n t⟫) atTop (𝓝 ⟪t, D t⟫) :=
    ((show Continuous (fun L : E p →L[ℝ] E p => ⟪t, L t⟫) from
      continuous_const.inner (continuous_id.clm_apply continuous_const)).tendsto D).comp hlim
  exact Complex.continuous_exp.tendsto _ |>.comp
    (((Complex.continuous_ofReal.tendsto _).comp hq).neg.div_const 2)

/-- Covariance convergence controls the full bounded-Lipschitz distance. -/
theorem covarianceGaussianLaw_BL_tendsto
    (C : ℕ → E p →L[ℝ] E p) (hC : ∀ n, PositiveSemidefinite (C n))
    (D : E p →L[ℝ] E p) (hD : PositiveSemidefinite D)
    (hlim : Tendsto C atTop (𝓝 D)) :
    Tendsto (fun n => boundedLipschitzDist (covarianceGaussianLaw (C n) (hC n))
      (covarianceGaussianLaw D hD)) atTop (𝓝 0) :=
  boundedLipschitzDist_tendsto_zero _ _ (covarianceGaussianLaw_tendsto C hC D hD hlim)

/-- The covariance-matrix form of the same centered Gaussian probability law. -/
def matrixGaussianLaw (C : Matrix (Fin p) (Fin p) ℝ) (hC : C.PosSemidef) :
    ProbabilityMeasure (E p) :=
  covarianceGaussianLaw ((operatorMatrix p).symm C)
    ((operatorMatrix_posSemidef_iff _).mp (by simpa using hC))

theorem charFun_matrixGaussianLaw (C : Matrix (Fin p) (Fin p) ℝ)
    (hC : C.PosSemidef) (t : E p) :
    charFun (matrixGaussianLaw C hC : Measure (E p)) t =
      Complex.exp (- (⟪t, (operatorMatrix p).symm C t⟫ : ℂ) / 2) :=
  charFun_covarianceGaussianLaw _ _ t

/-- Matrix covariance convergence gives weak convergence of the actual laws. -/
theorem matrixGaussianLaw_tendsto
    (C : ℕ → Matrix (Fin p) (Fin p) ℝ) (hC : ∀ n, (C n).PosSemidef)
    (D : Matrix (Fin p) (Fin p) ℝ) (hD : D.PosSemidef)
    (hlim : Tendsto C atTop (𝓝 D)) :
    Tendsto (fun n => matrixGaussianLaw (C n) (hC n)) atTop (𝓝 (matrixGaussianLaw D hD)) :=
  covarianceGaussianLaw_tendsto _ _ _ _ (((operatorMatrix p).symm.continuous.tendsto D).comp hlim)

/-- Matrix covariance convergence also gives uniform bounded-Lipschitz control. -/
theorem matrixGaussianLaw_BL_tendsto
    (C : ℕ → Matrix (Fin p) (Fin p) ℝ) (hC : ∀ n, (C n).PosSemidef)
    (D : Matrix (Fin p) (Fin p) ℝ) (hD : D.PosSemidef)
    (hlim : Tendsto C atTop (𝓝 D)) :
    Tendsto (fun n => boundedLipschitzDist (matrixGaussianLaw (C n) (hC n))
      (matrixGaussianLaw D hD)) atTop (𝓝 0) :=
  boundedLipschitzDist_tendsto_zero _ _ (matrixGaussianLaw_tendsto C hC D hD hlim)
end FormalDP
end

end
