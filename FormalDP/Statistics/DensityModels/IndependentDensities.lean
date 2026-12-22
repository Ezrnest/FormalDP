import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Products of independent densities and scores

The reference measures can be sigma-finite and the coordinate spaces
can differ. The derivative formula does not divide by the likelihood.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace FormalDP

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Product density with respect to the product reference, proved on
arbitrary measurable rectangles. -/
theorem pi_ofReal_density (μ P : (i : ι) → Measure (X i)) [∀ i, SigmaFinite (μ i)]
    [∀ i, IsProbabilityMeasure (P i)] (f : (i : ι) → X i → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hi : ∀ i, Integrable (f i) (μ i))
    (hP : ∀ i, P i = (μ i).withDensity (fun x => ENNReal.ofReal (f i x))) :
    Measure.pi P =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have h : Integrable (fun x : (i : ι) → X i => ∏ i, f i (x i))
      (Measure.pi (fun i => (μ i).restrict (s i))) :=
    Integrable.fintype_prod_dep (fun i => (hi i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal h
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hf i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg (hf i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hP i, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i).restrict (Filter.Eventually.of_forall (hf i))

/-- The probability assumption supplies integrability of each nonnegative
density, also on an infinite reference space. -/
theorem pi_nnreal_density (μ P : (i : ι) → Measure (X i)) [∀ i, SigmaFinite (μ i)]
    [∀ i, IsProbabilityMeasure (P i)] (f : (i : ι) → X i → ℝ≥0)
    (hm : ∀ i, Measurable (f i))
    (hP : ∀ i, P i = (μ i).withDensity (fun x => (f i x : ℝ≥0∞))) :
    Measure.pi P =
      (Measure.pi μ).withDensity (fun x => ((∏ i, f i (x i) : ℝ≥0) : ℝ≥0∞)) := by
  have hi (i : ι) : Integrable (fun x => (f i x : ℝ)) (μ i) := by
    have hu := integrable_const (μ := P i) (1 : ℝ)
    rw [hP i] at hu
    simpa only [smul_eq_mul, mul_one] using
      (integrable_withDensity_iff_integrable_coe_smul₀ (hm i).aemeasurable).mp hu
  have h := pi_ofReal_density μ P (fun i x => (f i x : ℝ)) (fun i x => (f i x).coe_nonneg) hi
    (fun i => by simpa using hP i)
  simpa only [← NNReal.coe_prod, ENNReal.ofReal_coe_nnreal] using h

/-- Additive logarithmic derivative of a finite product. The factors
may vanish, and the empty product has zero derivative. -/
theorem product_density_hasLineDeriv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : ι → V → ℝ) (s : ι → ℝ) (x v : V)
    (h : ∀ i, HasLineDerivAt ℝ (f i) (f i x * s i) x v) :
    HasLineDerivAt ℝ (fun y => ∏ i, f i y) ((∏ i, f i x) * ∑ i, s i) x v := by
  classical
  suffices hh : ∀ I : Finset ι, HasLineDerivAt ℝ (fun y => ∏ i ∈ I, f i y)
      ((∏ i ∈ I, f i x) * ∑ i ∈ I, s i) x v from hh Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    have h' := h i
    unfold HasLineDerivAt at *
    convert! h'.mul ih using 1
    simp only [zero_smul,add_zero]
    ring

end FormalDP
end
