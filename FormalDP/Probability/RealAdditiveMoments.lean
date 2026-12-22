import Mathlib.MeasureTheory.Function.L1Space.Integrable
import FormalDP.Probability.AdditiveWeakConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP

/-- Extended second moment of a real probability law. -/
def probabilityMeasureRealSecondMoment (P : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂(P : Measure ℝ)

/-- An independent real sum with a centered finite-input law has the exact
second-moment decomposition.  Finiteness of the sum forces finiteness of the
second moment of the other summand. -/
theorem additiveOutputProbabilityMeasure_realSecondMoment_eq
    (P Q : ProbabilityMeasure ℝ)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0)
    (hS2 : probabilityMeasureRealSecondMoment
      (additiveOutputProbabilityMeasure P Q) ≠ ∞) :
    probabilityMeasureRealSecondMoment Q ≠ ∞ ∧
      probabilityMeasureRealSecondMoment (additiveOutputProbabilityMeasure P Q) =
        probabilityMeasureRealSecondMoment P +
          probabilityMeasureRealSecondMoment Q := by
  have hPInt : Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun x : ℝ => sq_nonneg x))).mp
    exact hP2
  have hSInt : Integrable (fun x : ℝ => x ^ 2)
      (additiveOutputProbabilityMeasure P Q : Measure ℝ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun x : ℝ => sq_nonneg x))).mp
    exact hS2
  have hP1 : Integrable (fun x : ℝ => x) (P : Measure ℝ) := by
    have hbig : Integrable (fun x : ℝ => 1 + x ^ 2) (P : Measure ℝ) :=
      (integrable_const (μ := (P : Measure ℝ)) (1 : ℝ)).add hPInt
    apply hbig.mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (x - 1 / 2)]
  have hsum2prod : Integrable
      (fun z : ℝ × ℝ => (z.1 + z.2) ^ 2)
      ((P : Measure ℝ).prod (Q : Measure ℝ)) := by
    change Integrable (fun x : ℝ => x ^ 2)
      (Measure.map (fun z : ℝ × ℝ => z.1 + z.2)
        ((P : Measure ℝ).prod (Q : Measure ℝ))) at hSInt
    have hs := hSInt.comp_measurable (by fun_prop :
      Measurable (fun z : ℝ × ℝ => z.1 + z.2))
    change Integrable (fun z : ℝ × ℝ => (z.1 + z.2) ^ 2)
      ((P : Measure ℝ).prod (Q : Measure ℝ)) at hs
    exact hs
  have hP2prod : Integrable (fun z : ℝ × ℝ => z.1 ^ 2)
      ((P : Measure ℝ).prod (Q : Measure ℝ)) := by
    simpa only [Function.comp_apply] using hPInt.comp_fst (Q : Measure ℝ)
  have hq2prod : Integrable (fun z : ℝ × ℝ => z.2 ^ 2)
      ((P : Measure ℝ).prod (Q : Measure ℝ)) := by
    have hbig : Integrable
        (fun z : ℝ × ℝ => 2 * (z.1 + z.2) ^ 2 + 2 * z.1 ^ 2)
        ((P : Measure ℝ).prod (Q : Measure ℝ)) :=
      (hsum2prod.const_mul 2).add (hP2prod.const_mul 2)
    apply hbig.mono' (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z.2)]
    nlinarith [sq_nonneg (2 * z.1 + z.2)]
  have hQInt : Integrable (fun x : ℝ => x ^ 2) (Q : Measure ℝ) :=
    hq2prod.of_comp_snd (by
      intro hzero
      have hu := congrArg (fun m : Measure ℝ => m Set.univ) hzero
      simp at hu)
  have hQ2 : probabilityMeasureRealSecondMoment Q ≠ ∞ := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))).mpr
    exact hQInt
  have hQ1 : Integrable (fun x : ℝ => x) (Q : Measure ℝ) := by
    have hbig : Integrable (fun x : ℝ => 1 + x ^ 2) (Q : Measure ℝ) :=
      (integrable_const (μ := (Q : Measure ℝ)) (1 : ℝ)).add hQInt
    apply hbig.mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (x - 1 / 2)]
  have hcross : Integrable (fun z : ℝ × ℝ => z.1 * z.2)
      ((P : Measure ℝ).prod (Q : Measure ℝ)) :=
    hP1.mul_prod hQ1
  have houtputmap :
      (additiveOutputProbabilityMeasure P Q : Measure ℝ) =
        Measure.map (fun z : ℝ × ℝ => z.1 + z.2)
          ((P : Measure ℝ).prod (Q : Measure ℝ)) := by
    rfl
  have hsum_integral :
      (∫ z : ℝ, z ^ 2 ∂(additiveOutputProbabilityMeasure P Q : Measure ℝ)) =
        (∫ z : ℝ × ℝ, (z.1 + z.2) ^ 2 ∂((P : Measure ℝ).prod (Q : Measure ℝ))) := by
    rw [houtputmap]
    apply integral_map (by fun_prop)
    exact hSInt.aestronglyMeasurable
  have hP2int :
      (∫ z : ℝ × ℝ, z.1 ^ 2 ∂((P : Measure ℝ).prod (Q : Measure ℝ))) =
        ∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ) := by
    have h := integral_prod_mul (μ := (P : Measure ℝ))
      (ν := (Q : Measure ℝ)) (fun x : ℝ => x ^ 2) (fun _ : ℝ => (1 : ℝ))
    simpa using h
  have hQ2int :
      (∫ z : ℝ × ℝ, z.2 ^ 2 ∂((P : Measure ℝ).prod (Q : Measure ℝ))) =
        ∫ x : ℝ, x ^ 2 ∂(Q : Measure ℝ) := by
    have h := integral_prod_mul (μ := (P : Measure ℝ))
      (ν := (Q : Measure ℝ)) (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => x ^ 2)
    simpa using h
  have hcrossint :
      (∫ z : ℝ × ℝ, z.1 * z.2 ∂((P : Measure ℝ).prod (Q : Measure ℝ))) = 0 := by
    have h := integral_prod_mul (μ := (P : Measure ℝ))
      (ν := (Q : Measure ℝ)) (fun x : ℝ => x) (fun x : ℝ => x)
    simpa [hPmean] using h
  have hreal :
      (∫ z : ℝ, z ^ 2 ∂(additiveOutputProbabilityMeasure P Q : Measure ℝ)) =
        (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) +
          ∫ x : ℝ, x ^ 2 ∂(Q : Measure ℝ) := by
    rw [hsum_integral]
    calc
      (∫ z : ℝ × ℝ, (z.1 + z.2) ^ 2 ∂((P : Measure ℝ).prod (Q : Measure ℝ))) =
          ∫ z : ℝ × ℝ, z.1 ^ 2 + 2 * (z.1 * z.2) + z.2 ^ 2
            ∂((P : Measure ℝ).prod (Q : Measure ℝ)) := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall (fun z => by ring)
      _ = ∫ z : ℝ × ℝ, (z.1 ^ 2 + 2 * (z.1 * z.2)) + z.2 ^ 2
            ∂((P : Measure ℝ).prod (Q : Measure ℝ)) := by rfl
      _ = (∫ z : ℝ × ℝ, z.1 ^ 2 + 2 * (z.1 * z.2)
            ∂((P : Measure ℝ).prod (Q : Measure ℝ))) +
            ∫ z : ℝ × ℝ, z.2 ^ 2 ∂((P : Measure ℝ).prod (Q : Measure ℝ)) := by
              simpa only [Pi.add_apply] using
                (integral_add (hP2prod.add (hcross.const_mul 2)) hq2prod)
      _ = (∫ z : ℝ × ℝ, z.1 ^ 2 ∂((P : Measure ℝ).prod (Q : Measure ℝ))) +
            ∫ z : ℝ × ℝ, 2 * (z.1 * z.2) ∂((P : Measure ℝ).prod (Q : Measure ℝ)) +
            ∫ z : ℝ × ℝ, z.2 ^ 2 ∂((P : Measure ℝ).prod (Q : Measure ℝ)) := by
              have hfirst :
                  (∫ z : ℝ × ℝ, z.1 ^ 2 + 2 * (z.1 * z.2)
                    ∂((P : Measure ℝ).prod (Q : Measure ℝ))) =
                    (∫ z : ℝ × ℝ, z.1 ^ 2 ∂((P : Measure ℝ).prod (Q : Measure ℝ))) +
                      ∫ z : ℝ × ℝ, 2 * (z.1 * z.2)
                        ∂((P : Measure ℝ).prod (Q : Measure ℝ)) := by
                simpa only [Pi.add_apply] using
                  (integral_add hP2prod (hcross.const_mul 2))
              rw [hfirst]
      _ = (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) +
            ∫ x : ℝ, x ^ 2 ∂(Q : Measure ℝ) := by
              rw [integral_const_mul, hP2int, hcrossint, hQ2int]
              ring
  have hPext :
      probabilityMeasureRealSecondMoment P =
        ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hPInt
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))
  have hQext :
      probabilityMeasureRealSecondMoment Q =
        ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂(Q : Measure ℝ)) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hQInt
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))
  have hSext :
      probabilityMeasureRealSecondMoment (additiveOutputProbabilityMeasure P Q) =
        ENNReal.ofReal (∫ z : ℝ, z ^ 2 ∂(additiveOutputProbabilityMeasure P Q : Measure ℝ)) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hSInt
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))
  constructor
  · exact hQ2
  · rw [hSext, hPext, hQext, hreal]
    rw [ENNReal.ofReal_add (integral_nonneg (fun x => sq_nonneg x))
      (integral_nonneg (fun x => sq_nonneg x))]

/-- Real-integral form of the additive second-moment identity, with the
finite input and output moments made explicit. -/
theorem additiveOutputProbabilityMeasure_integrable_secondMoment
    (P Q : ProbabilityMeasure ℝ)
    (hP2 : Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ))
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0)
    (hS2 : Integrable (fun x : ℝ => x ^ 2)
      (additiveOutputProbabilityMeasure P Q : Measure ℝ)) :
    Integrable (fun x : ℝ => x ^ 2) (Q : Measure ℝ) ∧
      (∫ z : ℝ, z ^ 2 ∂(additiveOutputProbabilityMeasure P Q : Measure ℝ)) =
        (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) +
          ∫ x : ℝ, x ^ 2 ∂(Q : Measure ℝ) := by
  have hP2' : probabilityMeasureRealSecondMoment P ≠ ∞ := by
    unfold probabilityMeasureRealSecondMoment
    exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))).mpr hP2
  have hS2' : probabilityMeasureRealSecondMoment
      (additiveOutputProbabilityMeasure P Q) ≠ ∞ := by
    unfold probabilityMeasureRealSecondMoment
    exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))).mpr hS2
  have h := additiveOutputProbabilityMeasure_realSecondMoment_eq P Q hP2' hPmean hS2'
  have hQext : Integrable (fun x : ℝ => x ^ 2) (Q : Measure ℝ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))).mp
    exact h.1
  refine ⟨hQext, ?_⟩
  have hPext : probabilityMeasureRealSecondMoment P =
      ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hP2
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))
  have hQext' : probabilityMeasureRealSecondMoment Q =
      ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂(Q : Measure ℝ)) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hQext
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))
  have hSext : probabilityMeasureRealSecondMoment
      (additiveOutputProbabilityMeasure P Q) =
      ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂(additiveOutputProbabilityMeasure P Q : Measure ℝ)) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hS2
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))
  have hEqENN : ENNReal.ofReal
      (∫ x : ℝ, x ^ 2 ∂(additiveOutputProbabilityMeasure P Q : Measure ℝ)) =
      ENNReal.ofReal ((∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) +
        ∫ x : ℝ, x ^ 2 ∂(Q : Measure ℝ)) := by
    rw [← hSext, h.2, hPext, hQext']
    rw [← ENNReal.ofReal_add (integral_nonneg (fun x => sq_nonneg x))
      (integral_nonneg (fun x => sq_nonneg x))]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (fun x => sq_nonneg x))
    (add_nonneg (integral_nonneg (fun x => sq_nonneg x))
      (integral_nonneg (fun x => sq_nonneg x)))).mp hEqENN

/-- If both independent summands have finite second moments, the actual
independent sum has a finite second moment and the same decomposition. -/
theorem additiveOutputProbabilityMeasure_integrable_secondMoment_of_finite
    (P Q : ProbabilityMeasure ℝ)
    (hP2 : Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ))
    (hQ2 : Integrable (fun x : ℝ => x ^ 2) (Q : Measure ℝ))
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0) :
    Integrable (fun x : ℝ => x ^ 2)
        (additiveOutputProbabilityMeasure P Q : Measure ℝ) ∧
      (∫ z : ℝ, z ^ 2 ∂(additiveOutputProbabilityMeasure P Q : Measure ℝ)) =
        (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) +
          ∫ x : ℝ, x ^ 2 ∂(Q : Measure ℝ) := by
  have hP1 : Integrable (fun x : ℝ => x) (P : Measure ℝ) := by
    have hbig : Integrable (fun x : ℝ => 1 + x ^ 2) (P : Measure ℝ) :=
      (integrable_const (μ := (P : Measure ℝ)) (1 : ℝ)).add hP2
    apply hbig.mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (x - 1 / 2)]
  have hQ1 : Integrable (fun x : ℝ => x) (Q : Measure ℝ) := by
    have hbig : Integrable (fun x : ℝ => 1 + x ^ 2) (Q : Measure ℝ) :=
      (integrable_const (μ := (Q : Measure ℝ)) (1 : ℝ)).add hQ2
    apply hbig.mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (x - 1 / 2)]
  have hP2prod : Integrable (fun z : ℝ × ℝ => z.1 ^ 2)
      ((P : Measure ℝ).prod (Q : Measure ℝ)) :=
    hP2.comp_fst (Q : Measure ℝ)
  have hQ2prod : Integrable (fun z : ℝ × ℝ => z.2 ^ 2)
      ((P : Measure ℝ).prod (Q : Measure ℝ)) :=
    hQ2.comp_snd (P : Measure ℝ)
  have hcross : Integrable (fun z : ℝ × ℝ => z.1 * z.2)
      ((P : Measure ℝ).prod (Q : Measure ℝ)) :=
    hP1.mul_prod hQ1
  have hsum2prod : Integrable
      (fun z : ℝ × ℝ => (z.1 + z.2) ^ 2)
      ((P : Measure ℝ).prod (Q : Measure ℝ)) := by
    have hpoly : Integrable
        (fun z : ℝ × ℝ => z.1 ^ 2 + 2 * (z.1 * z.2) + z.2 ^ 2)
        ((P : Measure ℝ).prod (Q : Measure ℝ)) :=
      (hP2prod.add (hcross.const_mul 2)).add hQ2prod
    convert hpoly using 1
    funext z
    ring
  have houtputmap :
      (additiveOutputProbabilityMeasure P Q : Measure ℝ) =
        Measure.map (fun z : ℝ × ℝ => z.1 + z.2)
          ((P : Measure ℝ).prod (Q : Measure ℝ)) := by
    rfl
  have hS2 : Integrable (fun x : ℝ => x ^ 2)
      (additiveOutputProbabilityMeasure P Q : Measure ℝ) := by
    rw [houtputmap]
    apply (integrable_map_measure (by fun_prop)
      (by fun_prop : AEMeasurable (fun z : ℝ × ℝ => z.1 + z.2)
        ((P : Measure ℝ).prod (Q : Measure ℝ)))).mpr
    simpa [Function.comp_def] using hsum2prod
  have h := additiveOutputProbabilityMeasure_integrable_secondMoment P Q hP2 hPmean hS2
  exact ⟨hS2, h.2⟩

/-- If both independent summands have finite ENNReal second moments and the
    first summand is centered, the actual independent sum has a finite ENNReal
    second moment and the corresponding decomposition. -/
theorem additiveOutputProbabilityMeasure_realSecondMoment_eq_of_finite
    (P Q : ProbabilityMeasure ℝ)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hQ2 : probabilityMeasureRealSecondMoment Q ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0) :
    probabilityMeasureRealSecondMoment
        (additiveOutputProbabilityMeasure P Q) ≠ ∞ ∧
      probabilityMeasureRealSecondMoment
          (additiveOutputProbabilityMeasure P Q) =
        probabilityMeasureRealSecondMoment P +
          probabilityMeasureRealSecondMoment Q := by
  have hPInt : Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ) := by
    unfold probabilityMeasureRealSecondMoment at hP2
    exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))).mp hP2
  have hQInt : Integrable (fun x : ℝ => x ^ 2) (Q : Measure ℝ) := by
    unfold probabilityMeasureRealSecondMoment at hQ2
    exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))).mp hQ2
  obtain ⟨hSInt, hreal⟩ :=
    additiveOutputProbabilityMeasure_integrable_secondMoment_of_finite
      P Q hPInt hQInt hPmean
  have hS2 : probabilityMeasureRealSecondMoment
      (additiveOutputProbabilityMeasure P Q) ≠ ∞ := by
    unfold probabilityMeasureRealSecondMoment
    exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))).mpr hSInt
  have hPext : probabilityMeasureRealSecondMoment P =
      ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hPInt
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))
  have hQext : probabilityMeasureRealSecondMoment Q =
      ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂(Q : Measure ℝ)) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hQInt
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))
  have hSext : probabilityMeasureRealSecondMoment
      (additiveOutputProbabilityMeasure P Q) =
      ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂(additiveOutputProbabilityMeasure P Q : Measure ℝ)) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hSInt
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))
  have hEq : probabilityMeasureRealSecondMoment
      (additiveOutputProbabilityMeasure P Q) =
      probabilityMeasureRealSecondMoment P +
        probabilityMeasureRealSecondMoment Q := by
    rw [hSext, hPext, hQext, hreal]
    rw [ENNReal.ofReal_add (integral_nonneg (fun x => sq_nonneg x))
      (integral_nonneg (fun x => sq_nonneg x))]
  exact ⟨hS2, hEq⟩

/-- A centered finite-variance independent summand splits the extended second
moment even when the other summand has infinite second moment. -/
theorem additiveOutputProbabilityMeasure_realSecondMoment_eq_extended
    (P Q : ProbabilityMeasure ℝ)
    (hP2 : probabilityMeasureRealSecondMoment P ≠ ∞)
    (hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0) :
    probabilityMeasureRealSecondMoment (additiveOutputProbabilityMeasure P Q) =
      probabilityMeasureRealSecondMoment P + probabilityMeasureRealSecondMoment Q := by
  by_cases hQ : probabilityMeasureRealSecondMoment Q = ∞
  · rw [hQ, add_top]
    by_contra hS
    exact (additiveOutputProbabilityMeasure_realSecondMoment_eq P Q hP2 hPmean hS).1 hQ
  · exact (additiveOutputProbabilityMeasure_realSecondMoment_eq_of_finite P Q hP2 hQ hPmean).2

end FormalDP
