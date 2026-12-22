import FormalDP.Probability.MomentCompactness
import FormalDP.Probability.AdditiveWeakConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-! Second moments of independent Hilbert-valued sums and centered noise laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP
local instance : ContinuousENorm ℝ := SeminormedAddGroup.toContinuousENorm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem integrable_id_of_integrable_norm_sq (P : ProbabilityMeasure H)
    (h2 : Integrable (fun x : H => ‖x‖ ^ 2) (P : Measure H)) :
    Integrable (fun x : H => x) (P : Measure H) := by
  apply ((integrable_const (μ := (P : Measure H)) (1 : ℝ)).add h2).mono' (by fun_prop)
  filter_upwards [] with x
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖x‖ - 1 / 2)]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Finite moments of one summand and the independent sum force a finite moment
of the other summand; no centering assumption is needed for this implication. -/
theorem additiveOutputProbabilityMeasure_integrable_norm_sq_right
    (P Q : ProbabilityMeasure H)
    (hP2 : Integrable (fun x : H => ‖x‖ ^ 2) (P : Measure H))
    (hS2 : Integrable (fun x : H => ‖x‖ ^ 2)
      (additiveOutputProbabilityMeasure P Q : Measure H)) :
    Integrable (fun x : H => ‖x‖ ^ 2) (Q : Measure H) := by
  have hs : Integrable (fun z : H × H => ‖z.1 + z.2‖ ^ 2)
      ((P : Measure H).prod (Q : Measure H)) :=
    hS2.comp_measurable (by fun_prop : Measurable (fun z : H × H => z.1 + z.2))
  have hp : Integrable (fun z : H × H => ‖z.1‖ ^ 2)
      ((P : Measure H).prod (Q : Measure H)) := hP2.comp_fst _
  have hq : Integrable (fun z : H × H => ‖z.2‖ ^ 2)
      ((P : Measure H).prod (Q : Measure H)) := by
    apply ((hs.const_mul 2).add (hp.const_mul 2)).mono' (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    have htri : ‖z.2‖ ≤ ‖z.1 + z.2‖ + ‖z.1‖ := by
      simpa using norm_sub_le (z.1 + z.2) z.1
    nlinarith [sq_nonneg (‖z.1 + z.2‖ - ‖z.1‖), norm_nonneg z.2,
      norm_nonneg (z.1 + z.2), norm_nonneg z.1]
  exact hq.of_comp_snd (by
    intro hzero
    have hu := congrArg (fun m : Measure H => m Set.univ) hzero
    simp at hu)

/-- Independent Hilbert-valued noise adds its quadratic moment to that of a
centered input. The second summand need not be centered. -/
theorem additiveOutputProbabilityMeasure_integral_norm_sq
    (P Q : ProbabilityMeasure H)
    (hP2 : Integrable (fun x : H => ‖x‖ ^ 2) (P : Measure H))
    (hQ2 : Integrable (fun x : H => ‖x‖ ^ 2) (Q : Measure H))
    (hPmean : ∫ x : H, x ∂(P : Measure H) = 0) :
    Integrable (fun x : H => ‖x‖ ^ 2) (additiveOutputProbabilityMeasure P Q : Measure H) ∧
      (∫ x : H, ‖x‖ ^ 2 ∂(additiveOutputProbabilityMeasure P Q : Measure H)) =
        (∫ x : H, ‖x‖ ^ 2 ∂(P : Measure H)) + ∫ x : H, ‖x‖ ^ 2 ∂(Q : Measure H) := by
  have hp := integrable_id_of_integrable_norm_sq P hP2
  have hq := integrable_id_of_integrable_norm_sq Q hQ2
  have hp2 : Integrable (fun z : H × H => ‖z.1‖ ^ 2)
      ((P : Measure H).prod (Q : Measure H)) := hP2.comp_fst _
  have hq2 : Integrable (fun z : H × H => ‖z.2‖ ^ 2)
      ((P : Measure H).prod (Q : Measure H)) := hQ2.comp_snd _
  have hc : Integrable (fun z : H × H => inner ℝ z.1 z.2)
      ((P : Measure H).prod (Q : Measure H)) := by
    apply (hp.norm.mul_prod hq.norm).mono' (by fun_prop)
    filter_upwards [] with z
    exact norm_inner_le_norm _ _
  have hs : Integrable (fun z : H × H => ‖z.1 + z.2‖ ^ 2)
      ((P : Measure H).prod (Q : Measure H)) := by
    convert! (hp2.add (hc.const_mul 2)).add hq2 using 1
    funext z
    exact norm_add_sq_real z.1 z.2
  have hsmap : Integrable (fun x : H => ‖x‖ ^ 2)
      (additiveOutputProbabilityMeasure P Q : Measure H) := by
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hs
  refine ⟨hsmap, ?_⟩
  have hcross : (∫ z : H × H, inner ℝ z.1 z.2
      ∂((P : Measure H).prod (Q : Measure H))) = 0 := by
    rw [integral_prod_symm _ hc]
    simp_rw [real_inner_comm, integral_inner hp, hPmean, inner_zero_right]
    simp
  rw [additiveOutputProbabilityMeasure_coe, integral_map (by fun_prop) (by fun_prop)]
  change (∫ z : H × H, ‖z.1 + z.2‖ ^ 2 ∂((P : Measure H).prod (Q : Measure H))) = _
  simp_rw [norm_add_sq_real]
  have hadd := integral_add (hp2.add (hc.const_mul 2)) hq2
  have hadd' := integral_add hp2 (hc.const_mul 2)
  simp only [Pi.add_apply] at hadd hadd'
  rw [hadd, hadd', integral_const_mul, hcross]
  have hiP : (∫ z : H × H, ‖z.1‖ ^ 2 ∂((P : Measure H).prod (Q : Measure H))) =
      ∫ x : H, ‖x‖ ^ 2 ∂(P : Measure H) := by
    simpa using integral_prod_mul (μ := (P : Measure H)) (ν := (Q : Measure H))
      (fun x : H => ‖x‖ ^ 2) (fun _ : H => (1 : ℝ))
  have hiQ : (∫ z : H × H, ‖z.2‖ ^ 2 ∂((P : Measure H).prod (Q : Measure H))) =
      ∫ x : H, ‖x‖ ^ 2 ∂(Q : Measure H) := by
    simpa using integral_prod_mul (μ := (P : Measure H)) (ν := (Q : Measure H))
      (fun _ : H => (1 : ℝ)) (fun x : H => ‖x‖ ^ 2)
  rw [hiP, hiQ]
  simp

/-- Center a probability law by its Bochner mean. -/
def meanCenteredProbabilityMeasure (P : ProbabilityMeasure H) : ProbabilityMeasure H :=
  P.map (show AEMeasurable (fun x : H => x - ∫ z : H, z ∂(P : Measure H))
    (P : Measure H) by fun_prop)

omit [CompleteSpace H] [SecondCountableTopology H] in
@[simp] theorem meanCenteredProbabilityMeasure_coe (P : ProbabilityMeasure H) :
    (meanCenteredProbabilityMeasure P : Measure H) =
      (P : Measure H).map (fun x => x - ∫ z : H, z ∂(P : Measure H)) := rfl

/-- The actual mean-centered law is centered whenever its original quadratic moment is finite. -/
theorem meanCenteredProbabilityMeasure_integral_id (P : ProbabilityMeasure H)
    (h2 : Integrable (fun x : H => ‖x‖ ^ 2) (P : Measure H)) :
    (∫ x : H, x ∂(meanCenteredProbabilityMeasure P : Measure H)) = 0 := by
  rw [meanCenteredProbabilityMeasure_coe, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_sub (integrable_id_of_integrable_norm_sq P h2) (integrable_const _)]
  simp

/-- Centering removes exactly the squared norm of the mean from the quadratic risk. -/
theorem meanCenteredProbabilityMeasure_integral_norm_sq (P : ProbabilityMeasure H)
    (h2 : Integrable (fun x : H => ‖x‖ ^ 2) (P : Measure H)) :
    Integrable (fun x : H => ‖x‖ ^ 2) (meanCenteredProbabilityMeasure P : Measure H) ∧
      (∫ x : H, ‖x‖ ^ 2 ∂(meanCenteredProbabilityMeasure P : Measure H)) +
        ‖∫ x : H, x ∂(P : Measure H)‖ ^ 2 = ∫ x : H, ‖x‖ ^ 2 ∂(P : Measure H) := by
  let m : H := ∫ x : H, x ∂(P : Measure H)
  have hp := integrable_id_of_integrable_norm_sq P h2
  have hc : Integrable (fun x : H => inner ℝ x m) (P : Measure H) := hp.inner_const m
  have hs : Integrable (fun x : H => ‖x - m‖ ^ 2) (P : Measure H) := by
    convert! (h2.sub (hc.const_mul 2)).add (integrable_const (‖m‖ ^ 2)) using 1
    funext x
    exact norm_sub_sq_real x m
  have hm : Integrable (fun x : H => ‖x‖ ^ 2)
      (meanCenteredProbabilityMeasure P : Measure H) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hs
  refine ⟨hm, ?_⟩
  rw [meanCenteredProbabilityMeasure_coe, integral_map (by fun_prop) (by fun_prop)]
  change (∫ x : H, ‖x - m‖ ^ 2 ∂(P : Measure H)) + ‖m‖ ^ 2 = _
  simp_rw [norm_sub_sq_real]
  have hadd := integral_add (h2.sub (hc.const_mul 2)) (integrable_const (‖m‖ ^ 2))
  have hsub := integral_sub h2 (hc.const_mul 2)
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul]
  have hi : (∫ x : H, inner ℝ x m ∂(P : Measure H)) = ‖m‖ ^ 2 := by
    calc
      _ = ∫ x : H, inner ℝ m x ∂(P : Measure H) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => (real_inner_comm x m).symm)
      _ = inner ℝ m m := integral_inner hp m
      _ = ‖m‖ ^ 2 := real_inner_self_eq_norm_sq m
  rw [hi]
  simp [integral_const]
  ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Finite extended norm-square moment is equivalent to ordinary integrability. -/
theorem normSecondMoment_ne_top_iff_integrable (P : ProbabilityMeasure H) :
    probabilityMeasureNormSecondMoment P ≠ ∞ ↔
      Integrable (fun x : H => ‖x‖ ^ 2) (P : Measure H) :=
  lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Eventually.of_forall (fun x => sq_nonneg ‖x‖))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Integrable quadratic moments agree with their extended-integral representation. -/
theorem normSecondMoment_eq_of_integrable (P : ProbabilityMeasure H)
    (h : Integrable (fun x : H => ‖x‖ ^ 2) (P : Measure H)) :
    probabilityMeasureNormSecondMoment P = ENNReal.ofReal (∫ x : H, ‖x‖ ^ 2 ∂(P : Measure H)) :=
  (ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall (fun x => sq_nonneg ‖x‖))).symm

/-- Exact finite norm-square moment of an independent sum, with only the input centered. -/
theorem additiveOutputProbabilityMeasure_normSecondMoment_eq_of_finite
    (P Q : ProbabilityMeasure H)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞)
    (hQ2 : probabilityMeasureNormSecondMoment Q ≠ ∞)
    (hPmean : ∫ x : H, x ∂(P : Measure H) = 0) :
    probabilityMeasureNormSecondMoment (additiveOutputProbabilityMeasure P Q) ≠ ∞ ∧
      probabilityMeasureNormSecondMoment (additiveOutputProbabilityMeasure P Q) =
        probabilityMeasureNormSecondMoment P + probabilityMeasureNormSecondMoment Q := by
  have hp := (normSecondMoment_ne_top_iff_integrable P).mp hP2
  have hq := (normSecondMoment_ne_top_iff_integrable Q).mp hQ2
  obtain ⟨hs, he⟩ := additiveOutputProbabilityMeasure_integral_norm_sq P Q hp hq hPmean
  refine ⟨(normSecondMoment_ne_top_iff_integrable _).mpr hs, ?_⟩
  rw [normSecondMoment_eq_of_integrable _ hs, normSecondMoment_eq_of_integrable P hp,
    normSecondMoment_eq_of_integrable Q hq, he,
    ENNReal.ofReal_add (integral_nonneg (fun x => sq_nonneg ‖x‖))
      (integral_nonneg (fun x => sq_nonneg ‖x‖))]

/-- A finite independent-sum moment yields the missing noise moment and the exact decomposition. -/
theorem additiveOutputProbabilityMeasure_normSecondMoment_eq
    (P Q : ProbabilityMeasure H)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞)
    (hPmean : ∫ x : H, x ∂(P : Measure H) = 0)
    (hS2 : probabilityMeasureNormSecondMoment (additiveOutputProbabilityMeasure P Q) ≠ ∞) :
    probabilityMeasureNormSecondMoment Q ≠ ∞ ∧
      probabilityMeasureNormSecondMoment (additiveOutputProbabilityMeasure P Q) =
        probabilityMeasureNormSecondMoment P + probabilityMeasureNormSecondMoment Q := by
  have hq := additiveOutputProbabilityMeasure_integrable_norm_sq_right P Q
    ((normSecondMoment_ne_top_iff_integrable P).mp hP2)
    ((normSecondMoment_ne_top_iff_integrable _).mp hS2)
  have hQ2 := (normSecondMoment_ne_top_iff_integrable Q).mpr hq
  exact ⟨hQ2, (additiveOutputProbabilityMeasure_normSecondMoment_eq_of_finite
    P Q hP2 hQ2 hPmean).2⟩

/-- Centering preserves finite second moments and removes precisely the squared mean. -/
theorem meanCenteredProbabilityMeasure_normSecondMoment (P : ProbabilityMeasure H)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞) :
    probabilityMeasureNormSecondMoment (meanCenteredProbabilityMeasure P) ≠ ∞ ∧
      probabilityMeasureNormSecondMoment (meanCenteredProbabilityMeasure P) +
        ENNReal.ofReal (‖∫ x : H, x ∂(P : Measure H)‖ ^ 2) = probabilityMeasureNormSecondMoment P := by
  have hp := (normSecondMoment_ne_top_iff_integrable P).mp hP2
  obtain ⟨hc, he⟩ := meanCenteredProbabilityMeasure_integral_norm_sq P hp
  refine ⟨(normSecondMoment_ne_top_iff_integrable _).mpr hc, ?_⟩
  rw [normSecondMoment_eq_of_integrable _ hc, normSecondMoment_eq_of_integrable P hp,
    ← ENNReal.ofReal_add (integral_nonneg (fun x => sq_nonneg ‖x‖)) (sq_nonneg _), he]

end FormalDP
