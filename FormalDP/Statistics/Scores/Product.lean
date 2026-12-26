import FormalDP.Statistics.Scores.Basic
import FormalDP.Probability.IID
import Mathlib.Probability.Moments.Variance

/-!
# Scores and Fisher information for product experiments

The iid case specializes the sum and variance identities for independent
records. Neither the summands nor their sum need have full rank.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP

variable {ι : Type*} [Fintype ι]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)] {p : ℕ}
    (ν : (i : ι) → Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : (i : ι) → Score (ν i) p)

/-- Sum of centered record scores under independent sampling. -/
def independentScore : Score (Measure.pi ν) p where
  toFun x := ∑ i, (s i).toFun (x i)
  memLp := memLp_finsetSum _ fun i _ =>
    (s i).memLp.comp_measurePreserving (measurePreserving_eval ν i)
  centered := by
    have hi (i : ι) : Integrable (fun x : ∀ j, D j => (s i).toFun (x i)) (Measure.pi ν) :=
      ((s i).memLp.comp_measurePreserving (measurePreserving_eval ν i)).integrable (by norm_num)
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_eq_zero
    intro i _
    have h := measurePreserving_eval ν i
    have e := integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable (s i).toFun _ by rw [h.map_eq]; exact (s i).memLp.aestronglyMeasurable)
    rw [h.map_eq] at e
    exact e.symm.trans (s i).centered

theorem independentScore_fisher_quadratic (a : E p) :
    ⟪a, fisherInformation (independentScore ν s) a⟫ =
      ∑ i, ⟪a, fisherInformation (s i) a⟫ := by
  have v := variance_sum_pi (μ := ν) (X := fun i x => ⟪(s i).toFun x, a⟫)
    (fun i => (s i).memLp.inner_const a)
  have he : (∑ i, fun x : ∀ j, D j => ⟪(s i).toFun (x i), a⟫) =
      fun x => ⟪(independentScore ν s).toFun x, a⟫ := by
    funext x
    simp only [Finset.sum_apply, independentScore, sum_inner]
  rw [he, variance_of_integral_eq_zero
    ((independentScore ν s).memLp.inner_const a).aestronglyMeasurable.aemeasurable
    (score_mean_inner (independentScore ν s) a)] at v
  rw [fisherInformation_quadratic, v]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_of_integral_eq_zero ((s i).memLp.inner_const a).aestronglyMeasurable.aemeasurable
    (score_mean_inner (s i) a), fisherInformation_quadratic]

/-- Additivity holds even when the record Fisher operators have different
kernels or the sample is empty. -/
theorem independentScore_fisher :
    fisherInformation (independentScore ν s) = ∑ i, fisherInformation (s i) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (by simp [fisherInformation_selfAdjoint])
  intro a
  simpa only [sum_apply, inner_sum] using independentScore_fisher_quadratic ν s a

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The centered L² sum of the individual scores, including an empty sample. -/
def iidScore (s : Score μ p) (n : ℕ) : Score (iidLaw μ n) p where
  toFun := fun S => ∑ i, s.toFun (S i)
  memLp := (independentScore (fun _ : Fin n => μ) (fun _ => s)).memLp
  centered := (independentScore (fun _ : Fin n => μ) (fun _ => s)).centered

theorem iidScore_inner (s : Score μ p) (n : ℕ) (h : E p) (S : Dataset X n) :
    ⟪(iidScore s n).toFun S, h⟫ = ∑ i, ⟪s.toFun (S i), h⟫ := by
  simp [iidScore, sum_inner]

/-- Independence gives exact sample-size scaling, without positive-definiteness assumptions. -/
theorem iidScore_fisher_quadratic (s : Score μ p) (n : ℕ) (h : E p) :
    ⟪h, fisherInformation (iidScore s n) h⟫ =
      (n : ℝ) * ⟪h, fisherInformation s h⟫ := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using!
    independentScore_fisher_quadratic (fun _ : Fin n => μ) (fun _ => s) h

/-- The complete Fisher operator scales by the sample size. -/
theorem iidScore_fisher (s : Score μ p) (n : ℕ) :
    fisherInformation (iidScore s n) = (n : ℝ) • fisherInformation s := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (by simp [fisherInformation_selfAdjoint])
  intro h
  simpa only [smul_apply, inner_smul_right] using iidScore_fisher_quadratic s n h

theorem iidScore_zero (s : Score μ p) : (iidScore s 0).toFun = 0 := by
  funext S
  simp [iidScore]

end FormalDP
end
