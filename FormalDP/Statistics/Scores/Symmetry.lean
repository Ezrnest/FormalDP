import FormalDP.Statistics.Scores.Covariance
import FormalDP.LinearAlgebra.HilbertSchmidt
import Mathlib.Probability.IdentDistrib

/-!
# Centrally symmetric scores

Support functions of the actual statistic range give dimension-free pairing
bounds from symmetry in distribution alone; no involution on the sample space
and no pointwise symmetric score representative are assumed.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {p d : ℕ}

/-- The trace pairing is the integral pairing against the actual score. -/
theorem scoreOperator_hilbertSchmidt_pairing (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E d)) (A : E p →L[ℝ] E d) :
    (∑ i : Fin p, ⟪A (EuclideanSpace.basisFun (Fin p) ℝ i),
      scoreOperator s Φ.toFun (Φ.memLp μ 2) (EuclideanSpace.basisFun (Fin p) ℝ i)⟫) =
      ∫ x, ⟪A (s.toFun x), Φ.toFun x⟫ ∂μ := by
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  have hi (i : Fin p) : Integrable (fun x => ⟪s.toFun x, e i⟫ * ⟪A (e i), Φ.toFun x⟫) μ :=
    (s.memLp.inner_const (e i)).integrable_mul ((Φ.memLp μ 2).const_inner (A (e i)))
  calc
    _ = ∑ i, ∫ x, ⟪s.toFun x, e i⟫ * ⟪A (e i), Φ.toFun x⟫ ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [scoreOperator_apply, ← integral_inner (score_integrand_integrable s (Φ.memLp μ 2) (e i))]
      simp only [inner_smul_right]
      rfl
    _ = ∫ x, ∑ i, ⟪s.toFun x, e i⟫ * ⟪A (e i), Φ.toFun x⟫ ∂μ :=
      (integral_finsetSum _ (fun i _ => hi i)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp_rw [← A.adjoint_inner_right]
      rw [e.sum_inner_mul_inner, A.adjoint_inner_right]

omit [IsProbabilityMeasure μ] in
/-- Isotropic Fisher information determines every linear image's second moment. -/
theorem score_integral_norm_sq_of_isotropic (s : Score μ p) (A : E p →L[ℝ] E d)
    {κ : ℝ} (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    (∫ x, ‖A (s.toFun x)‖^2 ∂μ) = κ * hilbertSchmidtNorm A ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hi (j : Fin d) := (s.memLp.inner_const (A.adjoint (e j))).integrable_sq
  calc
    _ = ∫ x, ∑ j : Fin d, ⟪s.toFun x, A.adjoint (e j)⟫^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp_rw [A.adjoint_inner_right]
      exact (e.sum_sq_inner_left (A (s.toFun x))).symm
    _ = ∑ j : Fin d, ∫ x, ⟪s.toFun x, A.adjoint (e j)⟫^2 ∂μ :=
      integral_finsetSum _ (fun j _ => hi j)
    _ = ∑ j : Fin d, κ * ‖A.adjoint (e j)‖^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← fisherInformation_quadratic, hI]
      simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        real_inner_self_eq_norm_sq]
    _ = _ := by
      rw [← Finset.mul_sum, ← hilbertSchmidtNorm_sq, hilbertSchmidtNorm_adjoint]

/-- Central symmetry halves the support width in expectation. -/
theorem symmetricScore_pairing_le (s : Score μ p)
    (hs : IdentDistrib s.toFun (fun x => -s.toFun x) μ μ)
    (Φ : UnitDiameterStatistic X (E d)) (A : E p →L[ℝ] E d) :
    (∫ x, ⟪A (s.toFun x), Φ.toFun x⟫ ∂μ) ≤ (1 / 2 : ℝ) * ∫ x, ‖A (s.toFun x)‖ ∂μ := by
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨C, hC, hb⟩ := Φ.exists_norm_bound
  have hA : MemLp (fun x => A (s.toFun x)) 2 μ := s.memLp.continuousLinearMap_comp A
  have hsup : Integrable (fun x => Φ.support (A (s.toFun x))) μ := by
    apply Integrable.mono' ((hA.integrable (by norm_num)).norm.const_mul C)
      (Φ.support_continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => Φ.norm_support_le (C := ⟨C, hC⟩) hb _
  have hsupneg : Integrable (fun x => Φ.support (-A (s.toFun x))) μ := by
    apply Integrable.mono' (((hA.neg).integrable (by norm_num)).norm.const_mul C)
      (Φ.support_continuous.comp_aestronglyMeasurable hA.neg.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => Φ.norm_support_le (C := ⟨C, hC⟩) hb _
  have he : (∫ x, Φ.support (A (s.toFun x)) ∂μ) =
      ∫ x, Φ.support (-A (s.toFun x)) ∂μ := by
    have he := (hs.comp (Φ.support_continuous.comp A.continuous).measurable).integral_eq
    simpa only [Function.comp_apply, map_neg] using he
  have hw := integral_mono (hsup.add hsupneg) (hA.integrable (by norm_num)).norm
    (fun x => Φ.support_width_le (A (s.toFun x)))
  simp only [Pi.add_apply] at hw
  rw [integral_add hsup hsupneg, ← he] at hw
  have hip : Integrable (fun x => ⟪A (s.toFun x), Φ.toFun x⟫) μ :=
    Integrable.mono' (hA.norm.integrable_mul (Φ.memLp μ 2).norm)
      (hA.aestronglyMeasurable.inner (Φ.memLp μ 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => norm_inner_le_norm _ _)
  have hi := integral_mono hip hsup
    (fun x => Φ.inner_le_support (A (s.toFun x)) x)
  linarith

/-- Sharp HS information contraction for symmetric isotropic scores, without
any fixed-radius assumption and for every finite-dimensional statistic. -/
theorem symmetricScore_hilbertSchmidt_sq_le (s : Score μ p)
    (hs : IdentDistrib s.toFun (fun x => -s.toFun x) μ μ) {κ : ℝ}
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p))
    (hκ : 0 ≤ κ) (Φ : UnitDiameterStatistic X (E d)) :
    hilbertSchmidtNorm (scoreOperator s Φ.toFun (Φ.memLp μ 2)) ^ 2 ≤ κ / 4 := by
  let A := scoreOperator s Φ.toFun (Φ.memLp μ 2)
  have hp := symmetricScore_pairing_le s hs Φ A
  have he := scoreOperator_hilbertSchmidt_pairing s Φ A
  have he' : hilbertSchmidtNorm A ^ 2 = ∫ x, ⟪A (s.toFun x), Φ.toFun x⟫ ∂μ := by
    rw [hilbertSchmidtNorm_sq]
    simpa only [A, real_inner_self_eq_norm_sq] using he
  rw [← he'] at hp
  have hA := (s.memLp.continuousLinearMap_comp A).norm
  have hv := variance_nonneg (fun x => ‖A (s.toFun x)‖) μ
  rw [variance_eq_sub hA] at hv
  simp only [Pi.pow_apply] at hv
  rw [score_integral_norm_sq_of_isotropic s A hI] at hv
  have hn : 0 ≤ ∫ x, ‖A (s.toFun x)‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hsq := sq_nonneg (hilbertSchmidtNorm A)
  nlinarith [sq_nonneg ((∫ x, ‖A (s.toFun x)‖ ∂μ) - 2 * hilbertSchmidtNorm A ^ 2)]

end FormalDP
end
