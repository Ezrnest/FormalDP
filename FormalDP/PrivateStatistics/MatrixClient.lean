import FormalDP.LinearAlgebra.InformationAllocation
import FormalDP.Statistics.Scores.Independent
import FormalDP.PrivateStatistics.SingleClient

/-!
# Single-client matrix contraction

The test vector is the projected score multiplied by the range inverse of
the raw Fisher operator. The identity J† J J† = J† includes every singular
case and avoids a separate rank reduction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP

section Independent

variable {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)] {p : ℕ}
    (ν : (i : ι) → Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : (i : ι) → Score (ν i) p)

private def weightedScore {Q : Measure Y} (U : Score Q p) [IsProbabilityMeasure Q]
    (W : E p →L[ℝ] E p) : Score Q p where
  toFun y := W (U.toFun y)
  memLp := U.memLp.continuousLinearMap_comp W
  centered := by rw [W.integral_comp_comm (U.memLp.integrable (by norm_num)), U.centered, map_zero]

private def recordEnergy {Q : Measure Y} (V : Score Q p) (i : ι) : ℝ :=
  ∫ z : D i × Y, ⟪(s i).toFun z.1, V.toFun z.2⟫ ^ 2 ∂(ν i).prod Q

private theorem sum_recordEnergy {Q : Measure Y} [IsProbabilityMeasure Q] (V : Score Q p) :
    ∑ i, recordEnergy ν s V i =
      ∫ y, ⟪V.toFun y, fisherInformation (independentScore ν s) (V.toFun y)⟫ ∂Q := by
  have he (i : ι) : recordEnergy ν s V i =
      ∫ y, ∫ x, ⟪(s i).toFun x, V.toFun y⟫ ^ 2 ∂ν i ∂Q :=
    integral_prod_symm _ (product_score_pairing_memLp (s i) V).integrable_sq
  simp_rw [he]
  have hi (i : ι) : Integrable (fun y => ∫ x, ⟪(s i).toFun x, V.toFun y⟫ ^ 2 ∂ν i) Q :=
    (product_score_pairing_memLp (s i) V).integrable_sq.integral_prod_right
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [independentScore_fisher_quadratic]
  exact Finset.sum_congr rfl fun i _ => (fisherInformation_quadratic (s i) _).symm

variable [DecidableEq ι] (K : Kernel ((i : ι) → D i) Y) [IsMarkovKernel K]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hK : IsProductZCDP K ρ)
include hρ hK

private theorem weighted_pairing_le (V : Score (K ∘ₘ Measure.pi ν) p) :
    (∫ y, ⟪(kernelScore (independentScore ν s) K).toFun y, V.toFun y⟫ ∂K ∘ₘ Measure.pi ν) ≤
      Real.sqrt ((Real.exp (2 * ρ) - 1) * (Fintype.card ι : ℝ)) *
        Real.sqrt (∑ i, recordEnergy ν s V i) := by
  rw [independentScore_pairing_sum ν s K V.memLp]
  let κ := Real.exp (2 * ρ) - 1
  have hκ : 0 ≤ κ := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hb (i : ι) : 0 ≤ recordEnergy ν s V i := integral_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ ∑ i, Real.sqrt κ * Real.sqrt (recordEnergy ν s V i) := by
      apply Finset.sum_le_sum
      intro i _
      have hg := product_score_pairing_memLp (s i) V
      exact centered_pairing_le_of_renyi_two
        (independentRecord_release_renyi ν K hρ hK i) hg (by
          rw [integral_prod_symm _ (hg.integrable (by norm_num))]
          simp [score_mean_inner])
    _ ≤ _ := by
      have h := Real.sum_sqrt_mul_sqrt_le (f := fun _ : ι => κ) Finset.univ (fun _ => hκ) hb
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm _ κ, κ] using h

/-- The weighted trace bound for any positive semidefinite
outer inverse W of the raw information J satisfying W J W = W. -/
theorem independentRecord_weighted_trace (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hWJ : (W.comp (fisherInformation (independentScore ν s))).comp W = W) :
    Matrix.trace (operatorMatrix p W *
      operatorMatrix p (fisherInformation (kernelScore (independentScore ν s) K))) ≤
        (Real.exp (2 * ρ) - 1) * (Fintype.card ι : ℝ) := by
  let U := kernelScore (independentScore ν s) K
  let V := weightedScore U W
  let a := ∫ y, ⟪U.toFun y, W (U.toFun y)⟫ ∂K ∘ₘ Measure.pi ν
  let b := (Real.exp (2 * ρ) - 1) * (Fintype.card ι : ℝ)
  have he : ∑ i, recordEnergy ν s V i = a := by
    rw [sum_recordEnergy]
    apply integral_congr_ae
    filter_upwards [] with y
    have hw := ContinuousLinearMap.adjoint_inner_right W (U.toFun y)
      (fisherInformation (independentScore ν s) (V.toFun y))
    rw [hW.1] at hw
    exact hw.symm.trans (congrArg (fun L : E p →L[ℝ] E p => ⟪U.toFun y, L (U.toFun y)⟫) hWJ)
  have ha : 0 ≤ a := integral_nonneg fun y => hW.2 _
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
    (Nat.cast_nonneg _)
  have hs : a ≤ Real.sqrt b * Real.sqrt a := by
    have h := weighted_pairing_le ν s K hρ hK V
    rw [he] at h
    exact h
  rw [← secondMoment_score U, ← secondMoment_weighted_trace _ _ _ hW]
  change a ≤ b
  rcases ha.eq_or_lt with hz | hp
  · exact hz.symm.trans_le hb
  have h := pow_le_pow_left₀ ha hs 2
  rw [mul_pow, Real.sq_sqrt hb, Real.sq_sqrt ha, sq] at h
  exact (mul_le_mul_iff_left₀ hp).mp h

/-- `lem:single-client-matrix-zcdp-information` (A.2). The information A
of the projected sum satisfies 0 ≤ A ≤ J and tr(J† A) ≤ (exp(2ρ) − 1)n.
The record spaces and laws may differ. Neither J nor A need be invertible. -/
theorem singleClient_matrix_zcdp_information :
    let S := independentScore ν s
    let J := operatorMatrix p (fisherInformation S)
    let A := operatorMatrix p (fisherInformation (kernelScore S K))
    let hJ : J.PosSemidef := (operatorMatrix_posSemidef_iff _).mpr
      (fisherInformation_positiveSemidefinite S)
    A.PosSemidef ∧ (J - A).PosSemidef ∧
      Matrix.trace (rangeInverse hJ.isHermitian * A) ≤
        (Real.exp (2 * ρ) - 1) * (Fintype.card ι : ℝ) := by
  intro S J A hJ
  refine ⟨(operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _),
    (loewnerLE_iff_matrix _ _).mp (kernelScore_fisher_le S K), ?_⟩
  let W := (operatorMatrix p).symm (rangeInverse hJ.isHermitian)
  have he : operatorMatrix p W = rangeInverse hJ.isHermitian := (operatorMatrix p).apply_symm_apply _
  have hw : PositiveSemidefinite W := (operatorMatrix_posSemidef_iff _).mp
    (he.symm ▸ rangeInverse_posSemidef hJ)
  rw [← he]
  apply independentRecord_weighted_trace ν s K hρ hK W hw
  apply (operatorMatrix p).injective
  rw [operatorMatrix_comp, operatorMatrix_comp, he]
  exact rangeInverse_mul_self_mul_rangeInverse hJ.isHermitian

/-- The projected trace is bounded by the raw trace and by the privacy
budget times the raw operator norm, for arbitrary independent records. -/
theorem singleClient_trace_zcdp_information :
    let S := independentScore ν s
    Matrix.trace (operatorMatrix p (fisherInformation (kernelScore S K))) ≤
      min (Matrix.trace (operatorMatrix p (fisherInformation S)))
        ((Real.exp (2 * ρ) - 1) * (Fintype.card ι : ℝ) * ‖fisherInformation S‖) := by
  intro S
  obtain ⟨hA, hu, ht⟩ := singleClient_matrix_zcdp_information ν s K hρ hK
  have hJ := (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite S)
  simpa only [clientTraceCap, ContinuousLinearEquiv.symm_apply_apply, min_comm] using
    clientTraceCap_bound hJ hA hu ht

end Independent

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}

/-- Joint privacy and data-processing bound for one client. -/
theorem singleClient_zcdp_information_min (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      min ((Real.exp (2 * ρ) - 1) * (n : ℝ) ^ 2 * ‖fisherInformation s‖)
        ((n : ℝ) * Matrix.trace (operatorMatrix p (fisherInformation s))) := by
  have hs : fisherInformation (independentScore (fun _ : Fin n => P) (fun _ => s)) =
      (n : ℝ) • fisherInformation s := iidScore_fisher s n
  simpa only [hs, Fintype.card_fin, map_smul, Matrix.trace_smul, smul_eq_mul, norm_smul,
    Real.norm_natCast, min_comm, sq, mul_assoc] using!
    singleClient_trace_zcdp_information (fun _ : Fin n => P) (fun _ => s) M.kernel hρ
      hM.toProductZCDP

/-- `lem:single-client-zcdp-information`. The bound holds also for zero budget,
zero records and singular one-sample Fisher information. -/
theorem singleClient_zcdp_information (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      (Real.exp (2 * ρ) - 1) * (n : ℝ) ^ 2 * ‖fisherInformation s‖ := by
  exact (le_min_iff.mp (singleClient_zcdp_information_min M s hρ hM)).1

end FormalDP
end
