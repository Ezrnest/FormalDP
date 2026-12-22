import FormalDP.LinearAlgebra.InformationRestriction
import FormalDP.Statistics.Scores.Independent

/-!
# Scores and conditional Fisher information under a parameter change

The adjoint acts on both raw and conditional scores. A rectangular
change of parameter can lose whitened information, while an invertible
change preserves it, even for a singular raw experiment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace
namespace FormalDP
namespace Score
variable {p r : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] (s : Score μ p) (L : E r →L[ℝ] E p)
    (K : Kernel X Y) [IsMarkovKernel K]

/-- Pull a score back along the derivative of a parameter map. -/
def pullback : Score μ r where
  toFun := L.adjoint ∘ s.toFun
  memLp := s.memLp.continuousLinearMap_comp L.adjoint
  centered := by
    change (∫ x, L.adjoint (s.toFun x) ∂μ) = 0
    rw [L.adjoint.integral_comp_comm (s.memLp.integrable (by norm_num)),s.centered,map_zero]

theorem pullback_fisher :
    fisherInformation (s.pullback L) =
      L.adjoint.comp ((fisherInformation s).comp L) := by
  rw [← secondMoment_score, ← secondMoment_score]
  have h := secondMoment_linearMap _ s.memLp L.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  exact h

theorem pullback_matrix :
    operatorMatrix r (fisherInformation (s.pullback L)) =
      (rectangularOperatorMatrix L)ᴴ * operatorMatrix p (fisherInformation s) *
        rectangularOperatorMatrix L := by
  rw [s.pullback_fisher,operatorMatrix_rectangular_congruence,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem ae_output {f g : Y → E r} (hf : Measurable f) (hg : Measurable g)
    (h : f ∘ Prod.snd =ᵐ[μ ⊗ₘ K] g ∘ Prod.snd) : f =ᵐ[μ.bind K] g := by
  have hm : (μ ⊗ₘ K).map Prod.snd = μ.bind K := Measure.snd_compProd _ _
  rw [← hm]
  exact (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun hf hg)).mpr h

/-- Conditional expectation commutes with the adjoint, on the actual
output marginal and without requiring a density on the output space. -/
theorem pullback_kernel :
    ((kernelScore s K).pullback L).toFun =ᵐ[μ.bind K]
      (kernelScore (s.pullback L) K).toFun := by
  apply ae_output K
    (L.adjoint.continuous.measurable.comp (kernelScore_stronglyMeasurable s K).measurable)
    (kernelScore_stronglyMeasurable (s.pullback L) K).measurable
  change L.adjoint ∘ ((kernelScore s K).toFun ∘ Prod.snd) =ᵐ[μ ⊗ₘ K]
    (kernelScore (s.pullback L) K).toFun ∘ Prod.snd
  rw [kernelScore_comp_snd, kernelScore_comp_snd]
  have hh := L.adjoint.comp_condExp_comm
    (m := MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›)
    ((jointScore s K).memLp.integrable (by norm_num))
  simpa only [conditionalScore,jointScore,pullback,Function.comp_assoc] using hh

theorem pullback_kernel_matrix :
    operatorMatrix r (fisherInformation (kernelScore (s.pullback L) K)) =
      (rectangularOperatorMatrix L)ᴴ * operatorMatrix p (fisherInformation (kernelScore s K)) *
        rectangularOperatorMatrix L := by
  rw [← fisherInformation_congr_ae _ _ (s.pullback_kernel L K),pullback_matrix]

/-- Whitened information of the observation relative to its input. -/
def channelTrace := informationTrace
  ((operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite s))
  (operatorMatrix p (fisherInformation (kernelScore s K)))

theorem pullback_trace_le : (s.pullback L).channelTrace K ≤ s.channelTrace K := by
  have hj := (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite s)
  have ha := (operatorMatrix_posSemidef_iff _).mpr
    (fisherInformation_positiveSemidefinite (kernelScore s K))
  have hd := (loewnerLE_iff_matrix _ _).mp (kernelScore_fisher_le s K)
  have hh := informationTrace_restrict hj ha hd (rectangularOperatorMatrix L)
  unfold channelTrace informationTrace
  rw [s.pullback_kernel_matrix, rangeInverse_congr _
    (hj.conjTranspose_mul_mul_same (rectangularOperatorMatrix L)).isHermitian (s.pullback_matrix L)]
  exact hh

theorem pullback_trace_eq_iff :
    (s.pullback L).channelTrace K = s.channelTrace K ↔
      ∃ D : Matrix (Fin r) (Fin p) ℝ,
        operatorMatrix p (fisherInformation s) * rectangularOperatorMatrix L * D =
          operatorMatrix p (fisherInformation (kernelScore s K)) := by
  have hj := (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite s)
  have ha := (operatorMatrix_posSemidef_iff _).mpr
    (fisherInformation_positiveSemidefinite (kernelScore s K))
  have hd := (loewnerLE_iff_matrix _ _).mp (kernelScore_fisher_le s K)
  have hh := informationTrace_restrict_eq_iff_factor hj ha hd (rectangularOperatorMatrix L)
  unfold channelTrace informationTrace
  rw [s.pullback_kernel_matrix, rangeInverse_congr _
    (hj.conjTranspose_mul_mul_same (rectangularOperatorMatrix L)).isHermitian (s.pullback_matrix L)]
  exact hh

omit [IsProbabilityMeasure μ] in
private theorem eq_of_toFun {a b : Score μ p} (h : a.toFun = b.toFun) : a = b := by
  cases a
  cases b
  simp_all

theorem pullback_comp {d : ℕ} (T : E d →L[ℝ] E r) :
    (s.pullback L).pullback T = s.pullback (L.comp T) := by
  apply eq_of_toFun
  funext x
  simp only [pullback, Function.comp_apply,
    ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply]

theorem pullback_id : s.pullback (ContinuousLinearMap.id ℝ (E p)) = s := by
  apply eq_of_toFun
  funext x
  simp [pullback]

theorem pullback_trace_recover (T : E p →L[ℝ] E r)
    (ht : Function.RightInverse T L) :
    (s.pullback L).channelTrace K = s.channelTrace K := by
  have he : L.comp T = ContinuousLinearMap.id ℝ (E p) := ContinuousLinearMap.ext ht
  have h := (s.pullback L).pullback_trace_le T K
  rw [pullback_comp,he,pullback_id] at h
  exact le_antisymm (s.pullback_trace_le L K) h

theorem pullback_trace_equiv (T : E r ≃L[ℝ] E p) :
    (s.pullback T.toContinuousLinearMap).channelTrace K = s.channelTrace K :=
  s.pullback_trace_recover T.toContinuousLinearMap K T.symm.toContinuousLinearMap
    T.apply_symm_apply

theorem pullback_independent {ι : Type*} [Fintype ι]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (ν : (i : ι) → Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (u : ∀ i, Score (ν i) p) :
    (independentScore ν u).pullback L = independentScore ν (fun i => (u i).pullback L) := by
  apply eq_of_toFun
  funext x
  simp only [pullback,independentScore,Function.comp_apply,map_sum]

end Score
end FormalDP
end
