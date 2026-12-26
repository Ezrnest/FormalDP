import FormalDP.Papers.FiniteSample.VectorReplicatedScore
import FormalDP.Papers.FiniteSample.VectorScoreTail

/-! Transfer of the fixed-label directional tail to the actual replicated score experiment. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {d m n : ℕ} {Y : Type*} [MeasurableSpace Y]

private abbrev LatentRows (d m : ℕ) := (Fin d → ℝ) × Dataset (VectorSignRecord d) m

/-- An integral under the actual augmented law can condition on the sampled
labels before integrating the parameter, rows, and private output. -/
theorem vectorReplicatedScore_lintegral_condition_on_labels [NeZero m]
    (K : Kernel (VectorReplicatedScoreInput d m n) Y) [IsMarkovKernel K]
    (F : VectorReplicatedScoreInput d m n × Y → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ K)) =
      ∫⁻ labels : Dataset (Fin m) n, (∫⁻ z : LatentRows d m × Y, F ((z.1,labels),z.2)
        ∂((vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) ⊗ₘ
          K.comap (fun x => (x,labels)) measurable_prodMk_right)) ∂replicatedLabelLaw m n := by
  rw [Measure.lintegral_compProd hF, vectorReplicatedScoreInputLaw,
    lintegral_prod_symm' _ (hF.lintegral_kernel_prod_right' (κ := K))]
  apply lintegral_congr
  intro labels
  have hme : Measurable (fun z : LatentRows d m × Y => F ((z.1,labels),z.2)) :=
    hF.comp (((measurable_fst : Measurable (Prod.fst : LatentRows d m × Y → LatentRows d m)).prodMk
      measurable_const).prodMk measurable_snd)
  rw [Measure.lintegral_compProd hme]
  rfl

/-- The actual replicated score comparison has the weighted one-sided
truncated bound, with the exact group multiplier from the sampled labels. -/
theorem vectorReplicatedScore_directionalTruncated_weighted_le [NeZero m]
    (M : Mechanism (VectorSignRecord d) (E d) n) (i : Fin m)
    (U : (Fin d → ℝ) × E d → E d) (hU : Measurable U)
    {a ε R : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hR : 0 ≤ R)
    (hMoment : (∫⁻ z, ENNReal.ofReal (‖U (z.1.1.1,z.2)‖^2)
      ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreKernel M)) ≤ ENNReal.ofReal R) :
    (∫⁻ z : VectorReplicatedScoreInput d m n × E d,
      ENNReal.ofReal (Real.exp ((datasetCounts z.1.2 i:ℝ)*ε)) *
        (if a*‖U (z.1.1.1,z.2)‖ < vectorSignRowDirectionalScore z.1.1.1 (U (z.1.1.1,z.2)) (z.1.1.2 i)
        then ENNReal.ofReal (vectorSignRowDirectionalScore z.1.1.1 (U (z.1.1.1,z.2)) (z.1.1.2 i)) else 0)
      ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreFreshKernel M i)) ≤
      ENNReal.ofReal (Real.sqrt R*Real.exp ((Real.exp 1+1)/2*((n:ℝ)*(Real.exp ε-1)/m)-a^2/4)) := by
  let H := VectorReplicatedScoreInput d m n × E d
  let J := LatentRows d m × E d
  let L := Dataset (Fin m) n
  let g (z : H) : (Fin d → ℝ) × E d := (z.1.1.1,z.2)
  let s (z : H) : ℝ := vectorSignRowDirectionalScore z.1.1.1 (U (g z)) (z.1.1.2 i)
  let U₂ (z : H) := ENNReal.ofReal (‖U (g z)‖^2)
  let f (z : H) := ENNReal.ofReal (Real.exp ((datasetCounts z.1.2 i:ℝ)*ε))
  let T (z : H) := if a*‖U (g z)‖ < s z then ENNReal.ofReal (s z) else 0
  have hg : Measurable g :=
    (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
  have hU₂ : Measurable U₂ := ((hU.comp hg).norm.pow_const _).ennreal_ofReal
  have hf : Measurable f := (measurable_of_finite (fun labels : L =>
    ENNReal.ofReal (Real.exp ((datasetCounts labels i:ℝ)*ε)))).comp (measurable_snd.comp measurable_fst)
  have hs : Measurable s := by
    let map (z : H) := (z.1.1.1,(z.1.1.2 i,z.2))
    have hmap : Measurable map :=
      ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
        (((measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd)
    exact (vectorScoreDirectionalOutput_measurable U hU).comp hmap
  have hT : Measurable T :=
    hs.ennreal_ofReal.ite (measurableSet_lt (measurable_const.mul (hU.comp hg).norm) hs) measurable_const
  have hK (labels : L) :
      (vectorReplicatedScoreKernel (m := m) M).comap (fun x => (x,labels)) measurable_prodMk_right =
        (replicatedMechanism M labels).kernel.comap Prod.snd measurable_snd := by
    ext x A hA
    rfl
  have hQ (labels : L) :
      (vectorReplicatedScoreFreshKernel M i).comap (fun x => (x,labels)) measurable_prodMk_right =
        vectorScoreFreshKernel (replicatedMechanism M labels) i := by
    ext x A hA
    rfl
  change (∫⁻ z, U₂ z ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreKernel M)) ≤ _ at hMoment
  rw [vectorReplicatedScore_lintegral_condition_on_labels _ U₂ hU₂] at hMoment
  simp_rw [hK] at hMoment
  have h := vectorScoreReplicated_directionalTruncated_weighted_le M i U hU ha hε hε₁ hR hMoment
  apply le_trans ?_ h
  change (∫⁻ z, f z*T z ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreFreshKernel M i)) ≤ _
  rw [vectorReplicatedScore_lintegral_condition_on_labels _ _ (hf.fun_mul hT)]
  unfold replicatedLabelLaw
  apply lintegral_mono
  intro labels
  dsimp only
  rw [hQ labels]
  have hfT : Measurable (fun z : J => T ((z.1,labels),z.2)) :=
    hT.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  exact le_of_eq (lintegral_const_mul (ENNReal.ofReal (Real.exp ((datasetCounts labels i:ℝ)*ε))) hfT)

end FormalDP
end
