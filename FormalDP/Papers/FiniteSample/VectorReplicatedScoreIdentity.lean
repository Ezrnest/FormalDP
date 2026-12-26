import FormalDP.Papers.FiniteSample.VectorReplicatedScore

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory RealInnerProductSpace
namespace FormalDP

/-- Forgetting the independently sampled labels yields the full latent-row
experiment with the label-averaged release. -/
theorem vectorReplicatedScore_latent_marginal {d m n : ℕ} [NeZero m]
    (M : Mechanism (VectorSignRecord d) (E d) n) :
    ((vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreKernel M).map
      (fun z : VectorReplicatedScoreInput d m n × E d => (z.1.1, z.2))) =
      (vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) ⊗ₘ
      (replicatedAveragedMechanism M).kernel.comap Prod.snd measurable_snd := by
  let B := (Fin d → ℝ) × Dataset (VectorSignRecord d) m
  let D := VectorReplicatedScoreInput d m n
  let K : Kernel D (E d) := vectorReplicatedScoreKernel M
  let N := replicatedAveragedMechanism (m := m) M
  let h : D × E d → B × E d := fun z => (z.1.1, z.2)
  have hmeas : Measurable h := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  change ((vectorReplicatedScoreInputLaw d m n ⊗ₘ K).map h) =
    (vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) ⊗ₘ
      N.kernel.comap Prod.snd measurable_snd
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.compProd_apply (hmeas hA), Measure.compProd_apply hA]
  have hF : Measurable (fun z : D => K z (Prod.mk z ⁻¹' (h ⁻¹' A))) :=
    Kernel.measurable_kernel_prodMk_left (hmeas hA)
  rw [vectorReplicatedScoreInputLaw, lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro z
  let A' := Prod.mk z ⁻¹' A
  have hA' : MeasurableSet A' := measurable_prodMk_left hA
  change (∫⁻ labels, M.kernel (replicatedSample z.2 labels) A' ∂replicatedLabelLaw m n) =
    N.kernel z.2 A'
  rw [replicatedAveragedMechanism_apply, Measure.bind_apply hA' M.kernel.aemeasurable,
    ← replicatedSample_law z.2, lintegral_map (M.kernel.measurable_coe hA') (measurable_of_finite _)]
  rfl

private theorem vectorScoreAveraged_bounded {d m n : ℕ} [NeZero m]
    (M : Mechanism (VectorSignRecord d) (E d) n)
    (hY : ∀ S j, ∀ᵐ y ∂M.kernel S, |y j| ≤ 1)
    (S : Dataset (VectorSignRecord d) m) (j : Fin d) :
    ∀ᵐ y ∂(replicatedAveragedMechanism M).kernel S, |y j| ≤ 1 := by
  have hm : MeasurableSet {y : E d | ¬ |y j| ≤ 1} :=
    (measurableSet_le (continuous_abs.measurable.comp (EuclideanSpace.proj j).continuous.measurable) measurable_const).compl
  have hn (Z : Dataset (VectorSignRecord d) n) :
      M.kernel Z {y : E d | ¬ |y j| ≤ 1} = 0 := ae_iff.mp (hY Z j)
  rw [ae_iff, replicatedAveragedMechanism_apply, Measure.bind_apply hm M.kernel.aemeasurable]
  simp only [hn, lintegral_zero]

private theorem vectorScoreLatentRowScore_measurable {d m : ℕ} (i : Fin m) :
    Measurable (fun z : ((Fin d → ℝ) × Dataset (VectorSignRecord d) m) × E d =>
      (vectorScoreSampleOperator z.1.1 z.1.2 (vectorScoreWeightedError z.1.1 z.2)) i) := by
  let v : (Fin d → ℝ) × E d → E d := fun z => vectorScoreWeightedError z.1 z.2
  let f : ((Fin d → ℝ) × Dataset (VectorSignRecord d) m) × E d →
      (Fin d → ℝ) × (VectorSignRecord d × E d) := fun z => (z.1.1, (z.1.2 i, z.2))
  have hf : Measurable f := (measurable_fst.comp measurable_fst).prodMk
    (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have h : (fun z : ((Fin d → ℝ) × Dataset (VectorSignRecord d) m) × E d =>
      (vectorScoreSampleOperator z.1.1 z.1.2 (vectorScoreWeightedError z.1.1 z.2)) i) =
      vectorScoreDirectionalOutput v ∘ f :=
    funext fun z => vectorScoreSampleOperator_apply _ _ _ _
  rw [h]
  exact (vectorScoreDirectionalOutput_measurable v (vectorScoreWeightedError_measurable _)).comp hf

/-- In the random-replication experiment, small squared risk for the latent
population parameter forces the same lower bound on the total score. -/
theorem vectorReplicatedScore_sharedScore_ge {d m n : ℕ} [NeZero m]
    (M : Mechanism (VectorSignRecord (d + 1)) (E (d + 1)) n)
    (hY : ∀ S j, ∀ᵐ y ∂M.kernel S, |y j| ≤ 1)
    (hRisk : (∫⁻ z : VectorReplicatedScoreInput (d + 1) m n × E (d + 1),
      ENNReal.ofReal (‖z.2 - WithLp.toLp 2 z.1.1.1‖ ^ 2) ∂
        (vectorReplicatedScoreInputLaw (d + 1) m n ⊗ₘ vectorReplicatedScoreKernel M)) ≤
          ENNReal.ofReal ((d + 1 : ℕ) / 48 : ℝ)) :
    let P := vectorReplicatedScoreInputLaw (d + 1) m n ⊗ₘ vectorReplicatedScoreKernel M
    ((d + 1 : ℕ) : ℝ) / 12 ≤
      ∑ i : Fin m, ∫ z, (vectorScoreSampleOperator z.1.1.1 z.1.1.2
        (vectorScoreWeightedError z.1.1.1 z.2)) i ∂P := by
  dsimp only
  let D := d + 1
  let T := Fin D → ℝ
  let S := Dataset (VectorSignRecord D) m
  let B := (T × S) × E D
  let A := VectorReplicatedScoreInput D m n × E D
  let P := vectorReplicatedScoreInputLaw D m n ⊗ₘ vectorReplicatedScoreKernel M
  let N := replicatedAveragedMechanism (m := m) M
  let Q := (vectorScoreParameterLaw D ⊗ₘ vectorScoreRowsKernel D m) ⊗ₘ
    N.kernel.comap Prod.snd measurable_snd
  let f : A → B := fun z => (z.1.1, z.2)
  let F : B → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z.2 - WithLp.toLp 2 z.1.1‖ ^ 2)
  let C (i : Fin m) (z : B) :=
    (vectorScoreSampleOperator z.1.1 z.1.2 (vectorScoreWeightedError z.1.1 z.2)) i
  have hf : Measurable f := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hF : Measurable F :=
    (measurable_snd.sub ((euclideanCoordinateEquiv _).measurable.comp
      (measurable_fst.comp measurable_fst))).norm.pow_const _ |>.ennreal_ofReal
  have hm : P.map f = Q := vectorReplicatedScore_latent_marginal M
  have hRisk' : (∫⁻ z, F z ∂Q) ≤ ENNReal.ofReal ((D : ℝ) / 48) := by
    rw [← hm, lintegral_map hF hf]
    exact hRisk
  have hScore := vectorScoreRowExperiment_sharedScore_ge N (vectorScoreAveraged_bounded M hY) hRisk'
  change (D : ℝ) / 12 ≤ ∑ i : Fin m, ∫ z, C i z ∂Q at hScore
  have h (i : Fin m) : (∫ z, C i z ∂Q) = ∫ z, C i (f z) ∂P := by
    rw [← hm]
    exact integral_map hf.aemeasurable (vectorScoreLatentRowScore_measurable i).aestronglyMeasurable
  simpa only [h] using hScore

set_option maxHeartbeats 600000 in
/-- The replicated experiment has the same parameter-output score identity,
including the actual, randomly chosen labels in the joint experiment. -/
theorem vectorReplicatedScore_sharedScore {d m n : ℕ} [NeZero m]
    (M : Mechanism (VectorSignRecord (d + 1)) (E (d + 1)) n)
    (hY : ∀ S j, ∀ᵐ y ∂M.kernel S, |y j| ≤ 1) :
    let P := vectorReplicatedScoreInputLaw (d + 1) m n ⊗ₘ vectorReplicatedScoreKernel M
    (∑ i : Fin m, ∫ z,
      (vectorScoreSampleOperator z.1.1.1 z.1.1.2
        (vectorScoreWeightedError z.1.1.1 z.2)) i ∂P) =
      2 * (∫ z, ⟪(WithLp.toLp 2 z.1.1.1 : E (d + 1)), z.2⟫ ∂P) := by
  dsimp only
  let T := Fin (d + 1) → ℝ
  let S := Dataset (VectorSignRecord (d + 1)) m
  let B := (T × S) × E (d + 1)
  let D := VectorReplicatedScoreInput (d + 1) m n × E (d + 1)
  let P := vectorReplicatedScoreInputLaw (d + 1) m n ⊗ₘ vectorReplicatedScoreKernel M
  let N := replicatedAveragedMechanism (m := m) M
  let Q := (vectorScoreParameterLaw (d + 1) ⊗ₘ vectorScoreRowsKernel (d + 1) m) ⊗ₘ
    N.kernel.comap Prod.snd measurable_snd
  let f : D → B := fun z => (z.1.1, z.2)
  let Y : B → E (d + 1) := Prod.snd
  let U : B → E (d + 1) := fun z => vectorScoreWeightedError z.1.1 (Y z)
  let C (i : Fin m) (z : B) := vectorScoreSampleOperator z.1.1 z.1.2 (U z) i
  let G (z : B) := ⟪(WithLp.toLp 2 z.1.1 : E (d + 1)), Y z⟫
  have hf : Measurable f := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hC (i : Fin m) : Measurable (C i) := vectorScoreLatentRowScore_measurable i
  have hG : Measurable G :=
    ((euclideanCoordinateEquiv _).measurable.comp (measurable_fst.comp measurable_fst)).inner
      measurable_snd
  have hMarginal : P.map f = Q := vectorReplicatedScore_latent_marginal M
  have h := vectorScoreRowExperiment_sharedScore N (vectorScoreAveraged_bounded M hY)
  change (∑ i : Fin m, ∫ z : B, C i z ∂Q) = 2 * ∫ z : B, G z ∂Q at h
  rw [← hMarginal] at h
  simp_rw [integral_map hf.aemeasurable (hC _).aestronglyMeasurable,
    integral_map hf.aemeasurable hG.aestronglyMeasurable] at h
  exact h

end FormalDP
