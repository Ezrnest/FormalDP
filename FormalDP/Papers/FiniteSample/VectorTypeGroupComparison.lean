import FormalDP.Papers.FiniteSample.VectorTypeScore
import FormalDP.PrivateStatistics.ReplacementComparison
import FormalDP.Privacy.ConditionalDefect

/-! Refreshing one Gaussian type in the two-level sign experiment. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace FormalDP

private abbrev TypeInput (d m n : ℕ) :=
  (GaussianTypeContext d m n × Dataset (E d) m) × Dataset (VectorSignRecord d) n

variable {d m n : ℕ} {Y : Type*} [MeasurableSpace Y]

private def typeContextLaw [NeZero m] : Measure (GaussianTypeContext d m n) :=
  ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)).prod (replicatedLabelLaw m n)

private instance [NeZero m] : IsProbabilityMeasure (typeContextLaw (d := d) (m := m) (n := n)) := by
  unfold typeContextLaw
  letI : IsProbabilityMeasure ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)) :=
    (Measure.isProbabilityMeasure_map_iff (euclideanCoordinateEquiv d).measurable.aemeasurable).mpr inferInstance
  infer_instance

private def typeRowKernel : Kernel (GaussianTypeContext d m n × Dataset (E d) m)
    (Dataset (VectorSignRecord d) n) :=
  (logisticSignKernel _ vectorTypeParameter_measurable).map vectorGaussianTypeGroupSigns

private instance : IsMarkovKernel (typeRowKernel (d := d) (m := m) (n := n)) :=
  Kernel.IsMarkovKernel.map _ (measurable_of_finite _)

private theorem typeRowKernel_apply (b : GaussianTypeContext d m n) (H : Dataset (E d) m) :
    typeRowKernel (b, H) = Measure.pi (fun i : Fin n => vectorGaussianTypeRecordLaw b.1 (H (b.2 i))) := by
  rw [typeRowKernel, Kernel.map_apply _ (measurable_of_finite _)]
  exact vectorGaussianTypeGroupSigns_law b.1 H b.2

private def typeInputLaw [NeZero m] : Measure (TypeInput d m n) :=
  (typeContextLaw.prod (iidLaw (stdGaussian (E d)) m)) ⊗ₘ typeRowKernel

private instance [NeZero m] : IsProbabilityMeasure (typeInputLaw (d := d) (m := m) (n := n)) := by
  unfold typeInputLaw
  infer_instance

private def typeActualKernel (M : Mechanism (VectorSignRecord d) Y n) : Kernel (TypeInput d m n) Y :=
  M.kernel.comap Prod.snd measurable_snd

private instance (M : Mechanism (VectorSignRecord d) Y n) :
    IsMarkovKernel (typeActualKernel (d := d) (m := m) M) := by
  unfold typeActualKernel
  infer_instance

private def typeReplace (j : Fin m) (z : TypeInput d m n × E d) :
    GaussianTypeContext d m n × Dataset (E d) m :=
  (z.1.1.1, Function.update z.1.1.2 j z.2)

private theorem typeReplace_measurable (j : Fin m) : Measurable (typeReplace (d := d) (n := n) j) := by
  apply Measurable.prodMk (by fun_prop)
  apply Measurable.of_eval
  intro k
  by_cases h : k = j
  · subst k
    simpa only [Function.update_self] using
      (measurable_snd : Measurable (fun z : TypeInput d m n × E d => z.2))
  · simp_rw [Function.update_of_ne h]
    exact (measurable_pi_apply k).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))

private def typeGroup (b : GaussianTypeContext d m n) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i => b.2 i = j

private theorem typeGroup_card (b : GaussianTypeContext d m n) (j : Fin m) :
    (typeGroup b j).card = datasetCounts b.2 j := by
  classical
  rw [typeGroup, datasetCounts, Fintype.card_subtype]

private def typeOverwrite (j : Fin m)
    (z : (TypeInput d m n × E d) × Dataset (VectorSignRecord d) n) :
    Dataset (VectorSignRecord d) n :=
  datasetOverwrite (typeGroup z.1.1.1.1 j) z.1.1.2 z.2

private theorem typeOverwrite_measurable (j : Fin m) :
    Measurable (typeOverwrite (d := d) (n := n) j) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun z : (TypeInput d m n × E d) × Dataset (VectorSignRecord d) n =>
    if i ∈ typeGroup z.1.1.1.1 j then z.2 i else z.1.1.2 i)
  apply Measurable.ite _ (by fun_prop) (by fun_prop)
  simp only [typeGroup, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (measurableSet_singleton j).preimage
    ((measurable_pi_apply i).comp (by fun_prop))

/-- The fresh Gaussian vector supplies a second set of rows at the updated latent state. -/
private def typeRefreshDraw (j : Fin m) :
    Kernel (TypeInput d m n) (E d × Dataset (VectorSignRecord d) n) :=
  Kernel.const _ (stdGaussian (E d)) ⊗ₖ typeRowKernel.comap (typeReplace j) (typeReplace_measurable j)

private instance (j : Fin m) : IsMarkovKernel (typeRefreshDraw (d := d) (n := n) j) := by
  unfold typeRefreshDraw
  infer_instance

private def typeOverwritePair (j : Fin m)
    (z : TypeInput d m n × (E d × Dataset (VectorSignRecord d) n)) :
    Dataset (VectorSignRecord d) n :=
  typeOverwrite j ((z.1, z.2.1), z.2.2)

private theorem typeOverwritePair_measurable (j : Fin m) :
    Measurable (typeOverwritePair (d := d) (n := n) j) :=
  (typeOverwrite_measurable j).comp (by fun_prop)

/-- Preserve all old rows outside the selected group before applying the same mechanism. -/
private def typeRefreshKernel (M : Mechanism (VectorSignRecord d) Y n) (j : Fin m) :
    Kernel (TypeInput d m n) Y :=
  ((typeRefreshDraw j) ⊗ₖ M.kernel.comap (typeOverwritePair j)
    (typeOverwritePair_measurable j)).map Prod.snd

private instance (M : Mechanism (VectorSignRecord d) Y n) (j : Fin m) :
    IsMarkovKernel (typeRefreshKernel M j) := by
  unfold typeRefreshKernel
  exact Kernel.IsMarkovKernel.map _ measurable_snd

private theorem typeRefreshKernel_lintegral (M : Mechanism (VectorSignRecord d) Y n) (j : Fin m)
    (x : TypeInput d m n) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂typeRefreshKernel M j x) =
      ∫⁻ z, ∫⁻ S, ∫⁻ y, f y ∂M.kernel (typeOverwrite j ((x,z),S))
        ∂typeRowKernel (typeReplace j (x,z)) ∂stdGaussian (E d) := by
  unfold typeRefreshKernel
  rw [Kernel.map_apply _ measurable_snd, lintegral_map hf measurable_snd]
  change (∫⁻ a, (f ∘ Prod.snd) a ∂(typeRefreshDraw j ⊗ₖ
    M.kernel.comap (typeOverwritePair j) (typeOverwritePair_measurable j)) x) = _
  rw [Kernel.lintegral_compProd _ _ _ (hf.comp measurable_snd)]
  let F : E d × Dataset (VectorSignRecord d) n → ℝ≥0∞ := fun z =>
    ∫⁻ y, f y ∂M.kernel (typeOverwritePair j (x,z))
  have hF : Measurable F := (hf.lintegral_kernel).comp
    ((typeOverwritePair_measurable j).comp measurable_prodMk_left)
  change (∫⁻ z, F z ∂typeRefreshDraw j x) = _
  unfold typeRefreshDraw
  rw [Kernel.lintegral_compProd _ _ _ hF, Kernel.const_apply]
  rfl

private theorem typeRefresh_groupPrivacy (M : Mechanism (VectorSignRecord d) Y n)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (j : Fin m)
    (x : TypeInput d m n) (A : Set Y) (hA : MeasurableSet A) :
    typeActualKernel M x A ≤ approxDPFactor ε ^ datasetCounts x.1.1.2 j *
      typeRefreshKernel M j x A + recordContractionDefect ε δ 1 (datasetCounts x.1.1.2 j) := by
  let c := approxDPFactor ε ^ datasetCounts x.1.1.2 j
  let b := recordContractionDefect ε δ 1 (datasetCounts x.1.1.2 j)
  let F : E d → ℝ≥0∞ := fun z =>
    ∫⁻ S, M.kernel (typeOverwrite j ((x,z),S)) A ∂typeRowKernel (typeReplace j (x,z))
  have hf : Measurable F := by
    let K := typeRowKernel.comap (typeReplace (d := d) (n := n) j) (typeReplace_measurable j)
    have h : Measurable (fun w : (TypeInput d m n × E d) × Dataset (VectorSignRecord d) n =>
        M.kernel (typeOverwrite j w) A) := (M.kernel.measurable_coe hA).comp (typeOverwrite_measurable j)
    exact (h.lintegral_kernel_prod_right' (κ := K)).comp measurable_prodMk_left
  have hF (z : E d) : M.kernel x.2 A ≤ c * F z + b := by
    have h := (datasetOverwrite_output_groupPrivacy M hM hε hδ (typeGroup x.1.1 j)
      x.2 (typeRowKernel (typeReplace j (x,z))) A hA).1
    simpa [typeOverwrite, typeGroup_card, c, F, b] using h
  have h := lintegral_mono (μ := stdGaussian (E d)) hF
  rw [lintegral_add_left (measurable_const.fun_mul hf), lintegral_const_mul _ hf] at h
  have he : typeRefreshKernel M j x A = ∫⁻ z, F z ∂stdGaussian (E d) := by
    rw [← lintegral_indicator_one hA]
    exact Eq.trans (typeRefreshKernel_lintegral M j x (A.indicator (1 : Y → ℝ≥0∞))
      (measurable_const.indicator hA)) (by simp only [lintegral_indicator_one hA, F])
  rw [he]
  simpa [typeActualKernel, c, b] using h

private theorem typeInputLaw_lintegral [NeZero m] (f : TypeInput d m n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂typeInputLaw) =
      ∫⁻ b, ∫⁻ H, ∫⁻ S, f ((b,H),S) ∂typeRowKernel (b,H)
        ∂iidLaw (stdGaussian (E d)) m ∂typeContextLaw := by
  unfold typeInputLaw
  rw [Measure.lintegral_compProd hf, lintegral_prod _ hf.lintegral_kernel_prod_right'.aemeasurable]

private def typeOutcomeRegroup (q : VectorGaussianSignOutcome d m n Y) :
    TypeInput d m n × Y :=
  (((q.1,q.2.1.1), vectorGaussianTypeGroupSigns q.2.1.2),q.2.2)

private theorem typeOutcomeRegroup_measurable :
    Measurable (typeOutcomeRegroup (d := d) (m := m) (n := n) (Y := Y)) := by
  have h : Measurable (vectorGaussianTypeGroupSigns (d := d) (n := n)) := measurable_of_finite _
  unfold typeOutcomeRegroup
  fun_prop

/-- Grouping the flattened signs preserves integrals of the actual experiment. -/
private theorem typeActual_lintegral [NeZero m] (M : Mechanism (VectorSignRecord d) Y n)
    (f : TypeInput d m n × Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, f (typeOutcomeRegroup q) ∂vectorGaussianSignExperimentLaw (m := m) M) =
      ∫⁻ z, f z ∂(typeInputLaw ⊗ₘ typeActualKernel M) := by
  let K := M.kernel.comap vectorGaussianTypeGroupSigns (measurable_of_finite _)
  let P := vectorGaussianSignExperimentLaw (m := m) M
  change (∫⁻ q, (f ∘ typeOutcomeRegroup) q ∂P) = _
  unfold P vectorGaussianSignExperimentLaw
  rw [Measure.lintegral_compProd (hf.comp typeOutcomeRegroup_measurable),
    Measure.lintegral_compProd hf, typeInputLaw_lintegral _ hf.lintegral_kernel_prod_right']
  apply lintegral_congr
  intro b
  rw [gaussianTypeSignFamily_apply gaussianTypeCenter Prod.snd gaussianTypeLabel
    vectorTypeParameter_measurable K b]
  let g (z : (Dataset (E d) m × (Fin n × Fin d → Bool)) × Y) := f (typeOutcomeRegroup (b,z))
  have hg : Measurable g := (hf.comp typeOutcomeRegroup_measurable).comp measurable_prodMk_left
  change (∫⁻ z, g z ∂((iidLaw (stdGaussian (E d)) m ⊗ₘ
    gaussianTypeSignKernel (gaussianTypeCenter b) Prod.snd (gaussianTypeLabel b)) ⊗ₘ
      K.comap Prod.snd measurable_snd)) = _
  rw [Measure.lintegral_compProd hg, Measure.lintegral_compProd hg.lintegral_kernel_prod_right']
  apply lintegral_congr
  intro H
  let F : Dataset (VectorSignRecord d) n → ℝ≥0∞ := fun S => ∫⁻ y, f (((b,H),S),y) ∂M.kernel S
  have hF : Measurable F := (hf.lintegral_kernel_prod_right' (κ := typeActualKernel M)).comp
    measurable_prodMk_left
  change (∫⁻ s, F (vectorGaussianTypeGroupSigns s)
    ∂gaussianTypeSignKernel (gaussianTypeCenter b) Prod.snd (gaussianTypeLabel b) H) =
      ∫⁻ S, F S ∂typeRowKernel (b,H)
  rw [← lintegral_map hF (measurable_of_finite _), typeRowKernel_apply]
  exact congrArg (fun ν => ∫⁻ S, F S ∂ν) (vectorGaussianTypeGroupSigns_law b.1 H b.2)

private def typeReleaseMarginal [NeZero m] (M : Mechanism (VectorSignRecord d) Y n) :
    Measure (GaussianTypeContext d m n × Y) :=
  (typeInputLaw ⊗ₘ typeActualKernel M).map (fun z => (z.1.1.1,z.2))

private instance [NeZero m] (M : Mechanism (VectorSignRecord d) Y n) :
    IsProbabilityMeasure (typeReleaseMarginal (m := m) M) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem typeReleaseMarginal_lintegral [NeZero m]
    (M : Mechanism (VectorSignRecord d) Y n) (f : GaussianTypeContext d m n × Y → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ z, f z ∂typeReleaseMarginal M) =
      ∫⁻ b, ∫⁻ H, ∫⁻ S, ∫⁻ y, f (b,y) ∂M.kernel S ∂typeRowKernel (b,H)
        ∂iidLaw (stdGaussian (E d)) m ∂typeContextLaw := by
  let g : TypeInput d m n × Y → GaussianTypeContext d m n × Y := fun z => (z.1.1.1,z.2)
  have hg : Measurable g := by dsimp [g]; fun_prop
  rw [typeReleaseMarginal, lintegral_map hf hg]
  change (∫⁻ z, (f ∘ g) z ∂(typeInputLaw ⊗ₘ typeActualKernel M)) = _
  rw [Measure.lintegral_compProd (hf.comp hg),
    typeInputLaw_lintegral _ (hf.comp hg).lintegral_kernel_prod_right']
  rfl

/-- The overwritten sample has the row law of the updated latent population. -/
private theorem typeRefreshRows_lintegral (M : Mechanism (VectorSignRecord d) Y n)
    (j : Fin m) (b : GaussianTypeContext d m n) (H : Dataset (E d) m) (z : E d)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ S, ∫⁻ W, ∫⁻ y, f y ∂M.kernel (datasetOverwrite (typeGroup b j) S W)
      ∂typeRowKernel (b, Function.update H j z) ∂typeRowKernel (b,H)) =
        ∫⁻ S, ∫⁻ y, f y ∂M.kernel S ∂typeRowKernel (b, Function.update H j z) := by
  let g : Dataset (VectorSignRecord d) n → ℝ≥0∞ := fun S => ∫⁻ y, f y ∂M.kernel S
  have hg : Measurable g := hf.lintegral_kernel
  let e : Dataset (VectorSignRecord d) n × Dataset (VectorSignRecord d) n →
      Dataset (VectorSignRecord d) n := fun w => datasetOverwrite (typeGroup b j) w.1 w.2
  have he : Measurable e := measurable_of_finite _
  change (∫⁻ S, ∫⁻ W, (g ∘ e) (S,W) ∂typeRowKernel (b, Function.update H j z)
    ∂typeRowKernel (b,H)) = _
  rw [← lintegral_prod _ (hg.comp he).aemeasurable]
  change (∫⁻ w, g (e w) ∂((typeRowKernel (b,H)).prod
    (typeRowKernel (b, Function.update H j z)))) = _
  rw [← lintegral_map hg he]
  simp only [typeRowKernel_apply]
  rw [show e = _ from rfl, datasetOverwrite_productLaw]
  congr 2
  funext i
  by_cases hi : b.2 i = j
  · simp [typeGroup, hi]
  · simp [typeGroup, hi]

private theorem typeRefreshLatent_lintegral (M : Mechanism (VectorSignRecord d) Y n)
    (j : Fin m) (b : GaussianTypeContext d m n)
    (f : (GaussianTypeContext d m n × Y) × E d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ H, ∫⁻ S, ∫⁻ y, f ((b,y),H j) ∂typeRefreshKernel M j ((b,H),S)
      ∂typeRowKernel (b,H) ∂iidLaw (stdGaussian (E d)) m) =
        ∫⁻ z, ∫⁻ H, ∫⁻ S, ∫⁻ y, f ((b,y),z) ∂M.kernel S ∂typeRowKernel (b,H)
          ∂iidLaw (stdGaussian (E d)) m ∂stdGaussian (E d) := by
  let γ := stdGaussian (E d)
  let μ := iidLaw γ m
  let P (H : Dataset (E d) m) := typeRowKernel (b,H)
  let r (w : E d × Dataset (E d) m) := ∫⁻ S, ∫⁻ y, f ((b,y),w.1) ∂M.kernel S ∂P w.2
  have hr : Measurable r := by
    let K : Kernel ((E d × Dataset (E d) m) × Dataset (VectorSignRecord d) n) Y :=
      M.kernel.comap Prod.snd measurable_snd
    let L : Kernel (E d × Dataset (E d) m) (Dataset (VectorSignRecord d) n) :=
      typeRowKernel.comap (fun w => (b,w.2)) (by fun_prop)
    have h : Measurable (fun w : ((E d × Dataset (E d) m) × Dataset (VectorSignRecord d) n) × Y =>
        f ((b,w.2),w.1.1.1)) := hf.comp (by fun_prop)
    exact (h.lintegral_kernel_prod_right' (κ := K)).lintegral_kernel_prod_right' (κ := L)
  let v (w : Dataset (E d) m × E d) := (w.1 j, Function.update w.1 j w.2)
  have hv : MeasurePreserving v (μ.prod γ) (γ.prod μ) := iidLaw_replace_measurePreserving γ j
  calc
    _ = ∫⁻ H, ∫⁻ z, r (v (H,z)) ∂γ ∂μ := by
      apply lintegral_congr
      intro H
      let F : Y → ℝ≥0∞ := fun y => f ((b,y),H j)
      have hF : Measurable F := hf.comp (by fun_prop)
      let L := typeRowKernel.comap (typeReplace (d := d) (n := n) j) (typeReplace_measurable j)
      let K := M.kernel.comap (typeOverwrite j) (typeOverwrite_measurable j)
      have hG : Measurable (fun w : (TypeInput d m n × E d) × Dataset (VectorSignRecord d) n =>
          ∫⁻ y, F y ∂M.kernel (typeOverwrite j w)) :=
        hF.lintegral_kernel (κ := K)
      have hW : Measurable (fun w : Dataset (VectorSignRecord d) n × E d =>
          ∫⁻ W, ∫⁻ y, F y ∂M.kernel (typeOverwrite j ((((b,H),w.1),w.2),W))
            ∂typeRowKernel (b, Function.update H j w.2)) := by
        have he : Measurable (fun w : Dataset (VectorSignRecord d) n × E d =>
            (((b,H),w.1),w.2)) := by fun_prop
        exact (hG.lintegral_kernel_prod_right' (κ := L)).comp he
      change (∫⁻ S, ∫⁻ y, F y ∂typeRefreshKernel M j ((b,H),S) ∂P H) = _
      simp_rw [typeRefreshKernel_lintegral M j _ F hF]
      change (∫⁻ S, ∫⁻ z, (∫⁻ W, ∫⁻ y,
        F y ∂M.kernel (datasetOverwrite (typeGroup b j) S W)
          ∂P (Function.update H j z)) ∂γ ∂P H) =
        ∫⁻ z, r (v (H,z)) ∂γ
      rw [lintegral_lintegral_swap hW.aemeasurable]
      apply lintegral_congr
      intro z
      exact typeRefreshRows_lintegral M j b H z F hF
    _ = ∫⁻ w, r (v w) ∂(μ.prod γ) :=
      (lintegral_prod _ (hr.comp hv.measurable).aemeasurable).symm
    _ = ∫⁻ w, r w ∂(γ.prod μ) := by rw [← lintegral_map hr hv.measurable, hv.map_eq]
    _ = _ := lintegral_prod _ hr.aemeasurable

/-- After refresh, the old type is independent of the context and release.
Their marginal is the one from the original experiment. -/
private theorem typeRefresh_joint_lintegral [NeZero m] (M : Mechanism (VectorSignRecord d) Y n)
    (j : Fin m) (f : (GaussianTypeContext d m n × Y) × E d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f ((z.1.1.1,z.2),z.1.1.2 j) ∂(typeInputLaw ⊗ₘ typeRefreshKernel M j)) =
      ∫⁻ w, f w ∂((typeReleaseMarginal M).prod (stdGaussian (E d))) := by
  let g : TypeInput d m n × Y → (GaussianTypeContext d m n × Y) × E d :=
    fun z => ((z.1.1.1,z.2),z.1.1.2 j)
  have hg : Measurable g := by
    dsimp [g]
    apply Measurable.prodMk (by fun_prop)
    exact (measurable_pi_apply j).comp (by fun_prop)
  change (∫⁻ z, (f ∘ g) z ∂(typeInputLaw ⊗ₘ typeRefreshKernel M j)) = _
  rw [Measure.lintegral_compProd (hf.comp hg),
    typeInputLaw_lintegral _ (hf.comp hg).lintegral_kernel_prod_right',
    lintegral_prod_symm _ hf.aemeasurable]
  change (∫⁻ b, ∫⁻ H, ∫⁻ S, ∫⁻ y, f ((b,y),H j) ∂typeRefreshKernel M j ((b,H),S)
    ∂typeRowKernel (b,H) ∂iidLaw (stdGaussian (E d)) m ∂typeContextLaw) = _
  simp_rw [typeRefreshLatent_lintegral M j _ f hf]
  let F (w : GaussianTypeContext d m n × E d) :=
    ∫⁻ H, ∫⁻ S, ∫⁻ y, f ((w.1,y),w.2) ∂M.kernel S ∂typeRowKernel (w.1,H)
      ∂iidLaw (stdGaussian (E d)) m
  have hF : Measurable F := by
    let K : Kernel (((GaussianTypeContext d m n × E d) × Dataset (E d) m) ×
        Dataset (VectorSignRecord d) n) Y := M.kernel.comap Prod.snd measurable_snd
    let L : Kernel ((GaussianTypeContext d m n × E d) × Dataset (E d) m)
        (Dataset (VectorSignRecord d) n) := typeRowKernel.comap (fun w => (w.1.1,w.2)) (by fun_prop)
    let C := Kernel.const (GaussianTypeContext d m n × E d) (iidLaw (stdGaussian (E d)) m)
    have h : Measurable (fun w : (((GaussianTypeContext d m n × E d) × Dataset (E d) m) ×
        Dataset (VectorSignRecord d) n) × Y => f ((w.1.1.1.1,w.2),w.1.1.1.2)) :=
      hf.comp (by fun_prop)
    have hS := (h.lintegral_kernel_prod_right' (κ := K)).lintegral_kernel_prod_right' (κ := L)
    exact Measurable.lintegral_kernel_prod_right' (κ := C) hS
  change (∫⁻ b, ∫⁻ z, F (b,z) ∂stdGaussian (E d) ∂typeContextLaw) = _
  rw [lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr
  intro z
  exact (typeReleaseMarginal_lintegral M (fun q => f (q,z)) (hf.comp (by fun_prop))).symm

private theorem typeGroupWeight_measurable (f : Dataset (Fin m) n → ℝ≥0∞) :
    Measurable (fun x : TypeInput d m n => f x.1.1.2) :=
  (measurable_of_finite f).comp (by fun_prop)

private theorem typeInputLaw_labels [NeZero m] (f : Dataset (Fin m) n → ℝ≥0∞) :
    (∫⁻ x : TypeInput d m n, f x.1.1.2 ∂typeInputLaw) =
      ∫⁻ g, f g ∂replicatedLabelLaw m n := by
  rw [typeInputLaw_lintegral _ (typeGroupWeight_measurable f)]
  simp only [lintegral_const, measure_univ, mul_one]
  letI : IsProbabilityMeasure ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)) :=
    (Measure.isProbabilityMeasure_map_iff (euclideanCoordinateEquiv d).measurable.aemeasurable).mpr inferInstance
  exact (measurePreserving_snd (μ := (vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d))
    (ν := replicatedLabelLaw m n)).lintegral_comp (measurable_of_finite f)

private theorem typeGaussianHinge_lintegral (T : ℝ) (v : E d) (hv : v ≠ 0) :
    (∫⁻ z : E d, ENNReal.ofReal (standardNormalHingeStein T (⟪v,z⟫ / ‖v‖))
      ∂stdGaussian (E d)) = gaussianReal 0 1 (Set.Ioi T) := by
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he (z : E d) : ⟪v,z⟫ / ‖v‖ = ⟪u,z⟫ := by
    rw [show u = _ from rfl, real_inner_smul_left, div_eq_mul_inv, mul_comm]
  simp_rw [he]
  let f := fun z : E d => standardNormalHingeStein T ⟪u,z⟫
  have hf : Measurable f := (continuous_standardNormalHingeStein T).measurable.comp
    (measurable_const.inner measurable_id)
  have hI : Integrable f (stdGaussian (E d)) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by
      exact (abs_of_nonneg (standardNormalHingeStein_bounds T ⟪u,z⟫).1).trans_le
        (standardNormalHingeStein_bounds T ⟪u,z⟫).2)
  change (∫⁻ z, ENNReal.ofReal (f z) ∂stdGaussian (E d)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun z => (standardNormalHingeStein_bounds T ⟪u,z⟫).1),
    show (∫ z, f z ∂stdGaussian (E d)) = _ from stdGaussian_hingeStein_integral T u hu,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

set_option maxHeartbeats 1100000 in
/-- Typed group replacement gives the weighted Gaussian-tail comparison for
the actual two-level experiment, with its exact binomial group-size moments. -/
theorem vectorGaussianTypeHinge_groupRefresh_le [NeZero m] [MeasurableSpace.CountablyGenerated Y]
    (M : Mechanism (VectorSignRecord d) Y n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (T : ℝ) (U : E d × Y → E d) (hU : Measurable U) (j : Fin m) :
    let P := vectorGaussianSignExperimentLaw (m := m) M
    let r := ∫⁻ q, ENNReal.ofReal ‖vectorGaussianTypeDirection U q‖ ^ (2 : ℕ) ∂P
    let S := ∫⁻ g, ((datasetCounts g j : ℝ≥0∞) * approxDPFactor ε ^ datasetCounts g j) ^ (2 : ℕ)
      ∂replicatedLabelLaw m n
    let B := ∫⁻ g, (datasetCounts g j : ℝ≥0∞) ^ (2 : ℕ) *
      recordContractionDefect ε δ 1 (datasetCounts g j) ∂replicatedLabelLaw m n
    (∫⁻ q, (datasetCounts q.1.2 j : ℝ≥0∞) * ENNReal.ofReal (vectorGaussianTypeHingeWeight T U j q) *
      ENNReal.ofReal ‖vectorGaussianTypeDirection U q‖ ∂P) ≤
      gaussianReal 0 1 (Set.Ioi T) * S ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
        B ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
  dsimp only
  let μ : Measure (TypeInput d m n) := typeInputLaw
  let K := typeActualKernel (m := m) M
  let L := typeRefreshKernel M j
  let c (g : Dataset (Fin m) n) : ℝ≥0∞ := approxDPFactor ε ^ datasetCounts g j
  let a (x : TypeInput d m n) := c x.1.1.2
  let b (x : TypeInput d m n) := recordContractionDefect ε δ 1 (datasetCounts x.1.1.2 j)
  let N (g : Dataset (Fin m) n) : ℝ≥0∞ := datasetCounts g j
  let g (x : TypeInput d m n) := N x.1.1.2
  let π := typeReleaseMarginal (m := m) M
  let v (q : GaussianTypeContext d m n × Y) := U (q.1.1,q.2)
  let V (q : GaussianTypeContext d m n × Y) := ENNReal.ofReal ‖v q‖
  let V' (q : TypeInput d m n × Y) := V (q.1.1.1,q.2)
  let w (q : (GaussianTypeContext d m n × Y) × E d) :=
    ENNReal.ofReal (standardNormalHingeStein T (⟪v q.1,q.2⟫ / ‖v q.1‖))
  let w' (q : TypeInput d m n × Y) := w ((q.1.1.1,q.2),q.1.1.2 j)
  let A (q : GaussianTypeContext d m n × Y) := c q.1.2 * N q.1.2
  have hA : Measurable A := by
    exact (measurable_of_finite (fun g => c g * N g)).comp (by fun_prop)
  have hV : Measurable V := (hU.comp (by fun_prop)).norm.ennreal_ofReal
  have hV' : Measurable V' := hV.comp (by fun_prop)
  have hv : Measurable v := hU.comp (by fun_prop)
  have hw : Measurable w :=
    ((continuous_standardNormalHingeStein T).measurable.comp
      (((hv.comp measurable_fst).inner measurable_snd).div (hv.comp measurable_fst).norm)).ennreal_ofReal
  have hw' : Measurable w' := by
    apply hw.comp
    apply Measurable.prodMk (by fun_prop)
    exact (measurable_pi_apply j).comp (by fun_prop)
  have hw₁ (q : TypeInput d m n × Y) : w' q ≤ 1 := by
    unfold w' w
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (standardNormalHingeStein_bounds _ _).2
  have ha : Measurable a := typeGroupWeight_measurable c
  have hg : Measurable g := typeGroupWeight_measurable N
  have hat (x : TypeInput d m n) : a x ≠ ⊤ :=
    ENNReal.pow_ne_top (by simp [approxDPFactor])
  have hDP := typeRefresh_groupPrivacy M hM hε hδ j
  have hC := lintegral_compProd_weighted_le_of_conditionalDefect K L a b ha hat hDP μ g hg w' V'
    hw' hw₁ hV'
  have hrisk : (∫⁻ q, V' q ^ (2 : ℕ) ∂(μ ⊗ₘ K)) =
      ∫⁻ q, ENNReal.ofReal ‖vectorGaussianTypeDirection U q‖ ^ (2 : ℕ)
        ∂vectorGaussianSignExperimentLaw (m := m) M :=
    (typeActual_lintegral M _ (hV'.pow_const 2)).symm
  have hdefect : (∫⁻ x, g x ^ 2 * b x ∂μ) =
      ∫⁻ S, (datasetCounts S j : ℝ≥0∞) ^ (2 : ℕ) *
        recordContractionDefect ε δ 1 (datasetCounts S j) ∂replicatedLabelLaw m n :=
    typeInputLaw_labels (fun g => N g ^ 2 * recordContractionDefect ε δ 1 (datasetCounts g j))
  have h1 : (∫⁻ q, g q.1 * w' q * V' q ∂(μ ⊗ₘ K)) =
      ∫⁻ q, (datasetCounts q.1.2 j : ℝ≥0∞) * ENNReal.ofReal (vectorGaussianTypeHingeWeight T U j q) *
        ENNReal.ofReal ‖vectorGaussianTypeDirection U q‖ ∂vectorGaussianSignExperimentLaw (m := m) M :=
    (typeActual_lintegral M _ (((hg.comp measurable_fst).mul hw').mul hV')).symm
  let t := gaussianReal 0 1 (Set.Ioi T)
  have hrefresh : (∫⁻ q, a q.1 * (g q.1 * w' q * V' q) ∂(μ ⊗ₘ L)) =
      t * ∫⁻ q, A q * V q ∂π := by
    let f (q : (GaussianTypeContext d m n × Y) × E d) := (A q.1 * V q.1) * w q
    have hf : Measurable f := ((hA.mul hV).comp measurable_fst).mul hw
    have he : (fun q : TypeInput d m n × Y => a q.1 * (g q.1 * w' q * V' q)) =
        fun q => f ((q.1.1.1,q.2),q.1.1.2 j) := by
      funext q
      dsimp [a,g,f,A,V',w']
      ac_rfl
    rw [he, typeRefresh_joint_lintegral M j f hf, lintegral_prod _ hf.aemeasurable, ← lintegral_const_mul _ (hA.fun_mul hV)]
    apply lintegral_congr
    intro q
    have hwq : Measurable (fun z => w (q,z)) := hw.comp measurable_prodMk_left
    change (∫⁻ z, (A q * V q) * w (q,z) ∂stdGaussian (E d)) = t * (A q * V q)
    rw [lintegral_const_mul _ hwq]
    by_cases hz : v q = 0
    · simp [V, hz]
    · rw [show (∫⁻ z, w (q,z) ∂stdGaussian (E d)) = t from typeGaussianHinge_lintegral T (v q) hz,
        mul_comm]
  have hSq : (∫⁻ q, A q ^ (2 : ℕ) ∂π) =
      ∫⁻ g, ((datasetCounts g j : ℝ≥0∞) * approxDPFactor ε ^ datasetCounts g j) ^ (2 : ℕ)
        ∂replicatedLabelLaw m n := by
    rw [typeReleaseMarginal_lintegral M _ (hA.pow_const 2)]
    let p (g : Dataset (Fin m) n) := (c g * N g) ^ (2 : ℕ)
    have hL := typeInputLaw_labels (d := d) p
    rw [typeInputLaw_lintegral _ (typeGroupWeight_measurable p)] at hL
    change (∫⁻ b, ∫⁻ H, ∫⁻ S, ∫⁻ _y, p b.2 ∂M.kernel S ∂typeRowKernel (b,H)
      ∂iidLaw (stdGaussian (E d)) m ∂typeContextLaw) = _
    simpa [p, c, N, mul_comm] using hL
  have hVq : (∫⁻ q, V q ^ (2 : ℕ) ∂π) = ∫⁻ q, V' q ^ (2 : ℕ) ∂(μ ⊗ₘ K) := by
    exact lintegral_map (hV.pow_const 2) (by fun_prop)
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq π Real.HolderConjugate.two_two
    hA.aemeasurable hV.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hCS
  rw [h1, hrefresh, hdefect, hrisk] at hC
  rw [hSq, hVq, hrisk] at hCS
  apply hC.trans
  refine add_le_add ?_ le_rfl
  simpa only [mul_assoc] using mul_le_mul_right hCS t

private theorem typeGroupMoment_le [NeZero m] (j : Fin m) {ε : ℝ}
    (hε : 0 < ε) (ha₂ : Real.exp ε - 1 ≤ 2) (hmean : 1 ≤ (n : ℝ) / m) :
    let C := 10 * ((n : ℝ) / m) * Real.exp (10 * ((n : ℝ) * (Real.exp ε - 1) / m))
    (∫⁻ g : Dataset (Fin m) n, ((datasetCounts g j : ℝ≥0∞) *
      approxDPFactor ε ^ datasetCounts g j) ^ (2 : ℕ) ∂replicatedLabelLaw m n) ≤ ENNReal.ofReal (C ^ 2) := by
  dsimp only
  let a := Real.exp ε - 1
  let mean : ℝ := (n : ℝ) / m
  let z := Real.exp (2 * ε)
  let f (g : Dataset (Fin m) n) : ℝ := (datasetCounts g j : ℝ)^2 *
    Real.exp ((datasetCounts g j : ℝ) * (2 * ε))
  have he (g : Dataset (Fin m) n) :
      ((datasetCounts g j : ℝ≥0∞) * approxDPFactor ε ^ datasetCounts g j) ^ (2 : ℕ) =
        ENNReal.ofReal (f g) := by
    let k := datasetCounts g j
    change (((k : ℝ≥0∞) * approxDPFactor ε ^ k) ^ (2 : ℕ)) = _
    rw [approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_nonneg ε), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg k), ← ENNReal.ofReal_pow (by positivity),
      show f g = _ from rfl, mul_pow, ← Real.exp_nat_mul]
    congr 2
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Filter.Eventually.of_forall (fun g => by dsimp [f]; positivity))]
  apply ENNReal.ofReal_le_ofReal
  have hM := replicatedSample_labelCount_weightedSecondMoment_le (n := n) j (ε := 2 * ε) (by positivity)
  rw [← div_eq_mul_inv] at hM
  refine hM.trans ?_
  change (mean * z + (mean * z)^2) * Real.exp (mean * (z - 1)) ≤
    (10 * mean * Real.exp (10 * ((n : ℝ) * a / m))) ^ 2
  have ha : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hmean₀ : 0 ≤ mean := le_trans zero_le_one hmean
  have hz₀ : 0 ≤ z := Real.exp_nonneg _
  have hz : z = (1 + a)^2 := by
    unfold z a
    rw [show 2 * ε = ε + ε by ring, Real.exp_add]
    ring
  have hz9 : z ≤ 9 := by
    have h := mul_nonneg (show 0 ≤ a + 4 by positivity) (sub_nonneg.mpr ha₂)
    nlinarith only [hz, h, ha₂]
  have hza : z - 1 ≤ 4 * a := by
    have h := mul_nonneg ha.le (sub_nonneg.mpr ha₂)
    nlinarith only [hz, h]
  have hmeanz : mean * z ≤ 9 * mean := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hz9 hmean₀
  have hlin : mean * z ≤ 9 * mean^2 := by
    refine hmeanz.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    nlinarith only [mul_nonneg hmean₀ (sub_nonneg.mpr hmean)]
  have hquad := pow_le_pow_left₀ (mul_nonneg hmean₀ hz₀) hmeanz 2
  have hcoeff : mean * z + (mean * z)^2 ≤ 100 * mean^2 := by
    nlinarith only [hlin, hquad, sq_nonneg mean]
  have hExp : Real.exp (mean * (z - 1)) ≤ Real.exp (20 * ((n : ℝ) * a / m)) := by
    apply Real.exp_le_exp.mpr
    have hh : (n : ℝ) * a / m = mean * a := by dsimp [mean]; ring
    rw [hh]
    nlinarith only [mul_le_mul_of_nonneg_left hza hmean₀, mul_nonneg hmean₀ ha.le]
  calc
    _ ≤ (100 * mean^2) * Real.exp (20 * ((n : ℝ) * a / m)) :=
      mul_le_mul hcoeff hExp (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      have he : 20 * ((n : ℝ) * a / m) = 10 * ((n : ℝ) * a / m) + 10 * ((n : ℝ) * a / m) := by ring
      rw [he, Real.exp_add]
      ring

private theorem typeGroupDefect_le (k : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    recordContractionDefect ε δ 1 k ≤
      ENNReal.ofReal (δ / (Real.exp ε - 1)) * (approxDPFactor ε ^ k) ^ (2 : ℕ) := by
  let q := δ / (Real.exp ε - 1)
  have hq : 0 ≤ q := div_nonneg hδ (sub_nonneg.mpr (Real.one_le_exp hε.le))
  rw [recordContractionDefect_eq_quotient _ hε hδ zero_le_one, mul_one,
    show 1 + (Real.exp ε - 1) = Real.exp ε by ring, approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hq]
  apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hq)
  let x := Real.exp ε ^ k
  have hx : 1 ≤ x := one_le_pow₀ (Real.one_le_exp hε.le)
  change x - 1 ≤ x ^ 2
  nlinarith only [hx, sq_nonneg (x - 1)]

set_option maxHeartbeats 1100000 in
/-- The group term in the two-level score inequality, with one
universal numerical constant uniformly over the actual Gaussian sign experiment. -/
theorem vectorGaussianTypeHinge_groupRefresh_real_le [NeZero m] [MeasurableSpace.CountablyGenerated Y]
    (M : Mechanism (VectorSignRecord d) Y n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 < ε) (ha₂ : Real.exp ε - 1 ≤ 2) (hδ : 0 ≤ δ) (hmean : 1 ≤ (n : ℝ) / m)
    (T : ℝ) (U : E d × Y → E d) (hU : Measurable U) (j : Fin m) {r : ℝ} (hr : 0 ≤ r)
    (hrisk : (∫⁻ q, ENNReal.ofReal ‖vectorGaussianTypeDirection U q‖ ^ (2 : ℕ)
      ∂vectorGaussianSignExperimentLaw (m := m) M) ≤ ENNReal.ofReal r) :
    (∫ q, (datasetCounts q.1.2 j : ℝ) * vectorGaussianTypeHingeWeight T U j q *
      ‖vectorGaussianTypeDirection U q‖ ∂vectorGaussianSignExperimentLaw (m := m) M) ≤
        10 * ((n : ℝ) / m) * Real.exp (10 * ((n : ℝ) * (Real.exp ε - 1) / m)) *
          ((gaussianReal 0 1).real (Set.Ioi T) + Real.sqrt (δ / (Real.exp ε - 1))) * Real.sqrt r := by
  let P := vectorGaussianSignExperimentLaw (m := m) M
  let C := 10 * ((n : ℝ) / m) * Real.exp (10 * ((n : ℝ) * (Real.exp ε - 1) / m))
  let q := δ / (Real.exp ε - 1)
  let t := (gaussianReal 0 1).real (Set.Ioi T)
  let G (x : Dataset (Fin m) n) : ℝ≥0∞ := datasetCounts x j
  let c (x : Dataset (Fin m) n) : ℝ≥0∞ := approxDPFactor ε ^ datasetCounts x j
  let b (x : Dataset (Fin m) n) := recordContractionDefect ε δ 1 (datasetCounts x j)
  let f (x : VectorGaussianSignOutcome d m n Y) : ℝ :=
    (datasetCounts x.1.2 j : ℝ) * vectorGaussianTypeHingeWeight T U j x *
      ‖vectorGaussianTypeDirection U x‖
  have hf : Measurable f := by
    have hG : Measurable (fun x : VectorGaussianSignOutcome d m n Y => (datasetCounts x.1.2 j : ℝ)) :=
      (measurable_of_finite (fun x : Dataset (Fin m) n => (datasetCounts x j : ℝ))).comp (by fun_prop)
    exact (hG.mul (vectorGaussianTypeHingeWeight_measurable T U hU j)).mul
      (vectorGaussianTypeDirection_measurable U hU).norm
  have hf₀ (x : VectorGaussianSignOutcome d m n Y) : 0 ≤ f x := by
    have hw := (standardNormalHingeStein_bounds T (vectorGaussianTypeProjection U j x)).1
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hw) (norm_nonneg _)
  have hq : 0 ≤ q := div_nonneg hδ (sub_nonneg.mpr (Real.one_le_exp hε.le))
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  have ht' : gaussianReal 0 1 (Set.Ioi T) = ENNReal.ofReal t :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hS : (∫⁻ x, (G x * c x)^2 ∂replicatedLabelLaw m n) ≤ ENNReal.ofReal (C^2) :=
    typeGroupMoment_le j hε ha₂ hmean
  have hB : (∫⁻ x, G x ^ 2 * b x ∂replicatedLabelLaw m n) ≤ ENNReal.ofReal (q * C^2) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal q * (G x * c x)^2 ∂replicatedLabelLaw m n := by
        apply lintegral_mono
        intro x
        change G x ^ 2 * b x ≤ ENNReal.ofReal q * (G x * c x)^2
        rw [mul_pow, mul_left_comm (ENNReal.ofReal q)]
        exact mul_le_mul_right (typeGroupDefect_le _ hε hδ) _
      _ ≤ _ := by
        rw [lintegral_const_mul _ (measurable_of_finite _), ENNReal.ofReal_mul hq]
        exact mul_le_mul_right hS _
  have hsqrt (u : ℝ) (hu : 0 ≤ u) :
      ENNReal.ofReal u ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt u) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hu (by norm_num)]
  have hin := vectorGaussianTypeHinge_groupRefresh_le M hM hε.le hδ T U hU j
  dsimp only at hin
  have he (x : VectorGaussianSignOutcome d m n Y) :
      ENNReal.ofReal (f x) = G x.1.2 * ENNReal.ofReal (vectorGaussianTypeHingeWeight T U j x) *
        ENNReal.ofReal ‖vectorGaussianTypeDirection U x‖ := by
    have hw : 0 ≤ vectorGaussianTypeHingeWeight T U j x := (standardNormalHingeStein_bounds _ _).1
    dsimp only [f]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hs := ENNReal.rpow_le_rpow hS hhalf
  have hb := ENNReal.rpow_le_rpow hB hhalf
  have hR := ENNReal.rpow_le_rpow hrisk hhalf
  rw [hsqrt _ (sq_nonneg C), Real.sqrt_sq hC] at hs
  rw [hsqrt _ (by positivity), Real.sqrt_mul hq, Real.sqrt_sq hC] at hb
  rw [hsqrt _ hr] at hR
  change (∫ x, f x ∂P) ≤ C * (t + Real.sqrt q) * Real.sqrt r
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf₀) hf.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  simp_rw [he]
  refine hin.trans ?_
  rw [ht']
  calc
    _ ≤ ENNReal.ofReal t * ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt r) +
        ENNReal.ofReal (Real.sqrt q * C) * ENNReal.ofReal (Real.sqrt r) :=
      add_le_add (mul_le_mul' (mul_le_mul_right hs _) hR) (mul_le_mul' hb hR)
    _ = _ := by
      rw [← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_mul (mul_nonneg ht hC),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end FormalDP
