import FormalDP.Papers.FiniteSample.VectorTypeScore

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace FormalDP

variable {d m n : ℕ}

/-- Prior-weighted error in the Gaussian type experiment. Outside the prior cube,
the positive part extends the weight by zero. -/
def vectorGaussianTypeWeightedError (x : E d × E d) : E d :=
  WithLp.toLp 2 (fun k => max 0 (1 / 4 - x.1 k ^ 2) *
    (x.2 k - vectorGaussianTypeCenterMean x.1 k))

theorem vectorGaussianTypeWeightedError_measurable :
    Measurable (vectorGaussianTypeWeightedError (d := d)) := by
  unfold vectorGaussianTypeWeightedError
  apply (euclideanCoordinateEquiv d).measurable.comp
  apply Measurable.of_eval
  intro j
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hθ : Measurable (fun x : E d × E d => x.1 j) := hproj.comp measurable_fst
  have hy : Measurable (fun x : E d × E d => x.2 j) := hproj.comp measurable_snd
  have hb : Measurable (fun x : E d × E d => vectorGaussianTypeCenterMean x.1 j) :=
    hproj.comp (vectorGaussianTypeCenterMean_measurable.comp measurable_fst)
  exact (measurable_const.max (measurable_const.sub (hθ.pow_const _))).mul (hy.sub hb)

/-- The prior weighting contracts Euclidean squared error. -/
theorem vectorGaussianTypeWeightedError_norm_sq_le (θ y : E d) :
    ‖vectorGaussianTypeWeightedError (θ, y)‖ ^ 2 ≤ ‖y - vectorGaussianTypeCenterMean θ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro k _
  let w := max 0 (1 / 4 - θ k ^ 2)
  change (w * (y k - vectorGaussianTypeCenterMean θ k)) ^ 2 ≤ _
  have hw₀ : 0 ≤ w := le_max_left _ _
  have hw₁ : w ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg (θ k)])
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hw₀ hw₁) (sq_nonneg _)).trans_eq (one_mul _)

/-- The Gaussian-smoothed population mean lies in the sign cube. -/
theorem vectorGaussianTypeCenterMean_abs_le (θ : E d) (k : Fin d) :
    |vectorGaussianTypeCenterMean θ k| ≤ 1 := by
  rw [vectorGaussianTypeCenterMean_apply]
  unfold standardNormalTanhMean
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (Eventually.of_forall fun z =>
        (show ‖Real.tanh (θ k + z)‖ ≤ 1 by
          rw [Real.norm_eq_abs]
          exact (Real.abs_tanh_lt_one _).le))

private theorem vectorGaussianTypeCenterMean_norm_le (θ : E d) :
    ‖vectorGaussianTypeCenterMean θ‖ ≤ Real.sqrt d := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      exact (sq_le_one_iff_abs_le_one _).mpr (vectorGaussianTypeCenterMean_abs_le θ k)
    _ = d := by simp

theorem vectorGaussianTypeWeightedError_norm_le (θ y : E d) :
    ‖vectorGaussianTypeWeightedError (θ, y)‖ ≤ ‖y‖ + Real.sqrt d :=
  ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (vectorGaussianTypeWeightedError_norm_sq_le θ y)).trans <|
      (norm_sub_le _ _).trans <| add_le_add_right (vectorGaussianTypeCenterMean_norm_le θ) _

private def flattenGaussianTypes (H : Dataset (E d) m) : E (m * d) :=
  euclideanCoordinateEquiv _ (fun i =>
    H (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

private theorem flattenGaussianTypes_apply (H : Dataset (E d) m) (j : Fin m) (k : Fin d) :
    flattenGaussianTypes H (finProdFinEquiv (j,k)) = H j k := by
  change H (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2 = _
  rw [Equiv.symm_apply_apply]

private theorem flattenGaussianTypes_measurePreserving :
    MeasurePreserving (flattenGaussianTypes (d := d) (m := m)) (iidLaw (stdGaussian (E d)) m)
      (stdGaussian (E (m * d))) := by
  let ν := gaussianReal 0 1
  let ρ (p : ℕ) : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => ν)
  have hρ (p : ℕ) : MeasurePreserving (euclideanCoordinateEquiv p) (ρ p)
      (stdGaussian (E p)) := by
    refine ⟨(euclideanCoordinateEquiv p).measurable, ?_⟩
    rw [stdGaussian_eq_coordinateGaussian]
    rfl
  have hrows : MeasurePreserving
      (fun H : Dataset (E d) m => fun j => (euclideanCoordinateEquiv d).symm (H j))
      (iidLaw (stdGaussian (E d)) m) (Measure.pi (fun _ : Fin m => ρ d)) :=
    measurePreserving_pi _ _ (fun _ => (hρ d).symm)
  let u := (MeasurableEquiv.curry (Fin m) (Fin d) ℝ).symm
  have huncurry : MeasurePreserving u (Measure.pi (fun _ : Fin m => ρ d))
      (Measure.pi (fun _ : Fin m × Fin d => ν)) := by
    refine ⟨u.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [u.map_apply, Fintype.prod_prod_type]
    have he : u ⁻¹' Set.pi univ s = Set.pi univ (fun j => Set.pi univ (fun k => s (j,k))) := by
      ext H
      simp [u, MeasurableEquiv.coe_curry_symm, Set.mem_pi, Function.uncurry, Prod.forall]
    rw [he, Measure.pi_pi]
    simp_rw [ρ, Measure.pi_pi]
  have hflat := (hρ (m * d)).comp <|
    (measurePreserving_piCongrLeft (α := fun _ : Fin (m * d) => ℝ)
      (fun _ => ν) finProdFinEquiv).comp (huncurry.comp hrows)
  convert hflat using 1
  funext H
  apply PiLp.ext
  intro i
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [flattenGaussianTypes_apply]
  change H j k = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv)
    (u (fun l => (euclideanCoordinateEquiv d).symm (H l))) (finProdFinEquiv (j,k))
  have he := Equiv.piCongrLeft_apply_apply (fun _ : Fin (m * d) => ℝ)
    (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d))
    (u (fun l => (euclideanCoordinateEquiv d).symm (H l))) (j,k)
  exact he.symm

private def flatColumnMask (k : Fin d) : E (m * d) :=
  WithLp.toLp 2 (fun i => if (finProdFinEquiv.symm i).2 = k then 1 else 0)

private theorem flatColumnMask_apply (k l : Fin d) (j : Fin m) :
    (flatColumnMask (m := m) k) (finProdFinEquiv (j,l)) = if l = k then 1 else 0 := by
  change (if (finProdFinEquiv.symm (finProdFinEquiv (j,l))).2 = k then 1 else 0) = _
  rw [Equiv.symm_apply_apply]

private def flatTypeCenter (θ : E d) : E (m * d) :=
  WithLp.toLp 2 (fun i => θ (finProdFinEquiv.symm i).2)

private theorem flatTypeCenter_apply (θ : E d) (j : Fin m) (l : Fin d) :
    (flatTypeCenter (m := m) θ) (finProdFinEquiv (j,l)) = θ l := by
  change θ (finProdFinEquiv.symm (finProdFinEquiv (j,l))).2 = _
  rw [Equiv.symm_apply_apply]

private theorem flattenGaussianTypes_inner_mask (H : Dataset (E d) m) (k : Fin d) :
    ⟪flattenGaussianTypes H, flatColumnMask k⟫ = ∑ j, H j k := by
  rw [PiLp.inner_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [RCLike.inner_apply, flattenGaussianTypes_apply, flatColumnMask_apply,
    ite_mul]

private abbrev GaussianTypeSigns (d n : ℕ) := Fin n × Fin d → Bool

private def gaussianTypeOutputReadout {Y : Type*} [MeasurableSpace Y]
    (K : Kernel (GaussianTypeSigns d n) Y) (a : Y → ℝ)
    (b : GaussianTypeContext d m n) (H : Dataset (E d) m) : ℝ :=
  ∫ y, a y ∂(K ∘ₖ gaussianTypeSignKernel (gaussianTypeCenter b) Prod.snd (gaussianTypeLabel b)) H

private theorem gaussianTypeOutputReadout_integral {Y : Type*} [MeasurableSpace Y]
    (ν : Measure (GaussianTypeContext d m n)) [IsProbabilityMeasure ν]
    (K : Kernel (GaussianTypeSigns d n) Y) [IsMarkovKernel K]
    (a : Y → ℝ) (ha : Measurable a) {C : ℝ} (hC : ∀ y, ‖a y‖ ≤ C)
    (B : GaussianTypeContext d m n → ℝ) (hB : Measurable B)
    {C' : ℝ} (hC' : ∀ b, ‖B b‖ ≤ C')
    (W : GaussianTypeContext d m n × Dataset (E d) m → ℝ) (hW : Measurable W)
    (D : Dataset (E d) m → ℝ) (hD : Integrable D (iidLaw (stdGaussian (E d)) m))
    (hWD : ∀ b H, ‖W (b,H)‖ ≤ D H) :
    let P := ν ⊗ₘ gaussianTypeSignFamily gaussianTypeCenter Prod.snd gaussianTypeLabel
      vectorTypeParameter_measurable K
    let F := fun q : GaussianTypeContext d m n × ((Dataset (E d) m × GaussianTypeSigns d n) × Y) =>
      W (q.1,q.2.1.1) * (a q.2.2 - B q.1)
    Integrable F P ∧
    Integrable (fun b => ∫ H, W (b,H) * (gaussianTypeOutputReadout K a b H - B b)
      ∂iidLaw (stdGaussian (E d)) m) ν ∧
    (∫ q, F q ∂P) = ∫ b, ∫ H, W (b,H) * (gaussianTypeOutputReadout K a b H - B b)
      ∂iidLaw (stdGaussian (E d)) m ∂ν := by
  dsimp only
  let γ := iidLaw (stdGaussian (E d)) m
  let A := gaussianTypeSignFamily (m := m) gaussianTypeCenter Prod.snd gaussianTypeLabel
    vectorTypeParameter_measurable K
  let P := ν ⊗ₘ A
  let T := GaussianTypeContext d m n × ((Dataset (E d) m × GaussianTypeSigns d n) × Y)
  let H (q : T) := q.2.1.1
  let F (q : T) := W (q.1,H q) * (a q.2.2 - B q.1)
  have hH : Measurable H := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hFm : Measurable F :=
    (hW.comp (measurable_fst.prodMk hH)).mul
      ((ha.comp (measurable_snd.comp measurable_snd)).sub (hB.comp measurable_fst))
  let R (b : GaussianTypeContext d m n) :=
    gaussianTypeSignKernel (gaussianTypeCenter b) Prod.snd (gaussianTypeLabel b)
  let K' : Kernel (Dataset (E d) m × GaussianTypeSigns d n) Y := K.comap Prod.snd measurable_snd
  have hA (b : GaussianTypeContext d m n) : A b = (γ ⊗ₘ R b) ⊗ₘ K' :=
    gaussianTypeSignFamily_apply gaussianTypeCenter Prod.snd gaussianTypeLabel
      vectorTypeParameter_measurable K b
  have hHcond (b : GaussianTypeContext d m n) :
      MeasurePreserving (fun z : (Dataset (E d) m × GaussianTypeSigns d n) × Y => z.1.1)
        (A b) γ := by
    refine ⟨measurable_fst.comp measurable_fst, ?_⟩
    change (A b).map (Prod.fst ∘ Prod.fst) = γ
    rw [hA, ← Measure.map_map measurable_fst measurable_fst]
    change (((γ ⊗ₘ R b) ⊗ₘ K').fst).fst = γ
    simp [Measure.fst_compProd]
  have hHglob : MeasurePreserving H P γ := by
    refine ⟨hH, ?_⟩
    ext U hU
    rw [Measure.map_apply hH hU, Measure.compProd_apply (hU.preimage hH)]
    change (∫⁻ b, (A b) ((fun z : (Dataset (E d) m × GaussianTypeSigns d n) × Y => z.1.1)
      ⁻¹' U) ∂ν) = γ U
    have he (b : GaussianTypeContext d m n) :
        (A b) ((fun z : (Dataset (E d) m × GaussianTypeSigns d n) × Y => z.1.1) ⁻¹' U) =
          γ U := by
      rw [← Measure.map_apply (hHcond b).measurable hU, (hHcond b).map_eq]
    simp [he]
  have hdom (q : T) : ‖F q‖ ≤ (C + C') * D (H q) := by
    change ‖W (q.1,H q) * (a q.2.2 - B q.1)‖ ≤ _
    rw [norm_mul, mul_comm (C + C')]
    exact mul_le_mul (hWD _ _) ((norm_sub_le _ _).trans (add_le_add (hC _) (hC' _)))
      (norm_nonneg _) ((norm_nonneg (W (q.1,H q))).trans (hWD q.1 (H q)))
  have hFi : Integrable F P :=
    (hHglob.integrable_comp_of_integrable (hD.const_mul (C + C'))).mono'
      hFm.aestronglyMeasurable (Eventually.of_forall hdom)
  have hcond (b : GaussianTypeContext d m n) :
      (∫ z, F (b,z) ∂A b) = ∫ H, W (b,H) * (gaussianTypeOutputReadout K a b H - B b) ∂γ := by
    have hI : Integrable (fun z => F (b,z)) (A b) :=
      ((hHcond b).integrable_comp_of_integrable (hD.const_mul (C + C'))).mono'
        (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => hdom (b,z))
    rw [hA] at hI ⊢
    rw [Measure.integral_compProd hI]
    have hg : Integrable (fun z : Dataset (E d) m × GaussianTypeSigns d n =>
        ∫ y, F (b,(z,y)) ∂K' z) (γ ⊗ₘ R b) := by
      have hcomp : ((Kernel.const Unit (γ ⊗ₘ R b) ⊗ₖ
          K'.comap (fun z : Unit × (Dataset (E d) m × GaussianTypeSigns d n) => z.2)
            measurable_snd) ()) = (γ ⊗ₘ R b) ⊗ₘ K' := by
        rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.const_apply]
        rfl
      have hf' : Integrable (fun z => F (b,z))
          ((Kernel.const Unit (γ ⊗ₘ R b) ⊗ₖ
            K'.comap (fun z : Unit × (Dataset (E d) m × GaussianTypeSigns d n) => z.2)
              measurable_snd) ()) := by rwa [hcomp]
      exact hf'.integral_compProd
    rw [Measure.integral_compProd hg]
    apply integral_congr_ae
    exact Eventually.of_forall fun H => by
      have he (c : GaussianTypeSigns d n) :
          (∫ y, F (b,((H,c),y)) ∂K c) = W (b,H) * ((∫ y, a y ∂K c) - B b) := by
        change (∫ y, W (b,H) * (a y - B b) ∂K c) = _
        rw [integral_const_mul, integral_sub
          (Integrable.of_bound ha.aestronglyMeasurable C (Eventually.of_forall hC))
          (integrable_const _)]
        simp
      have hmeas : Measurable (fun c : GaussianTypeSigns d n => ∫ y, a y ∂K c) :=
        (ha.stronglyMeasurable.integral_kernel (κ := K)).measurable
      have hI'' : Integrable (fun c : GaussianTypeSigns d n => ∫ y, a y ∂K c) (R b H) :=
        Integrable.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall fun c => by
          simpa only [probReal_univ, mul_one] using
            norm_integral_le_of_norm_le_const (μ := K c) (Eventually.of_forall hC))
      change (∫ c, ∫ y, F (b,((H,c),y)) ∂K c ∂R b H) = _
      simp_rw [he]
      rw [integral_const_mul, integral_sub hI'' (integrable_const _)]
      have hr := Kernel.integral_comp (κ := R b) (η := K) (a := H)
        (Integrable.of_bound ha.aestronglyMeasurable C (Eventually.of_forall hC))
      rw [← hr]
      simp [gaussianTypeOutputReadout, R]
  refine ⟨hFi, ?_, ?_⟩
  · have hmeas := (hFm.stronglyMeasurable.integral_kernel_prod_right' (κ := A)).measurable
    have hd := (Measure.integrable_compProd_iff hFi.aestronglyMeasurable).mp hFi
    have hi : Integrable (fun b => ∫ z, F (b,z) ∂A b) ν :=
      hd.2.mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun _ => norm_integral_le_integral_norm _)
    simpa only [hcond] using hi
  · rw [Measure.integral_compProd hFi]
    simp_rw [hcond]
    rfl

private theorem scalarUniformPrior_coordinate_integral [NeZero m]
    (k : Fin (d + 1)) (F : GaussianTypeContext (d + 1) m n → ℝ)
    (hF : Integrable F (((vectorScoreParameterLaw (d + 1)).map
      (euclideanCoordinateEquiv (d + 1))).prod (replicatedLabelLaw m n))) :
    (∫ b, F b ∂(((vectorScoreParameterLaw (d + 1)).map
      (euclideanCoordinateEquiv (d + 1))).prod (replicatedLabelLaw m n))) =
      ∫ labels, ∫ rest, ∫ t, F (WithLp.toLp 2 (k.insertNth t rest), labels)
        ∂uniformHalfLaw ∂vectorScoreParameterLaw d ∂replicatedLabelLaw m n := by
  let μ := vectorScoreParameterLaw (d + 1)
  let ν := μ.map (euclideanCoordinateEquiv (d + 1))
  let Q := replicatedLabelLaw m n
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k
  let g := e.symm.trans (euclideanCoordinateEquiv (d + 1))
  have he : MeasurePreserving e μ (uniformHalfLaw.prod (vectorScoreParameterLaw d)) :=
    measurePreserving_piFinSuccAbove (fun _ => uniformHalfLaw) k
  have hg : MeasurePreserving g (uniformHalfLaw.prod (vectorScoreParameterLaw d)) ν :=
    (show MeasurePreserving (euclideanCoordinateEquiv (d + 1)) μ ν from
      ⟨(euclideanCoordinateEquiv _).measurable, rfl⟩).comp (he.symm e)
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (euclideanCoordinateEquiv _).measurable.aemeasurable).mpr inferInstance
  change (∫ b, F b ∂ν.prod Q) = _
  rw [integral_prod_symm _ hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_left_ae] with labels hFl
  rw [← hg.integral_comp' (fun θ => F (θ,labels))]
  have hFi : Integrable (fun z => F (g z,labels))
      (uniformHalfLaw.prod (vectorScoreParameterLaw d)) :=
    hg.integrable_comp_of_integrable hFl
  rw [integral_prod_symm _ hFi]
  rfl

private def centerWeight (t : ℝ) : ℝ := max 0 (1 / 4 - t ^ 2)

private def clippedPriorCoord (t : ℝ) : ℝ := max (-1 / 2) (min (1 / 2) t)

private theorem centerWeight_eq (t : ℝ) (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    centerWeight t = 1 / 4 - t ^ 2 := by
  apply max_eq_right
  have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  nlinarith [sq_abs t, mul_nonneg (show 0 ≤ 1 / 2 - |t| by linarith) (show 0 ≤ 1 / 2 + |t| by positivity)]

private theorem clippedPriorCoord_eq (t : ℝ) (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    clippedPriorCoord t = t := by
  unfold clippedPriorCoord
  rw [min_eq_right ht.2, max_eq_right ht.1]

private theorem gaussianTypeOutputReadout_coordinate_identity [NeZero m]
    {Y : Type*} [MeasurableSpace Y]
    (K : Kernel (GaussianTypeSigns (d + 1) n) Y) [IsMarkovKernel K]
    (k : Fin (d + 1)) (labels : Dataset (Fin m) n) (rest : Fin d → ℝ)
    (a : Y → ℝ) (ha : Measurable a) {C : ℝ} (hC : ∀ y, ‖a y‖ ≤ C)
    (B : ℝ → ℝ) :
    let γ := iidLaw (stdGaussian (E (d + 1))) m
    let b := fun t => (WithLp.toLp 2 (k.insertNth t rest), labels)
    let S := fun (H : Dataset (E (d + 1)) m) => ∑ j, H j k
    (∫ t, ∫ H, (centerWeight t * S H) * (gaussianTypeOutputReadout K a (b t) H - B t)
      ∂γ ∂uniformHalfLaw) =
      2 * ∫ t, ∫ H, clippedPriorCoord t * gaussianTypeOutputReadout K a (b t) H
        ∂γ ∂uniformHalfLaw := by
  dsimp only
  let γ := iidLaw (stdGaussian (E (d + 1))) m
  let ρ := stdGaussian (E (m * (d + 1)))
  let θ (t : ℝ) : E (d + 1) := WithLp.toLp 2 (k.insertNth t rest)
  let v := flatTypeCenter (m := m) (θ 0)
  let u := flatColumnMask (m := m) k
  let pick : Fin n × Fin (d + 1) → Fin (m * (d + 1)) :=
    fun i => finProdFinEquiv (labels i.1,i.2)
  let L := gaussianLogisticSignKernel (fun _ => 0) (fun _ => 1) pick
  let f (z : E (m * (d + 1))) := ∫ y, a y ∂(K ∘ₖ L) z
  have hf : Measurable f := (ha.stronglyMeasurable.integral_kernel (κ := K ∘ₖ L)).measurable
  have hbound (z : E (m * (d + 1))) : ‖f z‖ ≤ C := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (K ∘ₖ L) z) (Eventually.of_forall hC)
  have hθ (t : ℝ) (l : Fin (d + 1)) :
      θ t l = θ 0 l + t * (if l = k then 1 else 0) := by
    revert l
    rw [Fin.forall_iff_succAbove k]
    constructor
    · simp [θ]
    · intro l'
      simp [θ, Fin.succAbove_ne]
  have hS (t : ℝ) (H : Dataset (E (d + 1)) m) :
      gaussianTypeSignKernel (gaussianTypeCenter (θ t,labels)) Prod.snd
        (gaussianTypeLabel (θ t,labels)) H = L (v + t • u + flattenGaussianTypes H) := by
    change logisticSignProductLaw (gaussianTypeSignParameter (gaussianTypeCenter (θ t,labels))
      Prod.snd (gaussianTypeLabel (θ t,labels)) H) =
        logisticSignProductLaw (gaussianLogisticSignParameter (fun _ => 0) (fun _ => 1)
          pick (v + t • u + flattenGaussianTypes H))
    congr 1
    funext i
    simp only [gaussianTypeSignParameter, gaussianTypeCenter, gaussianTypeLabel,
      gaussianLogisticSignParameter, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, pick, v, u, flattenGaussianTypes_apply, flatColumnMask_apply,
      flatTypeCenter_apply, zero_add, one_mul]
    rw [hθ]
  have hread (t : ℝ) (H : Dataset (E (d + 1)) m) :
      gaussianTypeOutputReadout K a (θ t,labels) H = f (v + t • u + flattenGaussianTypes H) := by
    unfold gaussianTypeOutputReadout f
    apply congrArg (fun μ : Measure Y => ∫ y, a y ∂μ)
    rw [Kernel.comp_apply, Kernel.comp_apply, hS]
  have hes (z : E (m * (d + 1))) : ⟪z,u⟫ = innerSL ℝ u z := real_inner_comm _ _
  have Scenter : (∫ z : E (m * (d + 1)), ⟪z,u⟫ ∂ρ) = 0 := by
    simp_rw [hes]
    exact integral_strongDual_stdGaussian (innerSL ℝ u)
  have Si : Integrable (fun z : E (m * (d + 1)) => ⟪z,u⟫) ρ := by
    simp_rw [hes]
    exact ((IsGaussian.memLp_two_id (μ := ρ)).continuousLinearMap_comp
      (innerSL ℝ u)).integrable (by norm_num)
  have hshift := uniformHalfLaw_gaussianShift_score_identity (σ := 1) zero_lt_one v u f hf hbound
  simp only [one_smul, inv_one, one_mul] at hshift
  let mp := flattenGaussianTypes_measurePreserving (m := m) (d := d + 1)
  have hL (t : ℝ) :
      (∫ H, (centerWeight t * (∑ j, H j k)) *
        (gaussianTypeOutputReadout K a (θ t,labels) H - B t) ∂γ) =
        centerWeight t * ∫ z, f (v + t • u + z) * ⟪z,u⟫ ∂ρ := by
    simp_rw [hread, ← flattenGaussianTypes_inner_mask, u, mul_assoc, integral_const_mul]
    congr 1
    let F (z : E (m * (d + 1))) := ⟪z,u⟫ * (f (v + t • u + z) - B t)
    have hFm : Measurable F := (measurable_id.inner measurable_const).mul
      ((hf.comp (by fun_prop)).sub measurable_const)
    have hm := integral_map (μ := γ) mp.measurable.aemeasurable hFm.aestronglyMeasurable
    rw [mp.map_eq] at hm
    change (∫ H, F (flattenGaussianTypes H) ∂γ) = _
    rw [← hm]
    have hF : Integrable (fun z : E (m * (d + 1)) => f (v + t • u + z) * ⟪z,u⟫) ρ :=
      Si.bdd_mul (hf.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun _ => hbound _)
    simp only [F, mul_comm ⟪_,_⟫ (_ - _), sub_mul]
    rw [integral_sub hF (Si.const_mul _), integral_const_mul, Scenter, mul_zero, sub_zero]
  have hR (t : ℝ) :
      (∫ H, clippedPriorCoord t * gaussianTypeOutputReadout K a (θ t,labels) H ∂γ) =
        clippedPriorCoord t * ∫ z, f (v + t • u + z) ∂ρ := by
    simp_rw [hread, integral_const_mul]
    congr 1
    let F (z : E (m * (d + 1))) := f (v + t • u + z)
    have hFm : Measurable F := hf.comp (by fun_prop)
    have hm := integral_map (μ := γ) mp.measurable.aemeasurable hFm.aestronglyMeasurable
    rw [mp.map_eq] at hm
    exact hm.symm
  change (∫ t, ∫ H, (centerWeight t * (∑ j, H j k)) *
    (gaussianTypeOutputReadout K a (θ t,labels) H - B t) ∂γ ∂uniformHalfLaw) =
      2 * ∫ t, ∫ H, clippedPriorCoord t * gaussianTypeOutputReadout K a (θ t,labels) H
        ∂γ ∂uniformHalfLaw
  simp_rw [hL, hR]
  convert hshift using 1
  · apply integral_congr_ae
    filter_upwards [uniformHalfLaw_ae_mem_Icc] with t ht
    rw [centerWeight_eq t (by simpa only [neg_div] using ht)]
  · congr 1
    apply integral_congr_ae
    filter_upwards [uniformHalfLaw_ae_mem_Icc] with t ht
    rw [clippedPriorCoord_eq t (by simpa only [neg_div] using ht)]

private theorem vectorGaussianSignExperiment_center_marginal [NeZero m]
    {Y : Type*} [MeasurableSpace Y] (M : Mechanism (VectorSignRecord d) Y n) :
    MeasurePreserving (fun q : VectorGaussianSignOutcome d m n Y => q.1.1)
      (vectorGaussianSignExperimentLaw M)
      ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)) := by
  let P := vectorGaussianSignExperimentLaw (m := m) M
  let ν := (vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)
  refine ⟨measurable_fst.comp measurable_fst, ?_⟩
  change P.map (Prod.fst ∘ Prod.fst) = ν
  rw [← Measure.map_map measurable_fst measurable_fst]
  change P.fst.fst = ν
  simp [P, ν, vectorGaussianSignExperimentLaw, Measure.fst_compProd]

private theorem priorCoord_measurePreserving (k : Fin d) :
    MeasurePreserving (fun θ : E d => θ k)
      ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)) uniformHalfLaw := by
  have h := measurePreserving_eval (fun _ : Fin d => uniformHalfLaw) k
  have he : MeasurePreserving (euclideanCoordinateEquiv d) (vectorScoreParameterLaw d)
      ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)) :=
    ⟨(euclideanCoordinateEquiv d).measurable, rfl⟩
  exact h.comp (he.symm (euclideanCoordinateEquiv d))

private theorem vectorGaussianSignExperiment_prior_ae [NeZero m]
    {Y : Type*} [MeasurableSpace Y] (M : Mechanism (VectorSignRecord d) Y n) :
    ∀ᵐ q : VectorGaussianSignOutcome d m n Y ∂vectorGaussianSignExperimentLaw M,
      ∀ k, q.1.1 k ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  apply ae_all_iff.mpr
  intro k
  have hm := (priorCoord_measurePreserving k).comp
    (vectorGaussianSignExperiment_center_marginal (m := m) M)
  exact hm.quasiMeasurePreserving.ae (by simpa only [neg_div] using uniformHalfLaw_ae_mem_Icc)

/-- Under the prior, the score weight agrees almost surely
with the polynomial `1/4 - θ²`. -/
theorem vectorGaussianSignExperiment_weightedError_apply_ae [NeZero m]
    {Y : Type*} [MeasurableSpace Y] (M : Mechanism (VectorSignRecord d) Y n)
    (G : Y → E d) :
    ∀ᵐ q : VectorGaussianSignOutcome d m n Y ∂vectorGaussianSignExperimentLaw M,
      ∀ k, vectorGaussianTypeWeightedError (q.1.1, G q.2.2) k =
        (1 / 4 - q.1.1 k ^ 2) * (G q.2.2 k - vectorGaussianTypeCenterMean q.1.1 k) := by
  filter_upwards [vectorGaussianSignExperiment_prior_ae (m := m) M] with q hq
  intro k
  change centerWeight (q.1.1 k) * _ = _
  rw [centerWeight_eq _ (hq k)]

set_option maxHeartbeats 600000 in
private theorem vectorGaussianSignExperiment_coordinate_sharedScore [NeZero m]
    {Y : Type*} [MeasurableSpace Y] (M : Mechanism (VectorSignRecord (d + 1)) Y n)
    (a : Y → ℝ) (ha : Measurable a) {C : ℝ} (hC : ∀ y, ‖a y‖ ≤ C)
    (k : Fin (d + 1)) :
    let P := vectorGaussianSignExperimentLaw (m := m) M
    (∫ q, (centerWeight (q.1.1 k) * (∑ j, q.2.1.1 j k)) *
      (a q.2.2 - vectorGaussianTypeCenterMean q.1.1 k) ∂P) =
      2 * ∫ q, q.1.1 k * a q.2.2 ∂P := by
  dsimp only
  let γ := iidLaw (stdGaussian (E (d + 1))) m
  let ν := (vectorScoreParameterLaw (d + 1)).map (euclideanCoordinateEquiv (d + 1))
  let μ := ν.prod (replicatedLabelLaw m n)
  let P := vectorGaussianSignExperimentLaw (m := m) M
  let K := M.kernel.comap vectorGaussianTypeGroupSigns (measurable_of_finite _)
  let B (b : GaussianTypeContext (d + 1) m n) := vectorGaussianTypeCenterMean b.1 k
  let S (H : Dataset (E (d + 1)) m) := ∑ j, H j k
  let W (z : GaussianTypeContext (d + 1) m n × Dataset (E (d + 1)) m) :=
    centerWeight (z.1.1 k) * S z.2
  let W' (z : GaussianTypeContext (d + 1) m n × Dataset (E (d + 1)) m) :=
    clippedPriorCoord (z.1.1 k)
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable
  have hBm : Measurable B :=
    hproj.comp (vectorGaussianTypeCenterMean_measurable.comp measurable_fst)
  have hB (b : GaussianTypeContext (d + 1) m n) : ‖B b‖ ≤ Real.sqrt (↑(d + 1) : ℝ) :=
    (PiLp.norm_apply_le _ _).trans (vectorGaussianTypeCenterMean_norm_le _)
  have hθ : Measurable (fun z : GaussianTypeContext (d + 1) m n × Dataset (E (d + 1)) m =>
      z.1.1 k) := hproj.comp (measurable_fst.comp measurable_fst)
  have hWm : Measurable W := by
    refine ((show Measurable centerWeight by unfold centerWeight; fun_prop).comp hθ).mul ?_
    exact Finset.measurable_fun_sum _ (fun j _ =>
      hproj.comp ((measurable_pi_apply j).comp measurable_snd))
  have hW'm : Measurable W' :=
    (show Measurable clippedPriorCoord by unfold clippedPriorCoord; fun_prop).comp hθ
  have hSi : Integrable S γ := by
    have hi (j : Fin m) : Integrable (fun H : Dataset (E (d + 1)) m => H j k) γ :=
      (measurePreserving_eval (fun _ : Fin m => stdGaussian (E (d + 1))) j).integrable_comp_of_integrable
        (((IsGaussian.memLp_two_id (μ := stdGaussian (E (d + 1)))).continuousLinearMap_comp
          (EuclideanSpace.proj (𝕜 := ℝ) k)).integrable (by norm_num))
    exact integrable_finsetSum _ (fun j _ => hi j)
  have hWD (b : GaussianTypeContext (d + 1) m n) (H : Dataset (E (d + 1)) m) :
      ‖W (b,H)‖ ≤ ‖S H‖ := by
    change ‖max 0 (1 / 4 - b.1 k ^ 2) * S H‖ ≤ ‖S H‖
    rw [norm_mul, Real.norm_of_nonneg (le_max_left _ _)]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans_eq (one_mul _)
    exact max_le zero_le_one (by nlinarith [sq_nonneg (b.1 k)])
  have hW'D (b : GaussianTypeContext (d + 1) m n) (H : Dataset (E (d + 1)) m) :
      ‖W' (b,H)‖ ≤ 1 / 2 := by
    change |max (-1 / 2) (min (1 / 2) (b.1 k))| ≤ 1 / 2
    apply abs_le.mpr
    refine ⟨?_, max_le (by norm_num) (min_le_left _ _)⟩
    simpa only [neg_div] using le_max_left (-1 / 2 : ℝ) (min (1 / 2) (b.1 k))
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (euclideanCoordinateEquiv _).measurable.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  obtain ⟨_, hLi, hL⟩ := gaussianTypeOutputReadout_integral μ K a ha hC
    B hBm hB W hWm (fun H => ‖S H‖) hSi.norm hWD
  obtain ⟨_, hRi, hR⟩ := gaussianTypeOutputReadout_integral μ K a ha hC
    (fun _ => 0) measurable_const (C' := 0) (fun _ => norm_zero.le)
    W' hW'm (fun _ => 1 / 2) (integrable_const _) hW'D
  change (∫ q : VectorGaussianSignOutcome (d + 1) m n Y,
      W (q.1,q.2.1.1) * (a q.2.2 - B q.1) ∂P) =
    2 * ∫ q, q.1.1 k * a q.2.2 ∂P
  have he :
      (∫ q : VectorGaussianSignOutcome (d + 1) m n Y, q.1.1 k * a q.2.2 ∂P) =
      ∫ q, W' (q.1,q.2.1.1) * (a q.2.2 - 0) ∂P := by
    apply integral_congr_ae
    filter_upwards [vectorGaussianSignExperiment_prior_ae (m := m) M] with q hq
    simp [W', clippedPriorCoord_eq _ (hq k)]
  change (∫ q : VectorGaussianSignOutcome (d + 1) m n Y,
      W (q.1,q.2.1.1) * (a q.2.2 - B q.1) ∂P) = _ at hL
  change (∫ q : VectorGaussianSignOutcome (d + 1) m n Y,
      W' (q.1,q.2.1.1) * (a q.2.2 - 0) ∂P) = _ at hR
  rw [he, hL, hR, scalarUniformPrior_coordinate_integral k _ hLi,
    scalarUniformPrior_coordinate_integral k _ hRi, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun labels => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun rest => ?_
  simpa [W, W', B, S, vectorGaussianTypeCenterMean_apply] using
    gaussianTypeOutputReadout_coordinate_identity K k labels rest a ha hC standardNormalTanhMean

set_option maxHeartbeats 500000 in
/-- On the actual joint experiment, the uniform-prior weighted Gaussian score
equals twice the center-release correlation. The readout can be any measurable
bounded function of the released value. -/
theorem vectorGaussianSignExperiment_sharedScore_identity [NeZero m]
    {Y : Type*} [MeasurableSpace Y] (M : Mechanism (VectorSignRecord d) Y n)
    (G : Y → E d) (hG : Measurable G) {C : ℝ} (hC : ∀ y, ‖G y‖ ≤ C) :
    let P := vectorGaussianSignExperimentLaw (m := m) M
    (∑ j : Fin m, ∫ q, ⟪vectorGaussianTypeWeightedError (q.1.1, G q.2.2), q.2.1.1 j⟫
      ∂P) = 2 * ∫ q, ⟪q.1.1, G q.2.2⟫ ∂P := by
  dsimp only
  cases d with
  | zero =>
    have hz (z : E 0) : z = 0 := by apply PiLp.ext; intro k; exact Fin.elim0 k
    simp only [hz, inner_zero_left, integral_zero, Finset.sum_const_zero, mul_zero]
  | succ d =>
    let P := vectorGaussianSignExperimentLaw (m := m) M
    let Q := VectorGaussianSignOutcome (d + 1) m n Y
    let θ (q : Q) := q.1.1
    let H (q : Q) := q.2.1.1
    let R (q : Q) := G q.2.2
    let U (q : Q) := vectorGaussianTypeWeightedError (θ q,R q)
    have hθ : Measurable θ := measurable_fst.comp measurable_fst
    have hR : Measurable R := hG.comp (measurable_snd.comp measurable_snd)
    have hU : Measurable U := vectorGaussianTypeWeightedError_measurable.comp (hθ.prodMk hR)
    have hA (j : Fin m) (k : Fin (d + 1)) :
        Integrable (fun q : Q => H q j k * U q k) P := by
      let e := (measurePreserving_eval (fun _ : Fin m => stdGaussian (E (d + 1))) j).comp
        (vectorGaussianSignExperiment_type_marginal (m := m) M)
      have hI : Integrable (fun q : Q => H q j k) P := e.integrable_comp_of_integrable
        (((IsGaussian.memLp_two_id (μ := stdGaussian (E (d + 1)))).continuousLinearMap_comp
            (EuclideanSpace.proj (𝕜 := ℝ) k)).integrable (by norm_num))
      have hm : Measurable (fun q : Q => U q k) :=
        (EuclideanSpace.proj k).continuous.measurable.comp hU
      have hb (q : Q) : ‖U q k‖ ≤ C + Real.sqrt (↑(d + 1) : ℝ) :=
        (PiLp.norm_apply_le (U q) k).trans
          ((vectorGaussianTypeWeightedError_norm_le _ _).trans (add_le_add_left (hC _) _))
      simpa only [mul_comm] using hI.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hb)
    have hB (k : Fin (d + 1)) : Integrable (fun q : Q => θ q k * R q k) P := by
      let e := (priorCoord_measurePreserving k).comp
        (vectorGaussianSignExperiment_center_marginal (m := m) M)
      have hI' : Integrable (fun t : ℝ => t) uniformHalfLaw := Integrable.of_bound
        continuous_id.measurable.aestronglyMeasurable (1 / 2) (by
          filter_upwards [uniformHalfLaw_ae_mem_Icc] with t ht
          exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
      have hI : Integrable (fun q : Q => θ q k) P := e.integrable_comp_of_integrable hI'
      have hm : Measurable (fun q : Q => R q k) :=
        (EuclideanSpace.proj k).continuous.measurable.comp hR
      simpa only [mul_comm] using hI.bdd_mul hm.aestronglyMeasurable
        (Eventually.of_forall fun q => (PiLp.norm_apply_le (R q) k).trans (hC _))
    have hEU (q : Q) (j : Fin m) : ⟪U q,H q j⟫ = ∑ k, H q j k * U q k := by
      rw [PiLp.inner_apply]
      simp [RCLike.inner_apply]
    have hER (q : Q) : ⟪θ q,R q⟫ = ∑ k, θ q k * R q k := by
      rw [PiLp.inner_apply]
      simp [RCLike.inner_apply, mul_comm]
    have hcoord (k : Fin (d + 1)) :
        (∫ q : Q, (∑ j : Fin m, H q j k * U q k) ∂P) = 2 * ∫ q, θ q k * R q k ∂P := by
      let a (y : Y) := G y k
      have ha : Measurable a := (EuclideanSpace.proj k).continuous.measurable.comp hG
      have hb (y : Y) : ‖a y‖ ≤ C := (PiLp.norm_apply_le (G y) k).trans (hC y)
      have h := vectorGaussianSignExperiment_coordinate_sharedScore (m := m) M a ha hb k
      dsimp only at h
      have he (q : Q) :
          (∑ j : Fin m, H q j k * U q k) =
            (centerWeight (θ q k) * (∑ j, H q j k)) *
              (a q.2.2 - vectorGaussianTypeCenterMean (θ q) k) := by
        rw [← Finset.sum_mul]
        change (∑ j, H q j k) * (centerWeight (θ q k) *
          (a q.2.2 - vectorGaussianTypeCenterMean (θ q) k)) = _
        ring
      simpa only [he] using h
    change (∑ j : Fin m, ∫ q : Q, ⟪U q,H q j⟫ ∂P) = 2 * ∫ q, ⟪θ q,R q⟫ ∂P
    simp_rw [hEU, hER]
    rw [integral_finsetSum _ (fun k _ => hB k)]
    have hj (j : Fin m) : (∫ q : Q, ∑ k, H q j k * U q k ∂P) =
        ∑ k, ∫ q : Q, H q j k * U q k ∂P :=
      integral_finsetSum _ (fun k _ => hA j k)
    simp_rw [hj]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← integral_finsetSum _ (fun j _ => hA j k), hcoord k]

private theorem vectorGaussianSignExperiment_center_secondMoment [NeZero m]
    {Y : Type*} [MeasurableSpace Y] (M : Mechanism (VectorSignRecord d) Y n) :
    let P := vectorGaussianSignExperimentLaw (m := m) M
    Integrable (fun q => ‖q.1.1‖ ^ 2) P ∧
      (∫ q, ‖q.1.1‖ ^ 2 ∂P) = (d : ℝ) / 12 := by
  dsimp only
  let P := vectorGaussianSignExperimentLaw (m := m) M
  let Q := VectorGaussianSignOutcome d m n Y
  have hm (k : Fin d) := (priorCoord_measurePreserving k).comp
    (vectorGaussianSignExperiment_center_marginal (m := m) M)
  have hi (k : Fin d) : Integrable (fun q : Q => q.1.1 k ^ 2) P :=
    (hm k).integrable_comp_of_integrable uniformHalfLaw_integrable_sq
  have hv (k : Fin d) : (∫ q : Q, q.1.1 k ^ 2 ∂P) = (1 : ℝ) / 12 := by
    have hp : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
    have he := integral_map (μ := P) (hm k).measurable.aemeasurable
      hp.aestronglyMeasurable
    change (∫ t, t ^ 2 ∂P.map (fun q : Q => q.1.1 k)) = _ at he
    have hm' : P.map (fun q : Q => q.1.1 k) = uniformHalfLaw := (hm k).map_eq
    rw [hm', uniformHalfLaw_integral_sq] at he
    exact he.symm
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum _ (fun k _ => hi k), ?_⟩
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp_rw [hv]
  simp [div_eq_mul_inv]

universe u

set_option maxHeartbeats 500000 in
/-- In the Gaussian type experiment,
small squared risk about the smoothed target forces a linear shared score. -/
theorem vectorGaussianSignExperiment_sharedScore_ge :
    ∃ c > (0 : ℝ), ∃ c₀ > (0 : ℝ),
      ∀ {d m n : ℕ} [NeZero m] {Y : Type u} [MeasurableSpace Y]
        (M : Mechanism (VectorSignRecord d) Y n) (G : Y → E d) (_hG : Measurable G)
        {C : ℝ} (_hC : ∀ y, ‖G y‖ ≤ C),
        let P := vectorGaussianSignExperimentLaw (m := m) M
        (∫ q, ‖G q.2.2 - vectorGaussianTypeCenterMean q.1.1‖ ^ 2 ∂P) ≤ c₀ * d →
          c * d ≤ ∑ j : Fin m, ∫ q,
            ⟪vectorGaussianTypeWeightedError (q.1.1, G q.2.2), q.2.1.1 j⟫ ∂P := by
  obtain ⟨a, ha, htarget⟩ := vectorGaussianTypeCenterMean_inner_lower
  refine ⟨a / 12, by positivity, 3 * (a / 12) ^ 2, by positivity, ?_⟩
  intro d m n hm Y instY M G hG C hC
  dsimp only
  intro hR
  let P := vectorGaussianSignExperimentLaw (m := m) M
  let Q := VectorGaussianSignOutcome d m n Y
  let θ (q : Q) := q.1.1
  let B (q : Q) := vectorGaussianTypeCenterMean (θ q)
  let R (q : Q) := G q.2.2
  have hθm : Measurable θ := measurable_fst.comp measurable_fst
  have hBm : Measurable B := vectorGaussianTypeCenterMean_measurable.comp hθm
  have hRm : Measurable R := hG.comp (measurable_snd.comp measurable_snd)
  obtain ⟨hθi, hθ⟩ := vectorGaussianSignExperiment_center_secondMoment (m := m) M
  have hBi : Integrable (fun q => ⟪θ q,B q⟫) P := by
    refine Integrable.of_bound (hθm.inner hBm).aestronglyMeasurable
      (Real.sqrt d / 2 * Real.sqrt d) ?_
    filter_upwards [vectorGaussianSignExperiment_prior_ae (m := m) M] with q hq
    have hθq : ‖θ q‖ ≤ Real.sqrt d / 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq]
      calc
        _ ≤ ∑ _ : Fin d, (1 : ℝ) / 2 ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          have habs : |θ q k| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(hq k).1], (hq k).2⟩
          simpa only [div_pow, one_pow] using (sq_le_sq).mpr (show |θ q k| ≤ |(1 / 2 : ℝ)| by simpa using habs)
        _ = _ := by simp [div_eq_mul_inv]
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hθq (vectorGaussianTypeCenterMean_norm_le _) (norm_nonneg _) (by positivity))
  have hRi : Integrable (fun q => ‖R q - B q‖ ^ 2) P := by
    apply Integrable.of_bound ((hRm.sub hBm).norm.pow_const _).aestronglyMeasurable
      ((C + Real.sqrt d) ^ 2)
    exact Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hC _) (vectorGaussianTypeCenterMean_norm_le _))) _
  have hB : (a / 12) * (d : ℝ) ≤ ∫ q, ⟪θ q,B q⟫ ∂P := by
    have he : (a / 12) * (d : ℝ) = ∫ q : Q, a * ‖θ q‖ ^ 2 ∂P := by
      rw [integral_const_mul, hθ]
      ring
    rw [he]
    apply integral_mono_ae (hθi.const_mul a) hBi
    filter_upwards [vectorGaussianSignExperiment_prior_ae (m := m) M] with q hq
    exact htarget d (θ q) (fun k => abs_le.mpr ⟨by linarith [(hq k).1], (hq k).2⟩)
  have h := vectorSharedScore_correlation_ge_of_target P θ B R hθm hBm hRm hθi hBi hRi
    hθ (show 0 < a / 12 by positivity) hB hR
  exact h.trans_eq (vectorGaussianSignExperiment_sharedScore_identity (m := m) M G hG hC).symm

end FormalDP
