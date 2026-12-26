import FormalDP.Papers.FiniteSample.VectorScoreExperiment
import FormalDP.Papers.FiniteSample.VectorTypeScore
import FormalDP.PrivateStatistics.ReplacementComparison

/-! The actual fresh-record comparisons for the Gaussian-type sign experiment. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

namespace FormalDP

variable {d m n : ℕ} {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]

private abbrev SignData (d n : ℕ) := Dataset (VectorSignRecord d) n

private def signRowKernel (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) (i : Fin n) :
    Kernel T (VectorSignRecord d) :=
  (vectorScoreRowKernel d).comap (fun t j => p t (i, j))
    (Measurable.of_eval fun j => (measurable_pi_apply (i, j)).comp hp)

private instance (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) (i : Fin n) :
    IsMarkovKernel (signRowKernel p hp i) := by unfold signRowKernel; infer_instance

private theorem signRowKernel_apply (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p)
    (i : Fin n) (t : T) :
    signRowKernel p hp i t = vectorScoreRowLaw (fun j => p t (i, j)) :=
  vectorScoreRowKernel_apply _

private def signRowsKernel (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) :
    Kernel T (SignData d n) where
  toFun t := Measure.pi (fun i : Fin n => signRowKernel p hp i t)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    let s := (Set.toFinite A).toFinset
    have hs : (s : Set (SignData d n)) = A := by simp [s]
    rw [← hs]
    simp_rw [← sum_measure_singleton, Measure.pi_singleton]
    apply Finset.measurable_fun_sum
    intro S _
    apply Finset.measurable_fun_prod
    intro i _
    exact (signRowKernel p hp i).measurable_coe (measurableSet_singleton (S i))

private instance (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) :
    IsMarkovKernel (signRowsKernel p hp) :=
  ⟨fun _ => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩

private def signFreshKernel (M : Mechanism (VectorSignRecord d) Y n)
    (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) (i : Fin n) :
    Kernel (T × SignData d n) Y :=
  iidFreshReplacementOnParameter M (signRowKernel p hp i) i

private instance (M : Mechanism (VectorSignRecord d) Y n)
    (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) (i : Fin n) :
    IsMarkovKernel (signFreshKernel M p hp i) := by unfold signFreshKernel; infer_instance

private def signOutputKernel (M : Mechanism (VectorSignRecord d) Y n)
    (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) :
    Kernel T Y := M.kernel ∘ₖ signRowsKernel p hp

private instance (M : Mechanism (VectorSignRecord d) Y n)
    (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) :
    IsMarkovKernel (signOutputKernel M p hp) := by unfold signOutputKernel; infer_instance

private theorem signFreshKernel_removed_product (M : Mechanism (VectorSignRecord d) Y n)
    (ν : Measure T) [IsProbabilityMeasure ν]
    (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) (i : Fin n) :
    (((ν ⊗ₘ signRowsKernel p hp) ⊗ₘ signFreshKernel M p hp i).map
      (fun z : (T × Dataset (Fin d → Bool) n) × Y => (z.1.1, (z.1.2 i, z.2)))) =
      ν ⊗ₘ (signRowKernel p hp i).prod (signOutputKernel M p hp) := by
  let X := Fin d → Bool
  let D := Dataset X n
  let J := (T × D) × Y
  let f : J → T × (X × Y) := fun z => (z.1.1, (z.1.2 i, z.2))
  let g : D × Y → X × Y := fun z => (z.1 i, z.2)
  have hf : Measurable f :=
    (measurable_fst.comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hg : Measurable g := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  change (((ν ⊗ₘ signRowsKernel p hp) ⊗ₘ
    signFreshKernel M p hp i).map f) = _
  ext A hA
  rw [Measure.map_apply hf hA, Measure.compProd_apply (hf hA), Measure.compProd_apply hA]
  have hfun : Measurable (fun z : T × D => signFreshKernel M p hp i z
      (Prod.mk z ⁻¹' f ⁻¹' A)) :=
    Kernel.measurable_kernel_prodMk_left (hf hA)
  rw [Measure.lintegral_compProd (μ := ν)
    (κ := signRowsKernel p hp) hfun]
  apply lintegral_congr
  intro t
  let A' := (Prod.mk t) ⁻¹' A
  have hA' : MeasurableSet A' := measurable_prodMk_left hA
  have hmap := congrArg (fun μ : Measure (X × Y) => μ A')
    (piFreshReplacementKernel_removed_prod M (fun j => signRowKernel p hp j t) i)
  change
    (((Measure.pi (fun j => signRowKernel p hp j t)) ⊗ₘ
        iidFreshReplacementKernel M (signRowKernel p hp i t) i).map g) A' =
      ((signRowKernel p hp i t).prod
        (M.kernel ∘ₘ Measure.pi (fun j => signRowKernel p hp j t))) A' at hmap
  rw [Measure.map_apply hg hA', Measure.compProd_apply (hg hA')] at hmap
  rw [Kernel.prod_apply, signOutputKernel, Kernel.comp_apply]
  have hθ : signRowsKernel p hp t = Measure.pi (fun j => signRowKernel p hp j t) := by
    rfl
  rw [hθ]
  have he (S : D) : signFreshKernel M p hp i (t, S) =
      iidFreshReplacementKernel M (signRowKernel p hp i t) i S := by
    rw [signFreshKernel, iidFreshReplacementOnParameter_apply]
  have hsec (S : D) : Prod.mk (t, S) ⁻¹' f ⁻¹' A = Prod.mk S ⁻¹' g ⁻¹' A' := rfl
  simp_rw [he, hsec]
  exact hmap


private theorem signJoint_output_marginal (M : Mechanism (VectorSignRecord d) Y n)
    (ν : Measure T) [IsProbabilityMeasure ν]
    (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) :
    (((ν ⊗ₘ signRowsKernel p hp) ⊗ₘ
      M.kernel.comap Prod.snd measurable_snd).map
        (fun z : (T × Dataset (Fin d → Bool) n) × Y => (z.1.1, z.2))) =
      ν ⊗ₘ signOutputKernel M p hp := by
  let D := Dataset (Fin d → Bool) n
  let f : (T × D) × Y → T × Y := fun z => (z.1.1, z.2)
  let K : Kernel (T × D) Y := M.kernel.comap Prod.snd measurable_snd
  have hf : Measurable f := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  change (((ν ⊗ₘ signRowsKernel p hp) ⊗ₘ K).map f) = _
  ext A hA
  rw [Measure.map_apply hf hA, Measure.compProd_apply (hf hA), Measure.compProd_apply hA]
  have hfun : Measurable (fun z : T × D => K z (Prod.mk z ⁻¹' f ⁻¹' A)) :=
    Kernel.measurable_kernel_prodMk_left (hf hA)
  rw [Measure.lintegral_compProd (μ := ν)
    (κ := signRowsKernel p hp) hfun]
  apply lintegral_congr
  intro t
  rw [signOutputKernel, Kernel.comp_apply' _ _ _ (measurable_prodMk_left hA)]
  rfl


private theorem integrable_of_uniform_bound {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {F : A → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    Integrable F μ :=
  (integrable_const C).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC x)

private theorem integrable_real_of_finite {A : Type*} [MeasurableSpace A] [Fintype A]
    [MeasurableSingletonClass A] {μ : Measure A} [IsFiniteMeasure μ] (F : A → ℝ) :
    Integrable F μ :=
  integrable_of_uniform_bound (measurable_of_finite F)
    (fun x => Finset.single_le_sum (fun y _ => abs_nonneg (F y)) (Finset.mem_univ x))

private def signSampleOperator (p : T → (Fin n × Fin d) → ℝ) (z : T × SignData d n) :
    E d →L[ℝ] E n :=
  vectorIndependentCenteredSignOperator (p z.1) (fun ij => z.2 ij.1 ij.2)

private theorem signSampleOperator_measurable (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) :
    Measurable (signSampleOperator p) := by
  apply measurable_from_prod_countable_left
  intro S
  let e := (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm.trans LinearMap.toContinuousLinearMap
  have hc : Continuous e := e.toContinuousLinearEquiv.continuous
  have hD : Measurable (fun t : T => fun (i : Fin n) (j : Fin d) =>
      (if S i j then (1 : ℝ) else -1) - p t (i, j)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      measurable_const.sub ((measurable_pi_apply (i, j)).comp hp)
  change Continuous (fun a : Fin n → Fin d → ℝ => e a) at hc
  exact hc.measurable.comp hD

omit [MeasurableSpace T] in
private theorem signSampleOperator_apply (p : T → (Fin n × Fin d) → ℝ)
    (z : T × SignData d n) (u : E d) (i : Fin n) :
    (signSampleOperator p z u) i =
      vectorSignRowDirectionalScore (fun j => p z.1 (i, j)) u (z.2 i) := by
  let A : Matrix (Fin n) (Fin d) ℝ := fun k j => (if z.2 k j then 1 else -1) - p z.1 (k, j)
  have hA : rectangularOperatorMatrix (signSampleOperator p z) = A := by
    funext k j
    exact vectorIndependentCenteredSignOperator_matrix_apply _ _ _ _
  have h := congrFun (rectangularOperatorMatrix_mulVec (signSampleOperator p z) u) i
  rw [hA] at h
  unfold vectorSignRowDirectionalScore
  change (∑ j, A i j * u j) = _ at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm (_ : ℝ) _

private theorem signRowsKernel_flatten (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p)
    (t : T) (ht : ∀ i, |p t i| ≤ 1) :
    (signRowsKernel p hp t).map (fun S ij => S ij.1 ij.2) =
      vectorIndependentSignMatrixLaw n (p t) ht := by
  apply Measure.ext_of_singleton
  intro C
  let f (S : SignData d n) (ij : Fin n × Fin d) := S ij.1 ij.2
  have hpre : f ⁻¹' {C} = {fun (i : Fin n) (j : Fin d) => C (i, j)} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i j
      exact congrFun h (i, j)
    · rintro rfl
      rfl
  change ((signRowsKernel p hp t).map f) {C} = _
  rw [Measure.map_apply (measurable_of_finite f) (measurableSet_singleton _), hpre]
  change Measure.pi (fun i => signRowKernel p hp i t) {fun i j => C (i, j)} =
    vectorIndependentSignMatrixLaw n (p t) ht {C}
  simp only [signRowKernel_apply, vectorScoreRowLaw_eq_bernoulliPi _ (fun j => ht (_, j)),
    vectorIndependentSignMatrixLaw, Measure.pi_singleton, Fintype.prod_prod_type]

private theorem signSampleOperator_secondMoment_le (hd : 0 < d) (hn : 0 < n)
    (ν : Measure T) [IsProbabilityMeasure ν]
    (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) (hpm : ∀ t i, |p t i| ≤ 1) :
    (∫⁻ z, ENNReal.ofReal (‖signSampleOperator p z‖ ^ 2) ∂(ν ⊗ₘ signRowsKernel p hp)) ≤
      ENNReal.ofReal (80 * ((d : ℝ) + n)) := by
  have hm := ((signSampleOperator_measurable p hp).norm.pow_const 2).ennreal_ofReal
  rw [Measure.lintegral_compProd (μ := ν) (κ := signRowsKernel p hp) hm]
  refine (lintegral_mono (g := fun _ : T => ENNReal.ofReal (80 * ((d : ℝ) + n))) fun t => ?_)
    |>.trans_eq (by simp)
  let f := fun C : (Fin n × Fin d) → Bool => ‖vectorIndependentCenteredSignOperator (p t) C‖ ^ 2
  have hf : Measurable f := measurable_of_finite f
  have hi : Integrable f (vectorIndependentSignMatrixLaw n (p t) (hpm t)) :=
    integrable_real_of_finite f
  change (∫⁻ S : SignData d n, ENNReal.ofReal (f (fun ij => S ij.1 ij.2))
      ∂signRowsKernel p hp t) ≤ ENNReal.ofReal (80 * ((d : ℝ) + n))
  rw [← lintegral_map hf.ennreal_ofReal (measurable_of_finite _), signRowsKernel_flatten p hp t (hpm t),
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (vectorIndependentCenteredSignOperator_secondMoment_le hd hn _ _)

private theorem signFresh_integral (M : Mechanism (VectorSignRecord d) Y n)
    (ν : Measure T) [IsProbabilityMeasure ν]
    (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) (i : Fin n)
    (F : T × (VectorSignRecord d × Y) → ℝ) (hF : Measurable F)
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    (∫ z : (T × SignData d n) × Y, F (z.1.1, (z.1.2 i, z.2))
      ∂((ν ⊗ₘ signRowsKernel p hp) ⊗ₘ signFreshKernel M p hp i)) =
      ∫ t, ∫ y, ∫ x, F (t, (x, y)) ∂vectorScoreRowLaw (fun j => p t (i, j))
        ∂signOutputKernel M p hp t ∂ν := by
  let g : (T × SignData d n) × Y → T × (VectorSignRecord d × Y) :=
    fun z => (z.1.1, (z.1.2 i, z.2))
  have hg : Measurable g :=
    (measurable_fst.comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  let μ := (ν ⊗ₘ signRowsKernel p hp) ⊗ₘ signFreshKernel M p hp i
  have hi : Integrable F (ν ⊗ₘ (signRowKernel p hp i).prod (signOutputKernel M p hp)) :=
    integrable_of_uniform_bound hF hC
  have hsec := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  change (∫ z, F (g z) ∂μ) = _
  rw [← integral_map hg.aemeasurable hF.aestronglyMeasurable, signFreshKernel_removed_product,
    Measure.integral_compProd hi]
  apply integral_congr_ae
  filter_upwards [hsec.1] with t ht
  rw [Kernel.prod_apply] at ht ⊢
  rw [integral_prod_symm _ ht, signRowKernel_apply]

private theorem signFresh_lintegral_le_output (M : Mechanism (VectorSignRecord d) Y n)
    (ν : Measure T) [IsProbabilityMeasure ν]
    (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) (i : Fin n)
    (F : T × (VectorSignRecord d × Y) → ℝ≥0∞) (hF : Measurable F)
    (G : T × Y → ℝ≥0∞) (hG : Measurable G)
    (h : ∀ t y, (∫⁻ x, F (t, (x, y)) ∂vectorScoreRowLaw (fun j => p t (i, j))) ≤ G (t, y)) :
    (∫⁻ z : (T × SignData d n) × Y, F (z.1.1, (z.1.2 i, z.2))
      ∂((ν ⊗ₘ signRowsKernel p hp) ⊗ₘ signFreshKernel M p hp i)) ≤
      ∫⁻ z : (T × SignData d n) × Y, G (z.1.1, z.2)
        ∂((ν ⊗ₘ signRowsKernel p hp) ⊗ₘ M.kernel.comap Prod.snd measurable_snd) := by
  let g : (T × SignData d n) × Y → T × (VectorSignRecord d × Y) :=
    fun z => (z.1.1, (z.1.2 i, z.2))
  have hg : Measurable g :=
    (measurable_fst.comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  let k : (T × SignData d n) × Y → T × Y := fun z => (z.1.1, z.2)
  have hk : Measurable k := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  change (∫⁻ z, F (g z) ∂_) ≤ ∫⁻ z, G (k z) ∂_
  rw [← lintegral_map hF hg, ← lintegral_map hG hk, signFreshKernel_removed_product,
    signJoint_output_marginal, Measure.lintegral_compProd hF, Measure.lintegral_compProd hG]
  apply lintegral_mono
  intro t
  have hFt : Measurable (fun z : VectorSignRecord d × Y => F (t, z)) :=
    hF.comp measurable_prodMk_left
  change (∫⁻ z : VectorSignRecord d × Y, F (t, z) ∂((signRowKernel p hp i).prod
    (signOutputKernel M p hp) t)) ≤ ∫⁻ y : Y, G (t, y) ∂signOutputKernel M p hp t
  rw [Kernel.prod_apply, lintegral_prod_symm' _ hFt, signRowKernel_apply]
  exact lintegral_mono (h t)

private theorem vectorSignRowDirectionalScore_integral_abs_le
    (v : Fin d → ℝ) (hv : ∀ j, |v j| ≤ 1) (u : E d) :
    (∫ x, |vectorSignRowDirectionalScore v u x| ∂vectorScoreRowLaw v) ≤ ‖u‖ := by
  let P := vectorScoreRowLaw v
  let f := vectorSignRowDirectionalScore v u
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  have hf2 : Integrable (fun x => |f x| ^ 2) P := integrable_real_of_finite _
  have hf : MemLp (fun x => |f x|) 2 P :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr hf2
  have h1 : MemLp (fun _ : VectorSignRecord d => (1 : ℝ)) 2 P := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x))
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat] using hf) (by simpa only [ENNReal.ofReal_ofNat] using h1)
  simp only [mul_one, Real.rpow_two, sq_abs, integral_const, probReal_univ,
    smul_eq_mul, one_pow, Real.one_rpow] at h
  refine h.trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt (vectorScoreRowLaw_directionalMoments v hv u).2).trans_eq
    (Real.sqrt_sq (norm_nonneg _))

private theorem signDirectionalScore_abs_le (v : Fin d → ℝ) (hv : ∀ j, |v j| ≤ 1)
    (u : E d) (x : VectorSignRecord d) :
    |vectorSignRowDirectionalScore v u x| ≤ 2 * (d : ℝ) * ‖u‖ := by
  unfold vectorSignRowDirectionalScore
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin d, 2 * ‖u‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, mul_comm 2]
      have hx : |(if x j then (1 : ℝ) else -1)| ≤ 1 := by cases x j <;> norm_num
      refine mul_le_mul ((PiLp.norm_apply_le u j)) ?_ (abs_nonneg _) (norm_nonneg _)
      exact (abs_sub _ _).trans (by linarith [hx, hv j])
    _ = _ := by simp [mul_assoc, mul_left_comm]

private theorem signWeightedRowExperiment_integral_le
    [MeasurableSpace.CountablyGenerated Y] (hd : 0 < d) (hn : 0 < n)
    (M : Mechanism (VectorSignRecord d) Y n) {ε δ R : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hM : IsApproxDP M ε δ)
    (ν : Measure T) [IsProbabilityMeasure ν]
    (p : T → (Fin n × Fin d) → ℝ) (hp : Measurable p) (hpm : ∀ t i, |p t i| ≤ 1)
    (U : T × Y → E d) (hU : Measurable U) {C : ℝ} (hC : ∀ q, ‖U q‖ ≤ C)
    (w : Fin n → T × Y → ℝ) (hw : ∀ i, Measurable (w i))
    (hw01 : ∀ i q, w i q ∈ Icc 0 1)
    (hRisk : (∫⁻ q : (T × SignData d n) × Y, ENNReal.ofReal (‖U (q.1.1, q.2)‖ ^ 2)
      ∂((ν ⊗ₘ signRowsKernel p hp) ⊗ₘ M.kernel.comap Prod.snd measurable_snd)) ≤ ENNReal.ofReal R) :
    let P := (ν ⊗ₘ signRowsKernel p hp) ⊗ₘ M.kernel.comap Prod.snd measurable_snd
    (∑ i : Fin n, ∫ q : (T × SignData d n) × Y,
      w i (q.1.1, q.2) * vectorSignRowDirectionalScore (fun j => p q.1.1 (i, j))
        (U (q.1.1, q.2)) (q.1.2 i) ∂P) ≤
      (Real.exp ε - 1) * (∑ i : Fin n, ∫ q : (T × SignData d n) × Y,
        w i (q.1.1, q.2) * ‖U (q.1.1, q.2)‖ ∂P) +
        ((n : ℝ) * Real.sqrt δ + Real.sqrt ((n : ℝ) * δ * (80 * ((d : ℝ) + n)))) * Real.sqrt R := by
  let B := T × SignData d n
  let μ := ν ⊗ₘ signRowsKernel p hp
  let K : Kernel B Y := M.kernel.comap Prod.snd measurable_snd
  let L := fun i : Fin n => signFreshKernel M p hp i
  let Z := signSampleOperator p
  let f : B × Y → T × Y := fun q => (q.1.1, q.2)
  let g (i : Fin n) (q : B × Y) : T × (VectorSignRecord d × Y) := (q.1.1, (q.1.2 i, q.2))
  let S (i : Fin n) (q : T × (VectorSignRecord d × Y)) :=
    vectorSignRowDirectionalScore (fun j => p q.1 (i, j)) (U (q.1, q.2.2)) q.2.1
  let F (i : Fin n) (q : T × (VectorSignRecord d × Y)) := w i (q.1, q.2.2) * S i q
  let G (i : Fin n) (q : T × Y) := w i q * ‖U q‖
  have hf : Measurable f := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hg (i : Fin n) : Measurable (g i) :=
    (measurable_fst.comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hU' : Measurable (U ∘ f) := hU.comp hf
  have hF (i : Fin n) : Measurable (F i) := by
    refine ((hw i).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul ?_
    let e (q : T × (VectorSignRecord d × Y)) : (Fin d → ℝ) × (VectorSignRecord d × E d) :=
      ((fun j => p q.1 (i, j)), (q.2.1, U (q.1, q.2.2)))
    have he : Measurable e := by
      refine (Measurable.of_eval fun j => ((measurable_pi_apply (i, j)).comp
        (hp.comp measurable_fst))).prodMk ?_
      exact (measurable_fst.comp measurable_snd).prodMk
        (hU.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    exact (vectorScoreDirectionalOutput_measurable Prod.snd measurable_snd).comp he
  have hG (i : Fin n) : Measurable (G i) := (hw i).mul hU.norm
  have hFC (i : Fin n) (q : T × (VectorSignRecord d × Y)) :
      |F i q| ≤ 2 * (d : ℝ) * C := by
    unfold F S
    rw [abs_mul, abs_of_nonneg (hw01 i _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw01 i _).2).trans
      ((signDirectionalScore_abs_le _ (fun j => hpm q.1 (i, j)) _ _).trans
        (mul_le_mul_of_nonneg_left (hC _) (by positivity)))
  have hGC (i : Fin n) (q : T × Y) : |G i q| ≤ C := by
    dsimp [G]
    rw [abs_of_nonneg (mul_nonneg (hw01 i q).1 (norm_nonneg _))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw01 i q).2).trans (hC q)
  have hEq (i : Fin n) (q : B × Y) :
      w i (f q) * Z q.1 (U (f q)) i = F i (g i q) := by
    exact congrArg (w i (f q) * ·) (signSampleOperator_apply p q.1 (U (f q)) i)
  have hI (A : Kernel B Y) [IsMarkovKernel A] (i : Fin n) :
      Integrable (F i ∘ g i) (μ ⊗ₘ A) :=
    integrable_of_uniform_bound ((hF i).comp (hg i)) (fun q => hFC i (g i q))
  have hI0 (i : Fin n) : (∫ q, F i (g i q) ∂(μ ⊗ₘ L i)) = 0 := by
    rw [signFresh_integral M ν p hp i (F i) (hF i) (hFC i)]
    have hz (t : T) (y : Y) :
        (∫ x, F i (t, (x, y)) ∂vectorScoreRowLaw (fun j => p t (i, j))) = 0 := by
      simp only [F, S, integral_const_mul,
        (vectorScoreRowLaw_directionalMoments _ (fun j => hpm t (i, j)) (U (t, y))).1, mul_zero]
    simp only [hz, integral_zero]
  have hI2 (i : Fin n) : (∫⁻ q, ENNReal.ofReal ((F i (g i q)) ^ 2) ∂(μ ⊗ₘ L i)) ≤
      ENNReal.ofReal R := by
    refine (signFresh_lintegral_le_output M ν p hp i
      (fun q => ENNReal.ofReal (F i q ^ 2)) (((hF i).pow_const 2).ennreal_ofReal)
      (fun q => ENNReal.ofReal (‖U q‖ ^ 2)) ((hU.norm.pow_const 2).ennreal_ofReal) ?_).trans hRisk
    intro t y
    let v := fun j : Fin d => p t (i, j)
    let a := fun x : VectorSignRecord d => F i (t, (x, y)) ^ 2
    have ha : Integrable a (vectorScoreRowLaw v) := integrable_real_of_finite a
    change (∫⁻ x, ENNReal.ofReal (a x) ∂vectorScoreRowLaw v) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ha (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (integral_mono ha (integrable_real_of_finite (fun x => S i (t, (x, y)) ^ 2)) ?_).trans
      (vectorScoreRowLaw_directionalMoments v (fun j => hpm t (i, j)) (U (t, y))).2
    intro x
    dsimp [a, F]
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hw01 i (t, y)).1 (hw01 i (t, y)).2)
  have hI1 (i : Fin n) : (∫ q, |F i (g i q)| ∂(μ ⊗ₘ L i)) ≤ ∫ q, G i (f q) ∂(μ ⊗ₘ K) := by
    have hGi : Integrable (fun q => G i (f q)) (μ ⊗ₘ K) :=
      integrable_of_uniform_bound ((hG i).comp hf) (fun q => hGC i (f q))
    have hAi : Integrable (fun q => |F i (g i q)|) (μ ⊗ₘ L i) := (hI (L i) i).abs
    have hG0 (q : T × Y) : 0 ≤ G i q := mul_nonneg (hw01 i q).1 (norm_nonneg _)
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun q => hG0 (f q))).mp
    rw [ofReal_integral_eq_lintegral_ofReal hAi (Filter.Eventually.of_forall fun _ => abs_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall fun q => hG0 (f q))]
    refine signFresh_lintegral_le_output M ν p hp i
      (fun q => ENNReal.ofReal |F i q|) ((continuous_abs.measurable.comp (hF i)).ennreal_ofReal)
      (fun q => ENNReal.ofReal (G i q)) ((hG i).ennreal_ofReal) ?_
    intro t y
    let v := fun j : Fin d => p t (i, j)
    let a := fun x : VectorSignRecord d => |F i (t, (x, y))|
    have ha : Integrable a (vectorScoreRowLaw v) := integrable_real_of_finite a
    change (∫⁻ x, ENNReal.ofReal (a x) ∂vectorScoreRowLaw v) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ha (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [a, F, abs_mul, abs_of_nonneg (hw01 i (t, y)).1, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (vectorSignRowDirectionalScore_integral_abs_le v (fun j => hpm t (i, j)) (U (t, y)))
      (hw01 i (t, y)).1
  have hpriv (i : Fin n) (z : B) (A : Set Y) (hA : MeasurableSet A) :
      K z A ≤ ENNReal.ofReal (Real.exp ε) * L i z A + ENNReal.ofReal δ ∧
        L i z A ≤ ENNReal.ofReal (Real.exp ε) * K z A + ENNReal.ofReal δ := by
    rcases z with ⟨t, a⟩
    change M.kernel a A ≤ _ * signFreshKernel M p hp i (t, a) A + _ ∧
      signFreshKernel M p hp i (t, a) A ≤ _ * M.kernel a A + _
    rw [signFreshKernel, iidFreshReplacementOnParameter_apply]
    exact iidFreshReplacementKernel_conditional_privacy M _ i hε hδ hM a A hA
  have hcomp := vectorSharedScore_weightedIndependentRows_integral_le μ K L
    (Real.one_le_exp hε) hδ hR (show 0 ≤ 80 * ((d : ℝ) + n) by positivity)
    (fun i z A hA => (hpriv i z A hA).1) (fun i z A hA => (hpriv i z A hA).2)
    Z (signSampleOperator_measurable p hp) (U ∘ f) hU' hRisk
    (signSampleOperator_secondMoment_le hd hn ν p hp hpm) (fun i q => w i (f q))
    (fun i q => hw01 i (f q))
    (fun i => by simp_rw [Function.comp_apply, hEq]; exact (hF i).comp (hg i))
    (fun i => by simp_rw [Function.comp_apply, hEq]; exact hI K i)
    (fun i => by simp_rw [Function.comp_apply, hEq]; exact hI (L i) i)
    (fun i => by simp_rw [Function.comp_apply, hEq]; exact hI0 i)
    (fun i => by simp_rw [Function.comp_apply, hEq]; exact hI2 i)
  simp_rw [Function.comp_apply, hEq] at hcomp
  change (∑ i : Fin n, ∫ q, F i (g i q) ∂(μ ⊗ₘ K)) ≤
    (Real.exp ε - 1) * (∑ i : Fin n, ∫ q, G i (f q) ∂(μ ⊗ₘ K)) + _
  exact hcomp.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hI1 i)
      (sub_nonneg.mpr (Real.one_le_exp hε))) le_rfl)

private abbrev TypeLatent (d m n : ℕ) := GaussianTypeContext d m n × Dataset (E d) m

private def gaussianTypePrior (d m n : ℕ) [NeZero m] : Measure (GaussianTypeContext d m n) :=
  ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)).prod (replicatedLabelLaw m n)

private instance [NeZero m] : IsProbabilityMeasure (gaussianTypePrior d m n) := by
  haveI : IsProbabilityMeasure ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)) :=
    (Measure.isProbabilityMeasure_map_iff (euclideanCoordinateEquiv d).measurable.aemeasurable).mpr inferInstance
  unfold gaussianTypePrior
  infer_instance

private def gaussianTypeRowMeans (t : TypeLatent d m n) (i : Fin n × Fin d) : ℝ :=
  Real.tanh (gaussianTypeSignParameter (gaussianTypeCenter t.1) Prod.snd (gaussianTypeLabel t.1) t.2 i)

private theorem gaussianTypeRowMeans_measurable :
    Measurable (@gaussianTypeRowMeans d m n) := by
  have htanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  exact Measurable.of_eval fun i => htanh.measurable.comp
    ((measurable_pi_apply i).comp vectorTypeParameter_measurable)

private def gaussianTypeReassociate (q : VectorGaussianSignOutcome d m n Y) :
    (TypeLatent d m n × SignData d n) × Y :=
  (((q.1, q.2.1.1), vectorGaussianTypeGroupSigns q.2.1.2), q.2.2)

private theorem gaussianTypeReassociate_measurable :
    Measurable (@gaussianTypeReassociate d m n Y) := by
  unfold gaussianTypeReassociate
  fun_prop (disch := exact measurable_of_finite _)

private theorem gaussianTypeRowsKernel_apply (b : GaussianTypeContext d m n)
    (H : Dataset (E d) m) :
    signRowsKernel gaussianTypeRowMeans gaussianTypeRowMeans_measurable (b, H) =
      Measure.pi (fun i : Fin n => vectorGaussianTypeRecordLaw b.1 (H (b.2 i))) := by
  change Measure.pi (fun i => signRowKernel gaussianTypeRowMeans gaussianTypeRowMeans_measurable i
    (b, H)) = _
  congr 1
  funext i
  rw [signRowKernel_apply, vectorScoreRowLaw_eq_bernoulliPi (fun j => gaussianTypeRowMeans (b, H) (i, j))
    (fun j => (Real.abs_tanh_lt_one _).le)]
  rfl

set_option maxHeartbeats 600000 in
private theorem vectorGaussianSignExperiment_map_rows [NeZero m]
    (M : Mechanism (VectorSignRecord d) Y n) :
    (vectorGaussianSignExperimentLaw (m := m) M).map gaussianTypeReassociate =
      (((gaussianTypePrior d m n).prod (iidLaw (stdGaussian (E d)) m)) ⊗ₘ
        signRowsKernel gaussianTypeRowMeans gaussianTypeRowMeans_measurable) ⊗ₘ
        M.kernel.comap Prod.snd measurable_snd := by
  let B := GaussianTypeContext d m n
  let H := Dataset (E d) m
  let X := (Fin n × Fin d) → Bool
  let D := SignData d n
  let μ := gaussianTypePrior d m n
  let ν := iidLaw (stdGaussian (E d)) m
  let P : Kernel (B × H) D := signRowsKernel gaussianTypeRowMeans gaussianTypeRowMeans_measurable
  let K : Kernel ((B × H) × D) Y := M.kernel.comap Prod.snd measurable_snd
  let A := M.kernel.comap vectorGaussianTypeGroupSigns (measurable_of_finite _)
  let F : Kernel B ((H × X) × Y) := gaussianTypeSignFamily gaussianTypeCenter Prod.snd gaussianTypeLabel
    vectorTypeParameter_measurable A
  let e : B × ((H × X) × Y) → ((B × H) × D) × Y := gaussianTypeReassociate
  have he : Measurable e := gaussianTypeReassociate_measurable
  change ((μ ⊗ₘ F).map e) = (((μ.prod ν) ⊗ₘ P) ⊗ₘ K)
  ext S hS
  rw [← lintegral_indicator_one hS (μ := ((μ ⊗ₘ F).map e)),
    ← lintegral_indicator_one hS (μ := (((μ.prod ν) ⊗ₘ P) ⊗ₘ K))]
  let f : ((B × H) × D) × Y → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  change (∫⁻ z, f z ∂((μ ⊗ₘ F).map e)) = ∫⁻ z, f z ∂(((μ.prod ν) ⊗ₘ P) ⊗ₘ K)
  rw [lintegral_map hf he]
  change (∫⁻ z, (f ∘ e) z ∂(μ ⊗ₘ F)) = _
  rw [Measure.lintegral_compProd (hf.comp he), Measure.lintegral_compProd hf]
  let g : (B × H) × D → ℝ≥0∞ := fun z => ∫⁻ y, f (z, y) ∂M.kernel z.2
  have hg : Measurable g := hf.lintegral_kernel_prod_right' (κ := K)
  change (∫⁻ b, ∫⁻ z, f (e (b, z)) ∂F b ∂μ) = ∫⁻ z, g z ∂((μ.prod ν) ⊗ₘ P)
  rw [Measure.lintegral_compProd hg, lintegral_prod _
    (hg.lintegral_kernel_prod_right' (κ := P)).aemeasurable]
  apply lintegral_congr
  intro b
  let A' : Kernel (H × X) Y := A.comap Prod.snd measurable_snd
  let P' := gaussianTypeSignKernel (gaussianTypeCenter b) Prod.snd (gaussianTypeLabel b)
  have hFb : F b = (ν ⊗ₘ P') ⊗ₘ A' :=
    gaussianTypeSignFamily_apply _ _ _ _ _ _
  have hfb : Measurable (fun z : (H × X) × Y => f (e (b, z))) :=
    (hf.comp he).comp measurable_prodMk_left
  rw [hFb, Measure.lintegral_compProd hfb]
  let gb : H × X → ℝ≥0∞ := fun z => g ((b, z.1), vectorGaussianTypeGroupSigns z.2)
  have hgb : Measurable gb := hfb.lintegral_kernel_prod_right' (κ := A')
  change (∫⁻ z, gb z ∂(ν ⊗ₘ P')) = ∫⁻ H, ∫⁻ a, g ((b, H), a) ∂P (b, H) ∂ν
  rw [Measure.lintegral_compProd hgb]
  apply lintegral_congr
  intro H
  change (∫⁻ x, g ((b, H), vectorGaussianTypeGroupSigns x) ∂P' H) =
    ∫⁻ a, g ((b, H), a) ∂P (b, H)
  have hcomp : Measurable (fun a : D => g ((b, H), a)) :=
    hg.comp measurable_prodMk_left
  rw [← lintegral_map hcomp (measurable_of_finite vectorGaussianTypeGroupSigns)]
  change (∫⁻ a, g ((b, H), a) ∂((P' H).map vectorGaussianTypeGroupSigns)) =
    ∫⁻ a, g ((b, H), a) ∂P (b, H)
  rw [show (P' H).map vectorGaussianTypeGroupSigns = P (b, H) by
    exact (vectorGaussianTypeGroupSigns_law b.1 H b.2).trans (gaussianTypeRowsKernel_apply b H).symm]

private theorem gaussianTypeHingeRowWeight_measurable (T₀ : ℝ)
    (U : E d × Y → E d) (hU : Measurable U) (i : Fin n) :
    Measurable (fun z : TypeLatent d m n × Y =>
      standardNormalHingeStein T₀ (⟪U (z.1.1.1, z.2), z.1.2 (z.1.1.2 i)⟫ /
        ‖U (z.1.1.1, z.2)‖)) := by
  have hv : Measurable (fun z : TypeLatent d m n × Y => U (z.1.1.1, z.2)) :=
    hU.comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
  let eval : Fin m × Dataset (E d) m → E d := fun z => z.2 z.1
  have heval : Measurable eval := by
    apply measurable_from_prod_countable_right
    intro j
    exact measurable_pi_apply j
  have ht : Measurable (fun z : TypeLatent d m n × Y => (z.1.1.2 i, z.1.2)) :=
    (((measurable_pi_apply i).comp
      ((measurable_snd.comp measurable_fst).comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))
  have hh : Measurable (fun z : TypeLatent d m n × Y => z.1.2 (z.1.1.2 i)) :=
    heval.comp ht
  exact (continuous_standardNormalHingeStein T₀).measurable.comp ((hv.inner hh).div hv.norm)

set_option maxHeartbeats 600000 in
/-- Weighted record-score inequality for the Gaussian type experiment.
Each comparison refreshes only the selected record
at its conditional type mean and invokes the same private mechanism. -/
theorem vectorGaussianSignExperiment_recordScore_le [NeZero m] (hd : 0 < d) (hn : 0 < n)
    (M : Mechanism (VectorSignRecord d) (E d) n) {ε δ R T C : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hM : IsApproxDP M ε δ)
    (U : E d × E d → E d) (hU : Measurable U) (hC : ∀ q, ‖U q‖ ≤ C)
    (hRisk : (∫⁻ q, ENNReal.ofReal (‖vectorGaussianTypeDirection U q‖ ^ 2)
      ∂vectorGaussianSignExperimentLaw (m := m) M) ≤ ENNReal.ofReal R) :
    let P := vectorGaussianSignExperimentLaw (m := m) M
    (∑ i : Fin n, ∫ q, vectorGaussianTypeHingeWeight T U (q.1.2 i) q *
        vectorGaussianTypeRowScore U i q ∂P) ≤
      (Real.exp ε - 1) * (∑ i : Fin n, ∫ q, vectorGaussianTypeHingeWeight T U (q.1.2 i) q *
        ‖vectorGaussianTypeDirection U q‖ ∂P) +
      ((n : ℝ) * Real.sqrt δ + Real.sqrt ((n : ℝ) * δ * (80 * ((d : ℝ) + n)))) * Real.sqrt R := by
  let L := TypeLatent d m n
  let ν := (gaussianTypePrior d m n).prod (iidLaw (stdGaussian (E d)) m)
  let P := vectorGaussianSignExperimentLaw (m := m) M
  let e : VectorGaussianSignOutcome d m n (E d) → (L × SignData d n) × E d :=
    gaussianTypeReassociate
  have he : Measurable e := gaussianTypeReassociate_measurable
  let v : L × E d → E d := fun z => U (z.1.1.1, z.2)
  have hv : Measurable v :=
    hU.comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
  let w (i : Fin n) (z : L × E d) := standardNormalHingeStein T
    (⟪v z, z.1.2 (z.1.1.2 i)⟫ / ‖v z‖)
  have hw (i : Fin n) : Measurable (w i) := gaussianTypeHingeRowWeight_measurable T U hU i
  have hp := gaussianTypeRowMeans_measurable (d := d) (m := m) (n := n)
  let Q := (ν ⊗ₘ signRowsKernel gaussianTypeRowMeans hp) ⊗ₘ M.kernel.comap Prod.snd measurable_snd
  have hmap : P.map e = Q := vectorGaussianSignExperiment_map_rows M
  let g : (L × SignData d n) × E d → L × E d := fun z => (z.1.1, z.2)
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hRisk' : (∫⁻ z, ENNReal.ofReal (‖v (g z)‖ ^ 2) ∂Q) ≤ ENNReal.ofReal R := by
    have hF : Measurable (fun z => ENNReal.ofReal (‖v (g z)‖ ^ 2)) :=
      ((hv.comp hg).norm.pow_const 2).ennreal_ofReal
    rw [← hmap, lintegral_map hF he]
    exact hRisk
  have h := signWeightedRowExperiment_integral_le hd hn M hε hδ hR hM ν gaussianTypeRowMeans hp
    (fun _ _ => (Real.abs_tanh_lt_one _).le) v hv (fun z => hC (z.1.1.1, z.2))
    w hw (fun _ _ => standardNormalHingeStein_bounds _ _) hRisk'
  change (∑ i : Fin n, ∫ z : (L × SignData d n) × E d,
    w i (g z) * vectorSignRowDirectionalScore (fun j => gaussianTypeRowMeans z.1.1 (i, j))
      (v (g z)) (z.1.2 i) ∂Q) ≤ (Real.exp ε - 1) *
      (∑ i : Fin n, ∫ z : (L × SignData d n) × E d, w i (g z) * ‖v (g z)‖ ∂Q) + _ at h
  have hRhs (i : Fin n) :
      (∫ z : (L × SignData d n) × E d, w i (g z) * ‖v (g z)‖ ∂Q) =
        ∫ q, vectorGaussianTypeHingeWeight T U (q.1.2 i) q * ‖vectorGaussianTypeDirection U q‖ ∂P := by
    have hF : Measurable (fun z => w i (g z) * ‖v (g z)‖) :=
      ((hw i).comp hg).mul ((hv.comp hg).norm)
    rw [← hmap, integral_map he.aemeasurable hF.aestronglyMeasurable]
    rfl
  have hLhs (i : Fin n) :
      (∫ z : (L × SignData d n) × E d,
        w i (g z) * vectorSignRowDirectionalScore (fun j => gaussianTypeRowMeans z.1.1 (i, j))
          (v (g z)) (z.1.2 i) ∂Q) =
        ∫ q, vectorGaussianTypeHingeWeight T U (q.1.2 i) q * vectorGaussianTypeRowScore U i q ∂P := by
    let t (z : (L × SignData d n) × E d) : (Fin d → ℝ) × (VectorSignRecord d × E d) :=
      ((fun j => gaussianTypeRowMeans z.1.1 (i, j)), (z.1.2 i, v (g z)))
    have ht : Measurable t := by
      refine (Measurable.of_eval fun j => ((measurable_pi_apply (i, j)).comp
        (hp.comp (measurable_fst.comp measurable_fst)))).prodMk ?_
      exact (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))).prodMk
        (hv.comp hg)
    have hS : Measurable (fun z : (L × SignData d n) × E d =>
        vectorSignRowDirectionalScore (fun j => gaussianTypeRowMeans z.1.1 (i, j))
          (v (g z)) (z.1.2 i)) :=
      (vectorScoreDirectionalOutput_measurable Prod.snd measurable_snd).comp ht
    have hF : Measurable (fun z => w i (g z) *
        vectorSignRowDirectionalScore (fun j => gaussianTypeRowMeans z.1.1 (i, j))
          (v (g z)) (z.1.2 i)) := ((hw i).comp hg).mul hS
    rw [← hmap, integral_map he.aemeasurable hF.aestronglyMeasurable]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun q => ?_
    apply congrArg (vectorGaussianTypeHingeWeight T U (q.1.2 i) q * ·)
    rw [vectorSignRowDirectionalScore, vectorGaussianTypeRowScore, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.inner_apply]
    rfl
  simp_rw [hLhs, hRhs] at h
  exact h

end FormalDP
