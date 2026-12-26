import FormalDP.Papers.FiniteSample.VectorMean
import FormalDP.PrivateStatistics.FiniteLabelRecovery
import FormalDP.Probability.UniformPMF
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace FormalDP

abbrev VectorTraceCode (d m : ℕ) := Fin m → VectorSignRecord d

private instance {d m : ℕ} : MeasurableSingletonClass (VectorSignRecord d ⊕ Fin m) where
  measurableSet_singleton a := by
    cases a with
    | inl x =>
      rw [← image_singleton]
      exact (measurableSet_singleton x).inl_image
    | inr x =>
      rw [← image_singleton]
      exact (measurableSet_singleton x).inr_image

/-- The zero-mean background record and the code-row label are sampled independently of the code. -/
def vectorTraceLabelLaw (d m : ℕ) [Nonempty (Fin m)] (mass : Set.Icc (0 : ℝ) 1) :
    Measure (VectorSignRecord d ⊕ Fin m) :=
  ENNReal.ofReal (1 - mass.val) • ((uniformOfFintype (VectorSignRecord d)).toMeasure.map Sum.inl) +
    ENNReal.ofReal mass.val • ((uniformOfFintype (Fin m)).toMeasure.map Sum.inr)

instance vectorTraceLabelLaw_probability (d m : ℕ) [Nonempty (Fin m)] (mass : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (vectorTraceLabelLaw d m mass) where
  measure_univ := by
    rw [vectorTraceLabelLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply measurable_inl MeasurableSet.univ, Measure.map_apply measurable_inr MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr mass.property.2) mass.property.1]
    simp

private theorem vectorTraceLabelLaw_rowMass {d m : ℕ} [Nonempty (Fin m)]
    (mass : Set.Icc (0 : ℝ) 1) (i : Fin m) :
    (vectorTraceLabelLaw d m mass).real {Sum.inr i} = mass.val / (m : ℝ) := by
  rw [measureReal_def, vectorTraceLabelLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_inl (measurableSet_singleton _),
    Measure.map_apply measurable_inr (measurableSet_singleton _)]
  have hleft : Sum.inl ⁻¹' ({Sum.inr i} : Set (VectorSignRecord d ⊕ Fin m)) = ∅ := by ext x; simp
  have hright : Sum.inr ⁻¹' ({Sum.inr i} : Set (VectorSignRecord d ⊕ Fin m)) = {i} := by ext x; simp
  rw [hleft, hright, measure_empty, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
    toMeasure_uniformOfFintype_apply _ (measurableSet_singleton _)]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal mass.property.1, div_eq_mul_inv]

/-- Return the sampled background record or the selected row of the current code. -/
def vectorTraceSelection {d m : ℕ} (C : VectorTraceCode d m) :
    VectorSignRecord d ⊕ Fin m → VectorSignRecord d :=
  Sum.elim id C

/-- The genuine iid population associated with a fixed realized tracing code. -/
def vectorTracePopulation {d m : ℕ} [Nonempty (Fin m)] (mass : Set.Icc (0 : ℝ) 1)
    (C : VectorTraceCode d m) : Measure (VectorSignRecord d) :=
  (vectorTraceLabelLaw d m mass).map (vectorTraceSelection C)

instance vectorTracePopulation_probability {d m : ℕ} [Nonempty (Fin m)]
    (mass : Set.Icc (0 : ℝ) 1) (C : VectorTraceCode d m) :
    IsProbabilityMeasure (vectorTracePopulation mass C) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

/-- For the actual vector population, each row's accusation probability is bounded
by the exact binomial composition expression from its deterministic-code soundness. -/
theorem vectorTracePopulation_accusation_le {d m n : ℕ} [Nonempty (Fin m)]
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (C : Ω → VectorTraceCode d m) (hC : Measurable C)
    (mass : Set.Icc (0 : ℝ) 1) (i : Fin m) (r : VectorSignRecord d)
    (M : Mechanism (VectorSignRecord d) (VectorCubeRecord d) n)
    {ε δ γ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (B : Set (Ω × VectorCubeRecord d)) (hB : MeasurableSet B)
    (hSound : ∀ a : VectorTraceCode d m → VectorCubeRecord d,
      ρ {ω | (ω, a (Function.update (C ω) i r)) ∈ B} ≤ ENNReal.ofReal γ) :
    let p := mass.val / (m : ℝ)
    (∫ ω, ((iidLaw (vectorTracePopulation mass (C ω)) n).bind M.kernel).real
      (Prod.mk ω ⁻¹' B) ∂ρ) ≤
      γ * (1 + p * (Real.exp ε - 1)) ^ n +
        if ε = 0 then (n : ℝ) * p * δ
        else δ * ((1 + p * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1) := by
  classical
  let f (ω : Ω) := vectorTraceSelection (C ω)
  let C' (ω : Ω) := Function.update (C ω) i r
  let ref (ω : Ω) := vectorTraceSelection (C' ω)
  have hC' : Measurable C' :=
    (measurable_of_finite (fun c : VectorTraceCode d m => Function.update c i r)).comp hC
  have hf (t : VectorSignRecord d ⊕ Fin m) : Measurable (fun ω => f ω t) :=
    (measurable_of_finite (fun c : VectorTraceCode d m => vectorTraceSelection c t)).comp hC
  have href (t : VectorSignRecord d ⊕ Fin m) : Measurable (fun ω => ref ω t) :=
    (measurable_of_finite (fun c : VectorTraceCode d m => vectorTraceSelection c t)).comp hC'
  have he (ω : Ω) (j : VectorSignRecord d ⊕ Fin m) (hj : j ≠ Sum.inr i) :
      f ω j = ref ω j := by
    cases j with
    | inl x => rfl
    | inr j =>
      exact (Function.update_of_ne (fun h => hj (congrArg Sum.inr h)) _ _).symm
  have hRef (S : Dataset (VectorSignRecord d ⊕ Fin m) n) :
      (∫ ω, (M.kernel (fun j => ref ω (S j))).real (Prod.mk ω ⁻¹' B) ∂ρ) ≤ γ := by
    let A (c : VectorTraceCode d m) := M.kernel (fun j => vectorTraceSelection c (S j))
    letI (c : VectorTraceCode d m) : IsProbabilityMeasure (A c) := inferInstanceAs
      (IsProbabilityMeasure (M.kernel (fun j => vectorTraceSelection c (S j))))
    have h := finiteInput_tracer_event_le_of_deterministic ρ C' hC' B hB A hSound
    let κ := M.kernel.comap (fun ω j => ref ω (S j)) (Measurable.of_eval (fun j => href (S j)))
    change (∫ ω, (κ ω (Prod.mk ω ⁻¹' B)).toReal ∂ρ) ≤ γ
    rw [integral_toReal (Kernel.measurable_kernel_prodMk_left (κ := κ) hB).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
    rw [← ENNReal.toReal_ofReal hγ]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have h := iid_finiteType_private_trace_event_le M hM hε hδ ρ (vectorTraceLabelLaw d m mass)
    (Sum.inr i) f ref hf href he B hB hRef
  rwa [vectorTraceLabelLaw_rowMass] at h

private theorem uniformFinite_integral {A F : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : A → F) :
    (∫ a, f a ∂(uniformOfFintype A).toMeasure) =
      ((Fintype.card A : ℝ)⁻¹) • ∑ a, f a := by
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem uniformSign_integral (d : ℕ) :
    (∫ a, vectorSignRecordValue a ∂(uniformOfFintype (VectorSignRecord d)).toMeasure) = 0 := by
  let flip : VectorSignRecord d ≃ VectorSignRecord d := {
    toFun := fun a j => !a j
    invFun := fun a j => !a j
    left_inv := fun a => by funext j; simp
    right_inv := fun a => by funext j; simp }
  have h (a : VectorSignRecord d) : vectorSignRecordValue (flip a) = -vectorSignRecordValue a := by
    ext j
    rw [PiLp.neg_apply]
    change (if !a j then (1 : ℝ) else -1) = -(if a j then (1 : ℝ) else -1)
    cases a j <;> simp
  have hsum := Equiv.sum_comp flip vectorSignRecordValue
  simp_rw [h, Finset.sum_neg_distrib] at hsum
  have hz : (∑ x : VectorSignRecord d, vectorSignRecordValue x) = 0 := by
    ext j
    have hh := congrArg (fun x : E d => x j) hsum
    change ((-(∑ a : VectorSignRecord d, vectorSignRecordValue a) : E d) j) =
      (∑ a : VectorSignRecord d, vectorSignRecordValue a) j at hh
    rw [PiLp.neg_apply] at hh
    rw [PiLp.zero_apply]
    linarith
  rw [uniformFinite_integral, hz, smul_zero]

/-- The uniform sign background has zero mean, so the population mean is
exactly the code mean multiplied by the rare share. -/
theorem vectorTracePopulation_mean {d m : ℕ} [Nonempty (Fin m)]
    (mass : Set.Icc (0 : ℝ) 1) (C : VectorTraceCode d m) :
    (∫ a, vectorSignRecordValue a ∂vectorTracePopulation mass C) =
      mass.val • (((m : ℝ)⁻¹) • ∑ i, vectorSignRecordValue (C i)) := by
  let f (a : VectorSignRecord d ⊕ Fin m) := vectorSignRecordValue (vectorTraceSelection C a)
  rw [vectorTracePopulation, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  change (∫ a, f a ∂vectorTraceLabelLaw d m mass) = _
  let Left := (uniformOfFintype (VectorSignRecord d)).toMeasure.map (Sum.inl : _ → _ ⊕ Fin m)
  let Right := (uniformOfFintype (Fin m)).toMeasure.map (Sum.inr : _ → VectorSignRecord d ⊕ _)
  letI : IsProbabilityMeasure Left := (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure Right := (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).mpr inferInstance
  letI := Left.smul_finite (c := ENNReal.ofReal (1 - mass.val)) ENNReal.ofReal_ne_top
  letI := Right.smul_finite (c := ENNReal.ofReal mass.val) ENNReal.ofReal_ne_top
  change (∫ a, f a ∂(ENNReal.ofReal (1 - mass.val) • Left + ENNReal.ofReal mass.val • Right)) = _
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
  dsimp only [Left, Right]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal mass.property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr mass.property.2)]
  rw [integral_map measurable_inl.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
  change (1 - mass.val) • (∫ a, vectorSignRecordValue a ∂(uniformOfFintype _).toMeasure) +
    mass.val • (∫ i : Fin m, vectorSignRecordValue (C i) ∂(uniformOfFintype _).toMeasure) = _
  rw [uniformSign_integral d, uniformFinite_integral, Fintype.card_fin, smul_zero, zero_add]

/-- Coordinate mean of the realized code rows. -/
def traceCodeMean {d m : ℕ} (C : VectorTraceCode d m) : E d :=
  ((m : ℝ)⁻¹) • ∑ i, vectorSignRecordValue (C i)

/-- The coordinatewise absolute-error loss used for population tracing. -/
def vectorTraceL1 {d : ℕ} (x y : E d) : ℝ := ∑ j : Fin d, |x j - y j|

private theorem vectorTraceL1_nonneg {d : ℕ} (x y : E d) : 0 ≤ vectorTraceL1 x y :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private theorem vectorTraceL1_measurable {d : ℕ} : Measurable (fun z : E d × E d => vectorTraceL1 z.1 z.2) := by
  unfold vectorTraceL1
  apply Finset.measurable_fun_sum
  intro j _
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  exact continuous_abs.measurable.comp ((h.comp measurable_fst).fun_sub (h.comp measurable_snd))

private theorem traceCodeMean_memCube {d m : ℕ} [Nonempty (Fin m)]
    (C : VectorTraceCode d m) (j : Fin d) : |traceCodeMean C j| ≤ 1 := by
  have hm : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by simpa using Fintype.card_pos (α := Fin m))
  change |((m : ℝ)⁻¹) • (∑ i, vectorSignRecordValue (C i)) j| ≤ 1
  rw [smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm.le)]
  apply (inv_mul_le_iff₀ hm).2
  rw [mul_one]
  calc
    _ = |∑ i : Fin m, vectorSignRecordValue (C i) j| := by
      exact congrArg abs (map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) _ _)
    _ ≤ ∑ i : Fin m, |vectorSignRecordValue (C i) j| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      have h (i : Fin m) : |vectorSignRecordValue (C i) j| = 1 := by
        change |(if C i j then (1 : ℝ) else -1)| = 1
        cases C i j <;> norm_num
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private def vectorTraceClip {d : ℕ} (r : ℝ) (x : E d) : VectorCubeRecord d :=
  ⟨WithLp.toLp 2 (fun j : Fin d => max (-1) (min 1 (x j / r))),
    fun j => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private theorem vectorTraceClip_measurable {d : ℕ} (r : ℝ) :
    Measurable (vectorTraceClip (d := d) r) := by
  apply Measurable.subtype_mk
  change Measurable (fun x : E d => WithLp.toLp 2 (fun j : Fin d => max (-1) (min 1 (x j / r))))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro j
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  exact measurable_const.max (measurable_const.min (h.div_const r))

private theorem traceClip_abs_sub_le {x y : ℝ} (hy : |y| ≤ 1) :
    |max (-1) (min 1 x) - y| ≤ |x - y| := by
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  by_cases hx : x ≤ 1
  · rw [min_eq_right hx]
    by_cases hx' : -1 ≤ x
    · rw [max_eq_right hx']
    · rw [max_eq_left (le_of_not_ge hx'), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left (le_of_not_ge hx), max_eq_right (by norm_num),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

private theorem vectorTraceL1_clip_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    (x y : E d) (hy : ∀ j : Fin d, |y j| ≤ 1) :
    vectorTraceL1 ((vectorTraceClip r x).val) y ≤ vectorTraceL1 x (r • y) / r := by
  unfold vectorTraceL1
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  change |max (-1) (min 1 (x j / r)) - y j| ≤ |x j - r * y j| / r
  apply (traceClip_abs_sub_le (hy j)).trans_eq
  calc
    |x j / r - y j| = |(x j - r * y j) / r| := by congr 1; field_simp
    _ = |x j - r * y j| / r := by rw [abs_div, abs_of_pos hr]

/-- Population tracing given a robust code and tracer. The
premises are the deterministic completeness and replacement soundness
guarantees. The reduction constructs the sampling and clipping steps. -/
theorem vectorPopulationTracing_of_robustCode {d m n : ℕ} [Nonempty (Fin m)]
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (C : Ω → VectorTraceCode d m) (hC : Measurable C)
    (trace : Fin m → Set (Ω × VectorCubeRecord d)) (hTrace : ∀ i, MeasurableSet (trace i))
    (hd : 0 < d) {ε δ α γ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hα : 0 < α)
    (hα₁ : α ≤ 1 / 16) (hγ : 0 ≤ γ)
    (hComplete : ∀ a : VectorTraceCode d m → VectorCubeRecord d,
      ρ {ω | vectorTraceL1 ((a (C ω)).val) (traceCodeMean (C ω)) ≤ (d : ℝ) / 8 ∧
        ∀ i, (ω, a (C ω)) ∉ trace i} ≤ ENNReal.ofReal (1/100))
    (hSound : ∀ (i : Fin m) (r : VectorSignRecord d) (a : VectorTraceCode d m → VectorCubeRecord d),
      ρ {ω | (ω, a (Function.update (C ω) i r)) ∈ trace i} ≤ ENNReal.ofReal γ)
    (M : Mechanism (VectorSignRecord d) (E d) n) (hM : IsApproxDP M ε δ)
    (hRisk : ∀ (P : ProbabilityMeasure (VectorSignRecord d)),
      (∫⁻ y, ENNReal.ofReal (vectorTraceL1 y (∫ x, vectorSignRecordValue x ∂(P : Measure _)))
        ∂iidOutputLaw M (P : Measure _)) ≤ ENNReal.ofReal (α * (d : ℝ))) :
    let A := 1 + (16 * α / (m : ℝ)) * (Real.exp ε - 1)
    49 / 100 ≤ (m : ℝ) * (γ * A^n + δ * (A^n - 1) / (Real.exp ε - 1)) := by
  let mass : Set.Icc (0 : ℝ) 1 := ⟨16 * α, by positivity, by linarith⟩
  have hMass : 0 < mass.val := by dsimp [mass]; positivity
  let Post := M.postprocess (vectorTraceClip mass.val) (vectorTraceClip_measurable mass.val)
  have hPost : IsApproxDP Post ε δ :=
    hM.postprocess M (vectorTraceClip mass.val) (vectorTraceClip_measurable mass.val)
  let A (c : VectorTraceCode d m) := iidOutputLaw Post (vectorTracePopulation mass c)
  letI (c : VectorTraceCode d m) : IsProbabilityMeasure (A c) :=
    inferInstanceAs (IsProbabilityMeasure (iidOutputLaw Post (vectorTracePopulation mass c)))
  let K : Kernel (VectorTraceCode d m) (VectorCubeRecord d) := Kernel.ofFunOfCountable A
  letI : IsMarkovKernel K := ⟨fun c => inferInstanceAs (IsProbabilityMeasure (A c))⟩
  let κ := K.comap C hC
  let J := ρ ⊗ₘ κ
  let loss (v : Ω × VectorCubeRecord d) := vectorTraceL1 v.2.val (traceCodeMean (C v.1))
  have hloss : Measurable loss :=
    vectorTraceL1_measurable.comp (f := fun v : Ω × VectorCubeRecord d => (v.2.val, traceCodeMean (C v.1)))
      ((measurable_subtypeVal.comp measurable_snd).prodMk
      ((measurable_of_finite traceCodeMean).comp (hC.comp measurable_fst)))
  have hExp (c : VectorTraceCode d m) :
      (∫⁻ z : VectorCubeRecord d, ENNReal.ofReal (vectorTraceL1 z.val (traceCodeMean c)) ∂A c) ≤
        ENNReal.ofReal ((d : ℝ) / 16) := by
    let P : ProbabilityMeasure (VectorSignRecord d) := ⟨vectorTracePopulation mass c, inferInstance⟩
    have hP : (∫ x, vectorSignRecordValue x ∂(P : Measure (VectorSignRecord d))) =
        mass.val • traceCodeMean c := vectorTracePopulation_mean mass c
    let u (z : VectorCubeRecord d) := ENNReal.ofReal (vectorTraceL1 z.val (traceCodeMean c))
    have hu : Measurable u := (vectorTraceL1_measurable.comp (f := fun z : VectorCubeRecord d => (z.val, traceCodeMean c))
      (measurable_subtypeVal.prodMk measurable_const)).ennreal_ofReal
    change (∫⁻ z, u z ∂iidOutputLaw Post (P : Measure _)) ≤ _
    rw [iidOutputLaw_postprocess_lintegral M _ _ (vectorTraceClip_measurable mass.val) _ hu]
    have h := hRisk P
    rw [hP] at h
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal ((mass.val)⁻¹) *
          ENNReal.ofReal (vectorTraceL1 z (mass.val • traceCodeMean c)) ∂iidOutputLaw M (P : Measure _) := by
        apply lintegral_mono
        intro z
        change u (vectorTraceClip mass.val z) ≤ ENNReal.ofReal (mass.val)⁻¹ *
          ENNReal.ofReal (vectorTraceL1 z (mass.val • traceCodeMean c))
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hMass.le)]
        apply ENNReal.ofReal_le_ofReal
        have hp := vectorTraceL1_clip_le hMass z (traceCodeMean c) (traceCodeMean_memCube c)
        simpa [u, div_eq_mul_inv, mul_comm] using hp
      _ = ENNReal.ofReal ((mass.val)⁻¹) *
          (∫⁻ z, ENNReal.ofReal (vectorTraceL1 z (mass.val • traceCodeMean c)) ∂iidOutputLaw M (P : Measure _)) := by
        have hm : Measurable (fun z : E d => ENNReal.ofReal
            (vectorTraceL1 z (mass.val • traceCodeMean c))) :=
          (vectorTraceL1_measurable.comp (f := fun z : E d => (z, mass.val • traceCodeMean c)) (measurable_id.prodMk measurable_const)).ennreal_ofReal
        exact lintegral_const_mul _ hm
      _ ≤ ENNReal.ofReal ((mass.val)⁻¹) * ENNReal.ofReal (α * (d : ℝ)) := mul_le_mul_right h _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hMass.le)]
        congr 1
        dsimp [mass]
        have hαne := hα.ne'
        field_simp
  have hJExp : (∫⁻ v, ENNReal.ofReal (loss v) ∂J) ≤ ENNReal.ofReal ((d : ℝ) / 16) := by
    dsimp [J]
    rw [Measure.lintegral_compProd hloss.ennreal_ofReal]
    exact (lintegral_mono (fun ω => hExp (C ω))).trans_eq (by simp)
  let named := ⋃ i, trace i
  have hNamed : MeasurableSet named := MeasurableSet.iUnion hTrace
  let accurate : Set (Ω × VectorCubeRecord d) := {v | loss v ≤ (d : ℝ)/8}
  have hAccurate : MeasurableSet accurate := measurableSet_le hloss measurable_const
  have hFail : J accurateᶜ ≤ ENNReal.ofReal (1/2) := by
    have hx : 0 < (d : ℝ) / 8 := by positivity
    have hMarkov := mul_meas_ge_le_lintegral (μ := J) hloss.ennreal_ofReal (ENNReal.ofReal ((d : ℝ)/8))
    have hsub : accurateᶜ ⊆ {v | ENNReal.ofReal ((d : ℝ)/8) ≤ ENNReal.ofReal (loss v)} := by
      intro v hv
      exact ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_not_ge hv))
    have h' := (mul_le_mul_right (measure_mono (μ := J) hsub) _).trans (hMarkov.trans hJExp)
    have he : ENNReal.ofReal ((d : ℝ)/16) = ENNReal.ofReal ((d : ℝ)/8) * ENNReal.ofReal (1/2) := by
      rw [← ENNReal.ofReal_mul hx.le]
      congr 1
      ring
    rw [he] at h'
    exact (ENNReal.mul_le_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).mp h'
  have hComp : J (accurate ∩ namedᶜ) ≤ ENNReal.ofReal (1/100) := by
    dsimp [J]
    rw [Measure.compProd_apply (hAccurate.inter hNamed.compl)]
    exact finiteInput_tracer_event_le_of_deterministic ρ C hC _ (hAccurate.inter hNamed.compl) A
      (fun a => by simpa [accurate, named, loss] using hComplete a)
  have hNo : J namedᶜ ≤ ENNReal.ofReal (51/100) := by
    have he : namedᶜ ⊆ accurateᶜ ∪ (accurate ∩ namedᶜ) := by
      intro v hv
      by_cases ha : v ∈ accurate
      · exact Or.inr ⟨ha, hv⟩
      · exact Or.inl ha
    refine (measure_mono he).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hFail hComp).trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hYes : 49 / 100 ≤ J.real named := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNo
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 51/100)] at h
    change J.real namedᶜ ≤ _ at h
    rw [probReal_compl_eq_one_sub hNamed] at h
    linarith
  let p : ℝ := mass.val / (m : ℝ)
  let x : ℝ := 1 + p * (Real.exp ε - 1)
  let T := γ * x ^ n + δ * (x ^ n - 1) / (Real.exp ε - 1)
  have hEach (i : Fin m) : J.real (trace i) ≤ T := by
    rw [measureReal_def, Measure.compProd_apply (hTrace i),
      ← integral_toReal (Kernel.measurable_kernel_prodMk_left (κ := κ) (hTrace i)).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)]
    have h := vectorTracePopulation_accusation_le ρ C hC mass i (fun _ => false) Post
      hPost hε.le hδ hγ _ (hTrace i) (hSound i (fun _ => false))
    change (∫ ω, ((iidLaw (vectorTracePopulation mass (C ω)) n).bind Post.kernel).real
      (Prod.mk ω ⁻¹' (trace i)) ∂ρ) ≤ T
    simpa only [p, x, T, ite_eq_right hε.ne'] using h
  change 49/100 ≤ (m : ℝ) * T
  calc
    _ ≤ J.real named := hYes
    _ ≤ ∑ i, J.real (trace i) := measureReal_iUnion_fintype_le trace
    _ ≤ ∑ _ : Fin m, T := Finset.sum_le_sum (fun i _ => hEach i)
    _ = _ := by simp [nsmul_eq_mul]

end FormalDP
