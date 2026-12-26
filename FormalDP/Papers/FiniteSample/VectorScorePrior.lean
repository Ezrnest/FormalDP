import FormalDP.Papers.FiniteSample.VectorScore
import FormalDP.Papers.FiniteSample.VectorMean
import FormalDP.Probability.UniformInterval
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-! The joint prior and conditional sign-column law. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Interval ProbabilityTheory

namespace FormalDP

variable {m : ℕ}

private def clipSignMean (t : ℝ) : ℝ := max (-1) (min 1 t)

private theorem clipSignMean_abs_le (t : ℝ) : |clipSignMean t| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clipSignMean_eq (t : ℝ) (ht : |t| ≤ 1) : clipSignMean t = t := by
  have h := abs_le.mp ht
  unfold clipSignMean
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem clipSignMean_measurable : Measurable clipSignMean := by
  unfold clipSignMean
  exact measurable_const.max (measurable_const.min measurable_id)

private theorem bernoulliSignColumnMass_meas (c : Fin m → Bool) :
    Measurable (fun t => bernoulliSignColumnMass t c) := by
  unfold bernoulliSignColumnMass
  apply Finset.measurable_fun_prod
  intro i hi
  change Measurable (fun t : ℝ => (1 + (if c i then 1 else -1) * t) / 2)
  fun_prop

private theorem bernoulliSignColumnMass_nonneg' (t : ℝ) (ht : |t| ≤ 1) (c : Fin m → Bool) :
    0 ≤ bernoulliSignColumnMass t c := by
  unfold bernoulliSignColumnMass
  apply Finset.prod_nonneg
  intro i hi
  change 0 ≤ (1 + (if c i then 1 else -1) * t) / 2
  cases c i <;> simp <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]

private def vectorPriorSignColumnKernel (m : ℕ) : Kernel ℝ (Fin m → Bool) where
  toFun := fun t => iidLaw (bernoulliSignLaw (clipSignMean t) (clipSignMean_abs_le t)) m
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    let s := (Set.toFinite A).toFinset
    have hs : (s : Set (Fin m → Bool)) = A := by simp [s]
    rw [← hs]
    simp_rw [← sum_measure_singleton, bernoulliSignColumnLaw_singleton]
    exact Finset.measurable_fun_sum _ fun c _ =>
      ((bernoulliSignColumnMass_meas c).comp clipSignMean_measurable).ennreal_ofReal

private instance vectorPriorSignColumnKernel_markov (m : ℕ) :
    IsMarkovKernel (vectorPriorSignColumnKernel m) := ⟨fun t => by
  change IsProbabilityMeasure (iidLaw (bernoulliSignLaw (clipSignMean t) (clipSignMean_abs_le t)) m)
  infer_instance⟩

/-- Draw a uniform parameter, then sample a whole sign column from that parameter. -/
def vectorPriorSignColumnLaw (m : ℕ) : Measure (ℝ × (Fin m → Bool)) :=
  uniformHalfLaw ⊗ₘ vectorPriorSignColumnKernel m

instance vectorPriorSignColumnLaw_probability (m : ℕ) :
    IsProbabilityMeasure (vectorPriorSignColumnLaw m) := by
  unfold vectorPriorSignColumnLaw
  infer_instance

private theorem vectorPriorSignColumnLaw_ae (m : ℕ) :
    ∀ᵐ z ∂vectorPriorSignColumnLaw m, z.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
  Measure.ae_compProd_of_ae_fst (vectorPriorSignColumnKernel m) measurableSet_Icc
    (by simpa only [neg_div] using uniformHalfLaw_ae_mem_Icc)

private theorem finiteSignColumn_integrable (μ : Measure (Fin m → Bool)) [IsFiniteMeasure μ]
    (g : (Fin m → Bool) → ℝ) : Integrable g μ := by
  apply (integrable_const (∑ c : Fin m → Bool, ‖g c‖)).mono'
    (measurable_of_finite _).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun c =>
    Finset.single_le_sum (fun u _ => norm_nonneg (g u)) (Finset.mem_univ c))

private theorem vectorPriorSignColumnLaw_integrable (F : ℝ × (Fin m → Bool) → ℝ) (hF : Measurable F)
    (hc : ∀ c, ContinuousOn (fun t => F (t, c)) (Icc (-1 / 2 : ℝ) (1 / 2))) :
    Integrable F (vectorPriorSignColumnLaw m) := by
  have hbd (c : Fin m → Bool) : BddAbove ((fun t => ‖F (t, c)‖) '' Icc (-1 / 2 : ℝ) (1 / 2)) :=
    isCompact_Icc.bddAbove_image (hc c).norm
  choose C hC using hbd
  let b := ∑ c : Fin m → Bool, max 0 (C c)
  apply (integrable_const b).mono' hF.aestronglyMeasurable
  filter_upwards [vectorPriorSignColumnLaw_ae m] with z hz
  exact (hC z.2 ⟨z.1, hz, rfl⟩).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun c _ => le_max_left _ _) (Finset.mem_univ z.2)))

/-- Integral under the actual prior/output-column experiment, using the
finite column probabilities and the unit-length uniform prior. -/
theorem vectorPriorSignColumnLaw_integral (F : ℝ × (Fin m → Bool) → ℝ) (hF : Measurable F)
    (hc : ∀ c, ContinuousOn (fun t => F (t, c)) (Icc (-1 / 2 : ℝ) (1 / 2))) :
    (∫ z, F z ∂vectorPriorSignColumnLaw m) =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ c, bernoulliSignColumnMass t c * F (t, c) := by
  have hI := vectorPriorSignColumnLaw_integrable F hF hc
  rw [vectorPriorSignColumnLaw, Measure.integral_compProd hI]
  calc
    _ = ∫ t, ∑ c : Fin m → Bool, bernoulliSignColumnMass t c * F (t, c) ∂uniformHalfLaw := by
      apply integral_congr_ae
      filter_upwards [uniformHalfLaw_ae_mem_Icc] with t ht
      have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [integral_fintype (finiteSignColumn_integrable _ _)]
      apply Finset.sum_congr rfl
      intro c hc
      change (iidLaw (bernoulliSignLaw (clipSignMean t) (clipSignMean_abs_le t)) m).real {c} * F (t, c) = _
      rw [measureReal_def, bernoulliSignColumnLaw_singleton, clipSignMean_eq t habs,
        ENNReal.toReal_ofReal (bernoulliSignColumnMass_nonneg' t habs c)]
    _ = _ := by
      rw [uniformHalfLaw, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      simp only [neg_div]

/-- The coordinate shared-score identity under the actual joint probability
law rather than the explicit finite-sum expansion. -/
theorem vectorPriorSignColumnLaw_sharedScore (a : (Fin m → Bool) → ℝ) :
    (∫ z, ∑ i, ((1 / 4 - z.1 ^ 2) / (1 - z.1 ^ 2)) *
      (a z.2 - z.1) * ((if z.2 i then 1 else -1) - z.1) ∂vectorPriorSignColumnLaw m) =
      2 * ∫ z, z.1 * a z.2 ∂vectorPriorSignColumnLaw m := by
  let F (z : ℝ × (Fin m → Bool)) :=
    ∑ i, ((1 / 4 - z.1 ^ 2) / (1 - z.1 ^ 2)) * (a z.2 - z.1) *
      ((if z.2 i then 1 else -1) - z.1)
  let G (z : ℝ × (Fin m → Bool)) := z.1 * a z.2
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro c
    change Measurable (fun t : ℝ =>
      ∑ i, ((1 / 4 - t ^ 2) / (1 - t ^ 2)) * (a c - t) * ((if c i then 1 else -1) - t))
    fun_prop
  have hG : Measurable G := measurable_fst.mul ((measurable_of_finite a).comp measurable_snd)
  have hFc (c : Fin m → Bool) : ContinuousOn (fun t => F (t, c)) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    change ContinuousOn (fun t : ℝ => ∑ i, ((1 / 4 - t ^ 2) / (1 - t ^ 2)) *
      (a c - t) * ((if c i then 1 else -1) - t)) _
    have hw : ContinuousOn (fun t : ℝ => (1 / 4 - t ^ 2) / (1 - t ^ 2))
        (Icc (-1 / 2 : ℝ) (1 / 2)) := by
      apply ContinuousOn.div₀ (by fun_prop) (by fun_prop)
      intro t ht
      have hs : 0 ≤ (t + 1 / 2) * (1 / 2 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
      exact ne_of_gt (by nlinarith)
    exact continuousOn_finsetSum _ fun i _ => (hw.mul (by fun_prop)).mul (by fun_prop)
  have hGc (c : Fin m → Bool) : ContinuousOn (fun t => G (t, c)) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    dsimp [G]
    fun_prop
  change (∫ z, F z ∂vectorPriorSignColumnLaw m) = 2 * ∫ z, G z ∂vectorPriorSignColumnLaw m
  rw [vectorPriorSignColumnLaw_integral F hF hFc, vectorPriorSignColumnLaw_integral G hG hGc]
  convert bernoulliSignColumn_sharedScore a using 2
  · funext t
    dsimp [F]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · apply intervalIntegral.integral_congr
    intro t ht
    dsimp [G]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring


/-- Independent prior-and-column draws produce the complete latent sign experiment. -/
def vectorPriorSignMatrixLaw (d m : ℕ) : Measure (Fin d → ℝ × (Fin m → Bool)) :=
  Measure.pi (fun _ : Fin d => vectorPriorSignColumnLaw m)

instance vectorPriorSignMatrixLaw_probability (d m : ℕ) :
    IsProbabilityMeasure (vectorPriorSignMatrixLaw d m) := by
  unfold vectorPriorSignMatrixLaw
  infer_instance

private theorem vectorPriorSignMatrixLaw_integrable_at {d : ℕ} (j : Fin d)
    (F : ℝ → (Fin d → Fin m → Bool) → ℝ) (hF : ∀ c, Measurable (fun t => F t c))
    (hc : ∀ c, ContinuousOn (fun t => F t c) (Icc (-1 / 2 : ℝ) (1 / 2))) :
    Integrable (fun z : Fin d → ℝ × (Fin m → Bool) => F (z j).1 (fun i => (z i).2))
      (vectorPriorSignMatrixLaw d m) := by
  let I := Fin d → ℝ × (Fin m → Bool)
  let C := Fin d → Fin m → Bool
  let ν := vectorPriorSignColumnLaw m
  let μ := vectorPriorSignMatrixLaw d m
  let β := fun z : I => fun i => (z i).2
  let f := fun (c : C) (z : I) => F (z j).1 c
  have hβ : Measurable β :=
    Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hp : MeasurePreserving (fun z : I => z j) μ ν :=
    measurePreserving_eval (fun _ : Fin d => ν) j
  have hif (c : C) : Integrable (f c) μ := by
    have hi := vectorPriorSignColumnLaw_integrable (fun z : ℝ × (Fin m → Bool) => F z.1 c)
      ((hF c).comp measurable_fst) (fun _ => hc c)
    exact hp.integrable_comp_of_integrable hi
  let g := fun c : C => {z | β z = c}.indicator (f c)
  have hg (c : C) : Integrable (g c) μ :=
    (hif c).indicator (hβ (measurableSet_singleton c))
  have hsum := integrable_finsetSum (μ := μ) (Finset.univ : Finset C) (fun c _ => hg c)
  apply hsum.congr
  refine Filter.Eventually.of_forall fun z => ?_
  change (∑ c : C, g c z) = F (z j).1 (β z)
  rw [Finset.sum_eq_single (β z)]
  · simp [g, f, β]
  · intro c hc hne
    exact Set.indicator_of_notMem (by exact Ne.symm hne) _
  · simp

/-- A coordinate's score identity in the actual full product prior. The
readout depends on the complete latent sign matrix, as needed for the
conditional expectation of an output from any randomized mechanism. -/
theorem vectorPriorSignMatrixLaw_coordinate_sharedScore {d : ℕ} (j : Fin (d + 1))
    (a : (Fin (d + 1) → Fin m → Bool) → ℝ) :
    (∫ z, ∑ i, ((1 / 4 - (z j).1 ^ 2) / (1 - (z j).1 ^ 2)) *
      (a (fun l => (z l).2) - (z j).1) * ((if (z j).2 i then 1 else -1) - (z j).1)
      ∂vectorPriorSignMatrixLaw (d + 1) m) =
      2 * ∫ z, (z j).1 * a (fun l => (z l).2) ∂vectorPriorSignMatrixLaw (d + 1) m := by
  let A := ℝ × (Fin m → Bool)
  let I := Fin (d + 1) → A
  let J := Fin d → A
  let C := Fin (d + 1) → Fin m → Bool
  let ν := vectorPriorSignColumnLaw m
  let μ := vectorPriorSignMatrixLaw (d + 1) m
  let ρ := Measure.pi (fun _ : Fin d => ν)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => A) j
  have he : MeasurePreserving e μ (ν.prod ρ) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => ν) j
  let f := fun t (c : C) => ∑ i, ((1 / 4 - t ^ 2) / (1 - t ^ 2)) *
    (a c - t) * ((if c j i then 1 else -1) - t)
  let g := fun t (c : C) => t * a c
  let F := fun z : I => f (z j).1 (fun i => (z i).2)
  let G := fun z : I => g (z j).1 (fun i => (z i).2)
  have hf (c : C) : Measurable (fun t => f t c) := by dsimp [f]; fun_prop
  have hg (c : C) : Measurable (fun t => g t c) := by dsimp [g]; fun_prop
  have hFc (c : C) : ContinuousOn (fun t => f t c) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    unfold f
    have hw : ContinuousOn (fun t : ℝ => (1 / 4 - t ^ 2) / (1 - t ^ 2))
        (Icc (-1 / 2 : ℝ) (1 / 2)) := by
      apply ContinuousOn.div₀ (by fun_prop) (by fun_prop)
      intro t ht
      have hs : 0 ≤ (t + 1 / 2) * (1 / 2 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
      exact ne_of_gt (by nlinarith)
    exact continuousOn_finsetSum _ fun i _ => (hw.mul (by fun_prop)).mul (by fun_prop)
  have hGc (c : C) : ContinuousOn (fun t => g t c) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    dsimp [g]
    fun_prop
  have hF : Integrable F μ := vectorPriorSignMatrixLaw_integrable_at j f hf hFc
  have hG : Integrable G μ := vectorPriorSignMatrixLaw_integrable_at j g hg hGc
  have hFF : Integrable (fun q : A × J => F (e.symm q)) (ν.prod ρ) :=
    (he.symm e).integrable_comp_of_integrable hF
  have hGG : Integrable (fun q : A × J => G (e.symm q)) (ν.prod ρ) :=
    (he.symm e).integrable_comp_of_integrable hG
  change (∫ z, F z ∂μ) = 2 * ∫ z, G z ∂μ
  rw [← (he.symm e).integral_comp' F, ← (he.symm e).integral_comp' G,
    integral_prod_symm _ hFF, integral_prod_symm _ hGG, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  let a' (c : Fin m → Bool) := a (fun i => ((e.symm ((0, c), r)) i).2)
  have hj (w : A) : e.symm (w, r) j = w := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hc (w : A) :
      (fun i => ((e.symm (w, r)) i).2) = fun i => ((e.symm ((0, w.2), r)) i).2 := by
    funext i
    have h : ∀ l : Fin (d + 1), (e.symm (w, r) l).2 = (e.symm ((0, w.2), r) l).2 := by
      rw [Fin.forall_iff_succAbove j]
      constructor
      · rw [hj, hj]
      · intro t
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact h i
  have hF' (z : A) : F (e.symm (z, r)) = ∑ i, ((1 / 4 - z.1 ^ 2) / (1 - z.1 ^ 2)) *
      (a' z.2 - z.1) * ((if z.2 i then 1 else -1) - z.1) := by
    have ha := congrArg a (hc z)
    dsimp only [F, f, a']
    simp only [ha, hj]
  have hG' (z : A) : G (e.symm (z, r)) = z.1 * a' z.2 := by
    have ha := congrArg a (hc z)
    dsimp only [G, g, a']
    simp only [ha, hj]
  simp_rw [hF', hG']
  exact vectorPriorSignColumnLaw_sharedScore a'


/-- Summing the actual coordinate identities gives the shared matrix score. -/
theorem vectorPriorSignMatrixLaw_sharedScore {d : ℕ}
    (a : (Fin (d + 1) → Fin m → Bool) → E (d + 1)) :
    (∑ j : Fin (d + 1), ∫ z, ∑ i,
      ((1 / 4 - (z j).1 ^ 2) / (1 - (z j).1 ^ 2)) *
        (a (fun l => (z l).2) j - (z j).1) * ((if (z j).2 i then 1 else -1) - (z j).1)
      ∂vectorPriorSignMatrixLaw (d + 1) m) =
      2 * ∑ j : Fin (d + 1), ∫ z, (z j).1 * a (fun l => (z l).2) j
        ∂vectorPriorSignMatrixLaw (d + 1) m := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => vectorPriorSignMatrixLaw_coordinate_sharedScore j (fun c => a c j)

private theorem vectorPriorSignColumnLaw_parameter_integrable (m : ℕ) :
    Integrable (fun z : ℝ × (Fin m → Bool) => z.1 ^ 2) (vectorPriorSignColumnLaw m) :=
  vectorPriorSignColumnLaw_integrable _ (measurable_fst.pow_const _) (fun _ => (continuous_pow 2).continuousOn)

private theorem vectorPriorSignColumnLaw_parameter_secondMoment (m : ℕ) :
    (∫ z : ℝ × (Fin m → Bool), z.1 ^ 2 ∂vectorPriorSignColumnLaw m) = 1 / 12 := by
  have hI := vectorPriorSignColumnLaw_parameter_integrable m
  rw [vectorPriorSignColumnLaw, Measure.integral_compProd hI]
  simpa only [integral_const, probReal_univ, one_smul] using uniformHalfLaw_integral_sq

/-- The independent uniform coordinates have squared Euclidean moment d/12. -/
theorem vectorPriorSignMatrixLaw_parameter_secondMoment (d m : ℕ) :
    (∫ z : Fin d → ℝ × (Fin m → Bool),
      ‖(WithLp.toLp 2 (fun j => (z j).1) : E d)‖ ^ 2 ∂vectorPriorSignMatrixLaw d m) = (d : ℝ) / 12 := by
  let ν := vectorPriorSignColumnLaw m
  let μ := vectorPriorSignMatrixLaw d m
  let F := fun z : ℝ × (Fin m → Bool) => z.1 ^ 2
  have hp (j : Fin d) : MeasurePreserving (fun z : Fin d → ℝ × (Fin m → Bool) => z j) μ ν :=
    measurePreserving_eval (fun _ : Fin d => ν) j
  have hI (j : Fin d) : Integrable (fun z : Fin d → ℝ × (Fin m → Bool) => F (z j)) μ :=
    (hp j).integrable_comp_of_integrable (vectorPriorSignColumnLaw_parameter_integrable m)
  have hm (j : Fin d) : (∫ z : Fin d → ℝ × (Fin m → Bool), F (z j) ∂μ) = 1 / 12 := by
    have h := integral_map
      (μ := μ) (φ := fun z : Fin d → ℝ × (Fin m → Bool) => z j)
      (f := F) (hp j).measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable F (μ.map (fun z => z j)))
    rw [(hp j).map_eq] at h
    exact h.symm.trans (vectorPriorSignColumnLaw_parameter_secondMoment m)
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  change (∫ z : Fin d → ℝ × (Fin m → Bool), ∑ j, F (z j) ∂μ) = _
  rw [integral_finsetSum _ (fun j _ => hI j)]
  simp [hm, nsmul_eq_mul, div_eq_mul_inv]


/-- The uniform parameter law of the latent product-prior experiment. -/
def vectorScoreParameterLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => uniformHalfLaw)

instance vectorScoreParameterLaw_probability (d : ℕ) :
    IsProbabilityMeasure (vectorScoreParameterLaw d) := by
  unfold vectorScoreParameterLaw
  infer_instance

/-- Conditional on the parameter, columns are independent sign samples. -/
def vectorScoreColumnsKernel (d m : ℕ) : Kernel (Fin d → ℝ) (Fin d → Fin m → Bool) where
  toFun := fun t => Measure.pi (fun j : Fin d => vectorPriorSignColumnKernel m (t j))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    let s := (Set.toFinite A).toFinset
    have hs : (s : Set (Fin d → Fin m → Bool)) = A := by simp [s]
    rw [← hs]
    simp_rw [← sum_measure_singleton, Measure.pi_singleton]
    apply Finset.measurable_fun_sum
    intro c hc
    apply Finset.measurable_fun_prod
    intro j hj
    exact ((vectorPriorSignColumnKernel m).measurable_coe (measurableSet_singleton (c j))).comp
      (measurable_pi_apply j)

instance vectorScoreColumnsKernel_markov (d m : ℕ) : IsMarkovKernel (vectorScoreColumnsKernel d m) :=
  ⟨fun t => by change IsProbabilityMeasure (Measure.pi (fun j : Fin d => vectorPriorSignColumnKernel m (t j)))
               infer_instance⟩

private theorem bounded_lintegral_pi_mul {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : Fin d → ℝ → ℝ≥0∞) (hFm : ∀ j, Measurable (F j))
    (hF1 : ∀ j t, F j t ≤ 1) :
    (∫⁻ t : Fin d → ℝ, ∏ j, F j (t j) ∂Measure.pi (fun _ : Fin d => μ)) =
      ∏ j, ∫⁻ t, F j t ∂μ := by
  let f := fun j t => (F j t).toReal
  have hf₀ (j : Fin d) (t : ℝ) : 0 ≤ f j t := ENNReal.toReal_nonneg
  have hf₁ (j : Fin d) (t : ℝ) : f j t ≤ 1 := by
    simpa only [f, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hF1 j t)
  have hfi (j : Fin d) : Integrable (f j) μ :=
    (integrable_const (1 : ℝ)).mono' (hFm j).ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hf₀ j t)]; exact hf₁ j t)
  let R := Measure.pi (fun _ : Fin d => μ)
  let T := fun t : Fin d → ℝ => ∏ j, f j (t j)
  have hT₀ (t : Fin d → ℝ) : 0 ≤ T t := Finset.prod_nonneg fun j _ => hf₀ j (t j)
  have hT₁ (t : Fin d → ℝ) : T t ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => hf₀ j (t j)) (fun j _ => hf₁ j (t j))
  have hTm : Measurable T := Finset.measurable_fun_prod _ fun j _ =>
    ((hFm j).ennreal_toReal.comp (measurable_pi_apply j))
  have hTi : Integrable T R :=
    (integrable_const (1 : ℝ)).mono' hTm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hT₀ t)]; exact hT₁ t)
  have hfo (j : Fin d) (t : ℝ) : ENNReal.ofReal (f j t) = F j t :=
    ENNReal.ofReal_toReal (ne_of_lt ((hF1 j t).trans_lt ENNReal.one_lt_top))
  have hTo (t : Fin d → ℝ) : ENNReal.ofReal (T t) = ∏ j, F j (t j) := by
    unfold T
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hf₀ j (t j))]
    simp only [hfo]
  simp_rw [← hTo]
  rw [← ofReal_integral_eq_lintegral_ofReal hTi (Filter.Eventually.of_forall hT₀)]
  change ENNReal.ofReal (∫ t : Fin d → ℝ, ∏ j, f j (t j) ∂R) = _
  rw [integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg (hf₀ j))]
  apply Finset.prod_congr rfl
  intro j hj
  rw [ofReal_integral_eq_lintegral_ofReal (hfi j) (Filter.Eventually.of_forall (hf₀ j))]
  simp only [hfo]

/-- Conditioning the full latent prior on theta yields exactly the product sign
experiment. This identifies the prior-by-column representation used for the
differentiation with the parameter-then-record representation used for privacy. -/
theorem vectorPriorSignMatrixLaw_eq_conditional_columns (d m : ℕ) :
    ((vectorScoreParameterLaw d) ⊗ₘ vectorScoreColumnsKernel d m).map
      (fun z : (Fin d → ℝ) × (Fin d → Fin m → Bool) => fun j => (z.1 j, z.2 j)) =
      vectorPriorSignMatrixLaw d m := by
  let X := Fin d → ℝ
  let Y := Fin d → Fin m → Bool
  let F : X × Y → Fin d → ℝ × (Fin m → Bool) := fun z j => (z.1 j, z.2 j)
  have hF : Measurable F := Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  change ((vectorScoreParameterLaw d) ⊗ₘ vectorScoreColumnsKernel d m).map F =
    Measure.pi (fun _ : Fin d => vectorPriorSignColumnLaw m)
  symm
  apply Measure.pi_eq
  intro A hA
  let s (t : X) (j : Fin d) : Set (Fin m → Bool) := (fun c => (t j, c)) ⁻¹' A j
  have hS (t : X) (j : Fin d) : MeasurableSet (s t j) := measurable_prodMk_left (hA j)
  have hSec (t : X) : (Prod.mk t) ⁻¹' (F ⁻¹' Set.univ.pi A) = Set.univ.pi (s t) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, F, s]
    constructor
    · intro h
      exact Set.mem_pi.2 (fun j _ => h j)
    · intro h j
      exact Set.mem_pi.1 h j (Set.mem_univ j)
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hA),
    Measure.compProd_apply (hF (MeasurableSet.univ_pi hA))]
  simp_rw [hSec]
  change (∫⁻ t : X, Measure.pi (fun j : Fin d => vectorPriorSignColumnKernel m (t j)) (Set.univ.pi (s t))
    ∂vectorScoreParameterLaw d) = _
  simp_rw [Measure.pi_pi]
  let G (j : Fin d) (t : ℝ) := vectorPriorSignColumnKernel m t ((Prod.mk t) ⁻¹' A j)
  have hG (j : Fin d) : Measurable (G j) := Kernel.measurable_kernel_prodMk_left (hA j)
  have hG1 (j : Fin d) (t : ℝ) : G j t ≤ 1 := by
    unfold G
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  change (∫⁻ t : X, ∏ j, G j (t j) ∂Measure.pi (fun _ : Fin d => uniformHalfLaw)) =
    ∏ j, vectorPriorSignColumnLaw m (A j)
  rw [bounded_lintegral_pi_mul uniformHalfLaw G hG hG1]
  apply Finset.prod_congr rfl
  intro j hj
  rw [vectorPriorSignColumnLaw, Measure.compProd_apply (hA j)]


private def vectorPriorSignBitKernel : Kernel ℝ Bool :=
  (vectorPriorSignColumnKernel 1).map (fun x => x 0)

private instance : IsMarkovKernel vectorPriorSignBitKernel := by
  exact Kernel.IsMarkovKernel.map _ (measurable_pi_apply 0)

private theorem vectorPriorSignBitKernel_apply (t : ℝ) :
    vectorPriorSignBitKernel t = bernoulliSignLaw (clipSignMean t) (clipSignMean_abs_le t) := by
  rw [vectorPriorSignBitKernel, Kernel.map_apply _ (measurable_pi_apply 0)]
  exact iidLaw_coordinate _ (0 : Fin 1)

/-- A single full sign record under the given conditional mean vector. -/
def vectorScoreRowLaw {d : ℕ} (t : Fin d → ℝ) : Measure (Fin d → Bool) :=
  Measure.pi (fun j : Fin d => vectorPriorSignBitKernel (t j))

instance vectorScoreRowLaw_probability {d : ℕ} (t : Fin d → ℝ) : IsProbabilityMeasure (vectorScoreRowLaw t) := by
  unfold vectorScoreRowLaw
  infer_instance

/-- A row with valid means has the product of the corresponding Bernoulli signs. -/
theorem vectorScoreRowLaw_eq_bernoulliPi {d : ℕ} (t : Fin d → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    vectorScoreRowLaw t = Measure.pi (fun j : Fin d => bernoulliSignLaw (t j) (ht j)) := by
  unfold vectorScoreRowLaw
  simp only [vectorPriorSignBitKernel_apply, clipSignMean_eq _ (ht _)]

/-- Conditional on theta, rows are iid sign vectors. -/
def vectorScoreRowsKernel (d m : ℕ) : Kernel (Fin d → ℝ) (Dataset (Fin d → Bool) m) where
  toFun := fun t => iidLaw (vectorScoreRowLaw t) m
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    let s := (Set.toFinite A).toFinset
    have hs : (s : Set (Dataset (Fin d → Bool) m)) = A := by simp [s]
    rw [← hs]
    simp_rw [← sum_measure_singleton, iidLaw, vectorScoreRowLaw, Measure.pi_singleton]
    apply Finset.measurable_fun_sum
    intro U hU
    apply Finset.measurable_fun_prod
    intro i hi
    apply Finset.measurable_fun_prod
    intro j hj
    exact (vectorPriorSignBitKernel.measurable_coe (measurableSet_singleton (U i j))).comp
      (measurable_pi_apply j)

instance vectorScoreRowsKernel_markov (d m : ℕ) : IsMarkovKernel (vectorScoreRowsKernel d m) :=
  ⟨fun t => by change IsProbabilityMeasure (iidLaw (vectorScoreRowLaw t) m); infer_instance⟩

/-- Transposing the actual iid row experiment recovers the conditional
column law, including all record-level adjacency used by privacy. -/
theorem vectorScoreRowsKernel_map_columns (d m : ℕ) (t : Fin d → ℝ) :
    ((vectorScoreRowsKernel d m) t).map (fun U i j => U j i) = (vectorScoreColumnsKernel d m) t := by
  apply Measure.ext_of_singleton
  intro C
  let tr := fun (U : Dataset (Fin d → Bool) m) (j : Fin d) (i : Fin m) => U i j
  have hpre : tr ⁻¹' {C} = {fun i j => C j i} := by
    ext U
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i j
      exact congrFun (congrFun h j) i
    · rintro rfl
      rfl
  change (Measure.map tr (iidLaw (vectorScoreRowLaw t) m)) {C} =
    (Measure.pi (fun j : Fin d => vectorPriorSignColumnKernel m (t j))) {C}
  rw [Measure.map_apply (measurable_of_finite tr) (measurableSet_singleton C), hpre]
  have hcol (j : Fin d) : vectorPriorSignColumnKernel m (t j) =
      iidLaw (bernoulliSignLaw (clipSignMean (t j)) (clipSignMean_abs_le (t j))) m := rfl
  simp only [hcol, iidLaw, Measure.pi_singleton, vectorScoreRowLaw, vectorPriorSignBitKernel_apply]
  change (∏ i : Fin m, ∏ j : Fin d, bernoulliSignLaw (clipSignMean (t j))
      (clipSignMean_abs_le (t j)) {C j i}) =
    ∏ j : Fin d, ∏ i : Fin m, bernoulliSignLaw (clipSignMean (t j))
      (clipSignMean_abs_le (t j)) {C j i}
  exact Finset.prod_comm


/-- The centered sign score of a single record in a fixed direction. -/
def vectorSignRowDirectionalScore {d : ℕ} (t : Fin d → ℝ) (u : E d) (x : Fin d → Bool) : ℝ :=
  ∑ j, u j * ((if x j then 1 else -1) - t j)

private theorem vectorScoreSign_mean {t : ℝ} (ht : |t| ≤ 1) :
    (∫ x : Bool, (if x then (1 : ℝ) else -1) ∂bernoulliSignLaw t ht) = t := by
  rw [bernoulliSignLaw, integral_bernoulliMeasure]
  simp only [bernoulliSignParameter, if_true, Bool.false_eq_true, if_false, smul_eq_mul]
  ring

private theorem vectorScoreSign_variance {t : ℝ} (ht : |t| ≤ 1) :
    (∫ x : Bool, ((if x then (1 : ℝ) else -1) - t) ^ 2 ∂bernoulliSignLaw t ht) = 1 - t ^ 2 := by
  rw [bernoulliSignLaw, integral_bernoulliMeasure]
  simp only [bernoulliSignParameter, if_true, Bool.false_eq_true, if_false, smul_eq_mul]
  ring

/-- Conditional on theta, the exact target mean of a full sign observation. -/
theorem vectorScoreRowLaw_mean {d : ℕ} (t : Fin d → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    (∫ x, vectorSignRecordValue x ∂vectorScoreRowLaw t) = (WithLp.toLp 2 t : E d) := by
  have hi : Integrable vectorSignRecordValue (vectorScoreRowLaw t) :=
    (integrable_const (Real.sqrt d)).mono' (measurable_of_finite _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (vectorSignRecordValue_norm x).le)
  ext j
  have hcoe : (∫ x, vectorSignRecordValue x ∂vectorScoreRowLaw t) j =
      ∫ x, vectorSignRecordValue x j ∂vectorScoreRowLaw t :=
    ((EuclideanSpace.proj j).integral_comp_comm hi).symm
  rw [hcoe]
  simp_rw [vectorSignRecordValue_apply]
  let P : Fin d → Measure Bool := fun j => vectorPriorSignBitKernel (t j)
  have hP := measurePreserving_eval P j
  have he := integral_map (μ := vectorScoreRowLaw t) (φ := fun x : Fin d → Bool => x j)
    (f := fun b : Bool => if b then (1 : ℝ) else -1) hP.measurable.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable
  rw [show (vectorScoreRowLaw t).map (fun x => x j) = P j from hP.map_eq] at he
  have hbit : P j = bernoulliSignLaw (t j) (ht j) := by
    change vectorPriorSignBitKernel (t j) = _
    rw [vectorPriorSignBitKernel_apply]
    simp only [clipSignMean_eq (t j) (ht j)]
  rw [← he, hbit]
  exact vectorScoreSign_mean (ht j)

/-- Fresh-row independence gives zero mean and directional second moment at
most the squared length of the direction. -/
theorem vectorScoreRowLaw_directionalMoments {d : ℕ} (t : Fin d → ℝ)
    (ht : ∀ j, |t j| ≤ 1) (u : E d) :
    (∫ x, vectorSignRowDirectionalScore t u x ∂vectorScoreRowLaw t) = 0 ∧
      (∫ x, (vectorSignRowDirectionalScore t u x) ^ 2 ∂vectorScoreRowLaw t) ≤ ‖u‖ ^ 2 := by
  let P : Fin d → Measure Bool := fun j => vectorPriorSignBitKernel (t j)
  let Q := vectorScoreRowLaw t
  let a := fun j (b : Bool) => u j * ((if b then 1 else -1) - t j)
  let f := fun j (x : Fin d → Bool) => a j (x j)
  have hp (j : Fin d) : MeasurePreserving (fun x : Fin d → Bool => x j) Q (P j) :=
    measurePreserving_eval P j
  have hP (j : Fin d) : P j = bernoulliSignLaw (t j) (ht j) := by
    change vectorPriorSignBitKernel (t j) = _
    rw [vectorPriorSignBitKernel_apply]
    simp only [clipSignMean_eq (t j) (ht j)]
  have hm (j : Fin d) : Measurable (f j) := measurable_of_finite _
  have hF (j : Fin d) : MemLp (f j) 2 Q := by
    refine MemLp.of_bound (hm j).aestronglyMeasurable (2 * ‖u j‖) (Filter.Eventually.of_forall fun x => ?_)
    change ‖u j * ((if x j then 1 else -1) - t j)‖ ≤ 2 * ‖u j‖
    have hx : |(if x j then (1 : ℝ) else -1) - t j| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      have hsgn : |if x j then (1 : ℝ) else -1| = 1 := by cases x j <;> simp
      rw [hsgn]
      linarith [ht j]
    rw [norm_mul, Real.norm_eq_abs ((if x j then 1 else -1) - t j), mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have he (j : Fin d) (r : ℕ) : (∫ x, f j x ^ r ∂Q) =
      ∫ b : Bool, a j b ^ r ∂bernoulliSignLaw (t j) (ht j) := by
    have hh := integral_map (μ := Q) (φ := fun x : Fin d → Bool => x j)
      (f := fun b => a j b ^ r) (hp j).measurable.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable
    rw [(hp j).map_eq, hP] at hh
    exact hh.symm
  have h0 (j : Fin d) : (∫ x, f j x ∂Q) = 0 := by
    have hh := he j 1
    simp only [pow_one] at hh
    rw [hh]
    dsimp [a]
    rw [integral_const_mul, bernoulliSignLaw, integral_bernoulliMeasure]
    simp only [bernoulliSignParameter, if_true, Bool.false_eq_true, if_false, smul_eq_mul]
    ring
  have h2 (j : Fin d) : (∫ x, f j x ^ 2 ∂Q) = (u j) ^ 2 * (1 - (t j) ^ 2) := by
    rw [he]
    simp only [a, mul_pow]
    rw [integral_const_mul, vectorScoreSign_variance]
  constructor
  · change (∫ x, ∑ j, f j x ∂Q) = 0
    rw [integral_finsetSum _ (fun i _ => (hF i).integrable (by norm_num))]
    simp [h0]
  · change (∫ x, (∑ j, f j x) ^ 2 ∂Q) ≤ _
    have hInd : iIndepFun (fun j (x : Fin d → Bool) => x j) Q :=
      iIndepFun_pi (μ := P) (fun _ => aemeasurable_id)
    have hInd' : iIndepFun f Q :=
      hInd.comp a (fun _ => measurable_of_finite _)
    rw [independent_centered_sum_second_moment f hF hInd' h0 Finset.univ]
    simp_rw [h2]
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun j _ => by
      nlinarith [mul_nonneg (sq_nonneg (u j)) (sq_nonneg (t j))]

section

variable {d : ℕ} {Y : Type*} [MeasurableSpace Y]

private abbrev ColumnMatrix (d m : ℕ) := Fin d → Fin m → Bool
private abbrev LatentPrior (d m : ℕ) := Fin d → ℝ × (Fin m → Bool)
private def scorePriorColumns (z : LatentPrior d m) : ColumnMatrix d m := fun j => (z j).2

private theorem scorePriorColumns_measurable : Measurable (scorePriorColumns (d := d) (m := m)) :=
  Measurable.of_eval (fun j => measurable_snd.comp (measurable_pi_apply j))

/-- The actual joint experiment obtained by applying a Markov kernel to the
inspected columns. Its independence from the latent parameter is built in. -/
def vectorPriorSignOutputLaw (K : Kernel (ColumnMatrix d m) Y) [IsMarkovKernel K] :
    Measure (LatentPrior d m × Y) :=
  vectorPriorSignMatrixLaw d m ⊗ₘ K.comap scorePriorColumns scorePriorColumns_measurable

instance vectorPriorSignOutputLaw_probability (K : Kernel (ColumnMatrix d m) Y)
    [IsMarkovKernel K] : IsProbabilityMeasure (vectorPriorSignOutputLaw K) := by
  unfold vectorPriorSignOutputLaw
  infer_instance

/-- The centered sign score summed down one column, including the prior weight. -/
def vectorPriorSignCoordinateCoefficient (j : Fin d) (z : LatentPrior d m) : ℝ :=
  ((1 / 4 - (z j).1 ^ 2) / (1 - (z j).1 ^ 2)) *
    ∑ i, ((if (z j).2 i then (1 : ℝ) else -1) - (z j).1)

private theorem vectorPriorSignCoordinateCoefficient_measurable (j : Fin d) :
    Measurable (vectorPriorSignCoordinateCoefficient (m := m) j) := by
  let t := fun z : LatentPrior d m => (z j).1
  have ht : Measurable t := measurable_fst.comp (measurable_pi_apply j)
  have hs (i : Fin m) : Measurable (fun z : LatentPrior d m => (if (z j).2 i then (1 : ℝ) else -1)) :=
    (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else -1)).comp
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply j)))
  unfold vectorPriorSignCoordinateCoefficient
  exact ((measurable_const.sub (ht.pow_const _)).div (measurable_const.sub (ht.pow_const _))).mul
    (Finset.measurable_fun_sum _ fun i _ => (hs i).sub ht)

private theorem vectorPriorSignCoordinateCoefficient_abs_le (j : Fin d) (z : LatentPrior d m)
    (h : (z j).1 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |vectorPriorSignCoordinateCoefficient j z| ≤ 2 * m := by
  let t := (z j).1
  have hs : 0 ≤ (t + 1 / 2) * (1 / 2 - t) := by
    dsimp [t]
    exact mul_nonneg (by linarith [h.1]) (by linarith [h.2])
  have hw0 : 0 ≤ (1 / 4 - t ^ 2) / (1 - t ^ 2) := div_nonneg (by nlinarith) (by nlinarith)
  have hw1 : (1 / 4 - t ^ 2) / (1 - t ^ 2) ≤ 1 :=
    (div_le_one (by nlinarith : 0 < 1 - t ^ 2)).2 (by linarith)
  have htabs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hi (i : Fin m) : |(if (z j).2 i then (1 : ℝ) else -1) - t| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    have ht : |if (z j).2 i then (1 : ℝ) else -1| = 1 := by cases (z j).2 i <;> simp
    rw [ht]
    linarith
  have hsum : |∑ i, ((if (z j).2 i then (1 : ℝ) else -1) - t)| ≤ 2 * m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hi i)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
  unfold vectorPriorSignCoordinateCoefficient
  change |((1 / 4 - t ^ 2) / (1 - t ^ 2)) *
    ∑ i, ((if (z j).2 i then (1 : ℝ) else -1) - t)| ≤ _
  rw [abs_mul, abs_of_nonneg hw0]
  exact (mul_le_mul hw1 hsum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The shared-score identity after applying any randomized kernel with a
bounded real readout. It is time to use the randomized estimator itself. -/
theorem vectorPriorSignOutputLaw_coordinate_sharedScore (j : Fin (d + 1))
    (K : Kernel (ColumnMatrix (d + 1) m) Y) [IsMarkovKernel K]
    (b : Y → ℝ) (hb : Measurable b) {B : ℝ}
    (hbB : ∀ c, ∀ᵐ y ∂K c, |b y| ≤ B) :
    (∫ z, vectorPriorSignCoordinateCoefficient j z.1 * (b z.2 - (z.1 j).1) ∂vectorPriorSignOutputLaw K) =
      2 * ∫ z, (z.1 j).1 * b z.2 ∂vectorPriorSignOutputLaw K := by
  let X := LatentPrior (d + 1) m
  let ν := vectorPriorSignMatrixLaw (d + 1) m
  let K' := K.comap scorePriorColumns scorePriorColumns_measurable
  let μ := vectorPriorSignOutputLaw K
  let t := fun z : X => (z j).1
  let W := vectorPriorSignCoordinateCoefficient (m := m) j
  let F := fun z : X × Y => W z.1 * (b z.2 - t z.1)
  let G := fun z : X × Y => t z.1 * b z.2
  have ht : Measurable t := measurable_fst.comp (measurable_pi_apply j)
  have hW : Measurable W := vectorPriorSignCoordinateCoefficient_measurable j
  have hFm : Measurable F := (hW.comp measurable_fst).mul
    ((hb.comp measurable_snd).sub (ht.comp measurable_fst))
  have hGm : Measurable G := (ht.comp measurable_fst).mul (hb.comp measurable_snd)
  have htAE : ∀ᵐ z ∂ν, t z ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have hp := measurePreserving_eval (fun _ : Fin (d + 1) => vectorPriorSignColumnLaw m) j
    exact hp.quasiMeasurePreserving.ae (vectorPriorSignColumnLaw_ae m)
  have htJ : ∀ᵐ z ∂μ, t z.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
    Measure.ae_compProd_of_ae_fst K' (ht measurableSet_Icc) htAE
  have hbJ : ∀ᵐ z ∂μ, |b z.2| ≤ B := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_le ((continuous_abs.measurable.comp hb).comp measurable_snd) measurable_const)
    exact Filter.Eventually.of_forall fun z => hbB (scorePriorColumns z)
  have hF : Integrable F μ := by
    refine (integrable_const (2 * (m : ℝ) * (B + 1 / 2))).mono' hFm.aestronglyMeasurable ?_
    filter_upwards [htJ, hbJ] with z hz hzb
    change t z.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) at hz
    have ha : |t z.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
    rw [Real.norm_eq_abs, show F z = W z.1 * (b z.2 - t z.1) from rfl, abs_mul]
    exact mul_le_mul (vectorPriorSignCoordinateCoefficient_abs_le j z.1 hz)
      ((abs_sub _ _).trans (add_le_add hzb ha)) (abs_nonneg _) (by positivity)
  have hG : Integrable G μ := by
    refine (integrable_const (1 / 2 * B)).mono' hGm.aestronglyMeasurable ?_
    filter_upwards [htJ, hbJ] with z hz hzb
    change t z.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) at hz
    have ha : |t z.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
    rw [Real.norm_eq_abs, show G z = t z.1 * b z.2 from rfl, abs_mul]
    exact mul_le_mul ha hzb (abs_nonneg _) (by norm_num)
  let a (c : ColumnMatrix (d + 1) m) := ∫ y, b y ∂K c
  have hbI (c : ColumnMatrix (d + 1) m) : Integrable b (K c) := by
    refine (integrable_const B).mono' hb.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hbB c
  have hF' (z : X) : (∫ y, F (z, y) ∂K' z) =
      W z * (a (scorePriorColumns z) - t z) := by
    change (∫ y, W z * (b y - t z) ∂K (scorePriorColumns z)) = _
    rw [integral_const_mul, integral_sub (hbI _) (integrable_const _), integral_const]
    simp [a]
  have hG' (z : X) : (∫ y, G (z, y) ∂K' z) = t z * a (scorePriorColumns z) := by
    change (∫ y, t z * b y ∂K (scorePriorColumns z)) = _
    rw [integral_const_mul]
  change Integrable F (ν ⊗ₘ K') at hF
  change Integrable G (ν ⊗ₘ K') at hG
  change (∫ z, F z ∂(ν ⊗ₘ K')) = 2 * ∫ z, G z ∂(ν ⊗ₘ K')
  rw [Measure.integral_compProd hF, Measure.integral_compProd hG]
  simp_rw [hF', hG']
  have he : (fun z : X => W z * (a (scorePriorColumns z) - t z)) =
      (fun z : X => ∑ i, ((1 / 4 - (z j).1 ^ 2) / (1 - (z j).1 ^ 2)) *
        (a (fun l => (z l).2) - (z j).1) * ((if (z j).2 i then 1 else -1) - (z j).1)) := by
    funext z
    dsimp [W, vectorPriorSignCoordinateCoefficient, t, scorePriorColumns]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [he]
  exact vectorPriorSignMatrixLaw_coordinate_sharedScore j a

end


/-- Full product prior expressed as a parameter and an iid row sample. -/
theorem vectorPriorSignMatrixLaw_eq_conditional_rows (d m : ℕ) :
    (vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m).map
      (fun z : (Fin d → ℝ) × Dataset (Fin d → Bool) m => fun j => (z.1 j, fun i => z.2 i j)) =
      vectorPriorSignMatrixLaw d m := by
  let tr := fun (U : Dataset (Fin d → Bool) m) (j : Fin d) (i : Fin m) => U i j
  let p := fun (z : (Fin d → ℝ) × (Fin d → Fin m → Bool)) (j : Fin d) => (z.1 j, z.2 j)
  have htr : Measurable tr := measurable_of_finite _
  have hp : Measurable p := Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  have hmap : (vectorScoreRowsKernel d m).map tr = vectorScoreColumnsKernel d m := by
    ext t A hA
    rw [Kernel.map_apply _ htr, vectorScoreRowsKernel_map_columns]
  change (vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m).map (p ∘ Prod.map id tr) = _
  rw [← Measure.map_map hp (measurable_id.prodMap htr), ← Measure.compProd_map htr, hmap]
  exact vectorPriorSignMatrixLaw_eq_conditional_columns d m

section RowOutputTransport

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}

private theorem compProd_map_comap_first {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (K : Kernel B Y) [IsSFiniteKernel K]
    (f : A → B) (hf : Measurable f) :
    (μ ⊗ₘ K.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ K := by
  ext E hE
  have hmap : Measurable (Prod.map f (id : Y → Y)) := hf.prodMap measurable_id
  rw [Measure.map_apply hmap hE, Measure.compProd_apply (hmap hE), Measure.compProd_apply hE,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := K) hE) hf]
  rfl

/-- The full joint distribution of uniform parameter, actual iid records and
private output, represented in the column coordinates used for the score. -/
theorem vectorPriorSignOutputLaw_eq_rows_output (M : Mechanism (Fin d → Bool) Y m) :
    ((vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) ⊗ₘ
      M.kernel.comap Prod.snd measurable_snd).map
        (fun z : ((Fin d → ℝ) × Dataset (Fin d → Bool) m) × Y =>
          ((fun j => (z.1.1 j, fun i => z.1.2 i j)), z.2)) =
        vectorPriorSignOutputLaw (M.kernel.comap (fun (C : Fin d → Fin m → Bool) i j => C j i)
          (measurable_of_finite _)) := by
  let R := (Fin d → ℝ) × Dataset (Fin d → Bool) m
  let C := Fin d → ℝ × (Fin m → Bool)
  let p : R → C := fun z j => (z.1 j, fun i => z.2 i j)
  have hp : Measurable p := by
    apply Measurable.of_eval
    intro j
    refine ((measurable_pi_apply j).comp measurable_fst).prodMk ?_
    exact (measurable_of_finite (fun (S : Dataset (Fin d → Bool) m) i => S i j)).comp measurable_snd
  let K : Kernel C Y := (M.kernel.comap (fun (C : Fin d → Fin m → Bool) i j => C j i)
    (measurable_of_finite _)).comap scorePriorColumns scorePriorColumns_measurable
  have hK : K.comap p hp = M.kernel.comap Prod.snd measurable_snd := by
    ext z B hB
    rfl
  change
    (((vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) ⊗ₘ
      M.kernel.comap Prod.snd measurable_snd).map (Prod.map p id)) =
      vectorPriorSignMatrixLaw d m ⊗ₘ K
  rw [← hK, compProd_map_comap_first _ K p hp, vectorPriorSignMatrixLaw_eq_conditional_rows]

end RowOutputTransport

/-- The weight multiplying each coordinate of the shared estimation error. -/
def vectorScorePriorWeight (t : ℝ) : ℝ := (1 / 4 - t ^ 2) / (1 - t ^ 2)

/-- On the prior's support, the weight is nonnegative and at most one. -/
theorem vectorScorePriorWeight_mem_Icc {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    vectorScorePriorWeight t ∈ Icc (0 : ℝ) 1 := by
  have hs : 0 ≤ (t + 1 / 2) * (1 / 2 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  constructor
  · unfold vectorScorePriorWeight
    exact div_nonneg (by nlinarith) (by nlinarith)
  · unfold vectorScorePriorWeight
    exact (div_le_one (by nlinarith : 0 < 1 - t ^ 2)).2 (by linarith)

/-- Shared weighted estimation error in Euclidean coordinates. -/
def vectorScoreWeightedError {d : ℕ} (t : Fin d → ℝ) (y : E d) : E d :=
  WithLp.toLp 2 (fun j => vectorScorePriorWeight (t j) * (y j - t j))

theorem vectorScoreWeightedError_measurable (d : ℕ) :
    Measurable (fun z : (Fin d → ℝ) × E d => vectorScoreWeightedError z.1 z.2) := by
  unfold vectorScoreWeightedError
  apply (euclideanCoordinateEquiv d).measurable.comp
  apply Measurable.of_eval
  intro j
  have ht : Measurable (fun z : (Fin d → ℝ) × E d => z.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hy : Measurable (fun z : (Fin d → ℝ) × E d => z.2 j) :=
    (EuclideanSpace.proj j).continuous.measurable.comp measurable_snd
  have hw : Measurable vectorScorePriorWeight := by unfold vectorScorePriorWeight; fun_prop
  exact (hw.comp ht).mul (hy.sub ht)

/-- The error weight cannot enlarge the Euclidean squared error. -/
theorem vectorScoreWeightedError_norm_sq_le {d : ℕ} (t : Fin d → ℝ)
    (ht : ∀ j, t j ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (y : E d) :
    ‖vectorScoreWeightedError t y‖ ^ 2 ≤ ‖y - WithLp.toLp 2 t‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro j hj
  have hw := vectorScorePriorWeight_mem_Icc (ht j)
  change (vectorScorePriorWeight (t j) * (y j - t j)) ^ 2 ≤ (y j - t j) ^ 2
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_one₀ hw.1 hw.2) (sq_nonneg _)).trans_eq ?_
  exact one_mul _

/-- The centered matrix of the actual observed rows, as a Euclidean linear map. -/
def vectorScoreSampleOperator {d n : ℕ} (t : Fin d → ℝ) (S : Dataset (Fin d → Bool) n) :
    E d →L[ℝ] E n :=
  vectorCenteredSignOperator t (fun ij => S ij.1 ij.2)

theorem vectorScoreSampleOperator_measurable (d n : ℕ) :
    Measurable (fun z : (Fin d → ℝ) × Dataset (Fin d → Bool) n =>
      vectorScoreSampleOperator z.1 z.2) := by
  apply measurable_from_prod_countable_left
  intro S
  let e := (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm.trans LinearMap.toContinuousLinearMap
  have hc : Continuous e := e.toContinuousLinearEquiv.continuous
  have hD : Continuous (fun t : Fin d → ℝ => fun (i : Fin n) (j : Fin d) =>
      (if S i j then (1 : ℝ) else -1) - t j) :=
    continuous_pi (fun i => continuous_pi (fun j => continuous_const.sub (continuous_apply j)))
  exact (hc.comp hD).measurable

/-- Each row of the operator computes the corresponding centered directional score. -/
theorem vectorScoreSampleOperator_apply {d n : ℕ} (t : Fin d → ℝ)
    (S : Dataset (Fin d → Bool) n) (a : E d) (i : Fin n) :
    (vectorScoreSampleOperator t S a) i = vectorSignRowDirectionalScore t a (S i) := by
  let e := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M : Matrix (Fin n) (Fin d) ℝ := fun i j => (if S i j then 1 else -1) - t j
  have hM : rectangularOperatorMatrix (vectorScoreSampleOperator t S) = M := by
    change e (e.symm M) = M
    rw [e.apply_symm_apply]
  have h := congrFun (rectangularOperatorMatrix_mulVec (vectorScoreSampleOperator t S) a) i
  rw [hM] at h
  unfold vectorSignRowDirectionalScore
  change (∑ j, M i j * a j) = _ at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The independent record law is the same product of individual signs used
by the spectral moment bound. -/
theorem vectorScoreRowLaw_iid_map_entries {d : ℕ} (n : ℕ) (t : Fin d → ℝ)
    (ht : ∀ j, |t j| ≤ 1) :
    (iidLaw (vectorScoreRowLaw t) n).map
        (fun S : Dataset (Fin d → Bool) n => fun ij : Fin n × Fin d => S ij.1 ij.2) =
      vectorSignMatrixLaw n t ht := by
  apply Measure.ext_of_singleton
  intro C
  let f (S : Dataset (Fin d → Bool) n) (ij : Fin n × Fin d) := S ij.1 ij.2
  have hpre : f ⁻¹' {C} = {fun (i : Fin n) (j : Fin d) => C (i, j)} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i j
      exact congrFun h (i, j)
    · rintro rfl
      funext ij
      rcases ij with ⟨i, j⟩
      rfl
  change ((iidLaw (vectorScoreRowLaw t) n).map f) {C} = _
  rw [Measure.map_apply (measurable_of_finite f) (measurableSet_singleton _), hpre]
  simp only [iidLaw, vectorScoreRowLaw, vectorSignMatrixLaw, Measure.pi_singleton,
    vectorPriorSignBitKernel_apply, Fintype.prod_prod_type, clipSignMean_eq _ (ht _)]

/-- The integrated actual centered row operator has spectral second moment
at most 80 times the sum of the sample and output dimensions. -/
theorem vectorScoreSampleOperator_secondMoment_le (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    (∫⁻ z, ENNReal.ofReal (‖vectorScoreSampleOperator z.1 z.2‖ ^ 2)
        ∂(vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d n)) ≤
      ENNReal.ofReal (80 * ((d : ℝ) + n)) := by
  have hm : Measurable (fun z : (Fin d → ℝ) × Dataset (Fin d → Bool) n =>
      ENNReal.ofReal (‖vectorScoreSampleOperator z.1 z.2‖ ^ 2)) :=
    ((vectorScoreSampleOperator_measurable d n).norm.pow_const _).ennreal_ofReal
  rw [Measure.lintegral_compProd (μ := vectorScoreParameterLaw d) (κ := vectorScoreRowsKernel d n) hm]
  have ht (j : Fin d) : ∀ᵐ t ∂vectorScoreParameterLaw d, |t j| ≤ 1 := by
    have hp := measurePreserving_eval (fun _ : Fin d => uniformHalfLaw) j
    filter_upwards [hp.quasiMeasurePreserving.ae uniformHalfLaw_ae_mem_Icc] with t ht
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htAll : ∀ᵐ t ∂vectorScoreParameterLaw d, ∀ j, |t j| ≤ 1 := ae_all_iff.mpr ht
  refine (lintegral_mono_ae (g := fun _ : Fin d → ℝ => ENNReal.ofReal (80 * ((d : ℝ) + n))) ?_).trans_eq ?_
  · filter_upwards [htAll] with t ht
    let f := fun C : (Fin n × Fin d) → Bool => ‖vectorCenteredSignOperator t C‖ ^ 2
    have hf : Measurable f := measurable_of_finite _
    have hi : Integrable f (vectorSignMatrixLaw n t ht) := by
      refine (integrable_const (∑ C : (Fin n × Fin d) → Bool, f C)).mono' hf.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun C => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (fun C' _ => sq_nonneg ‖vectorCenteredSignOperator t C'‖)
        (Finset.mem_univ C)
    change (∫⁻ S : Dataset (Fin d → Bool) n, ENNReal.ofReal (f (fun ij => S ij.1 ij.2))
        ∂iidLaw (vectorScoreRowLaw t) n) ≤ ENNReal.ofReal (80 * ((d : ℝ) + n))
    rw [← lintegral_map hf.ennreal_ofReal (measurable_of_finite _),
      vectorScoreRowLaw_iid_map_entries n t ht,
      ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (vectorCenteredSignOperator_secondMoment_le hd hn t ht)
  · simp


section DirectRowIdentity

/-- Shared-score integration by parts directly in the actual latent parameter,
iid dataset, and output experiment of a private vector estimator. -/
theorem vectorScoreRowExperiment_coordinate_sharedScore {d n : ℕ} (j : Fin (d + 1))
    (M : Mechanism (Fin (d + 1) → Bool) (E (d + 1)) n)
    (hY : ∀ S, ∀ᵐ y ∂M.kernel S, |y j| ≤ 1) :
    let P := (vectorScoreParameterLaw (d + 1) ⊗ₘ vectorScoreRowsKernel (d + 1) n) ⊗ₘ
      M.kernel.comap Prod.snd measurable_snd
    (∫ z, (vectorScorePriorWeight (z.1.1 j) *
        ∑ i, ((if z.1.2 i j then 1 else -1) - z.1.1 j)) * (z.2 j - z.1.1 j) ∂P) =
      2 * ∫ z, z.1.1 j * z.2 j ∂P := by
  let S := Dataset (Fin (d + 1) → Bool) n
  let T := Fin (d + 1) → ℝ
  let C := Fin (d + 1) → Fin n → Bool
  let B := (T × S) × E (d + 1)
  let V := (Fin (d + 1) → ℝ × (Fin n → Bool)) × E (d + 1)
  let P := (vectorScoreParameterLaw (d + 1) ⊗ₘ vectorScoreRowsKernel (d + 1) n) ⊗ₘ
      M.kernel.comap Prod.snd measurable_snd
  let f : B → V := fun z => ((fun j => (z.1.1 j, fun i => z.1.2 i j)), z.2)
  let K : Kernel C (E (d + 1)) := M.kernel.comap
    (fun (C : Fin (d + 1) → Fin n → Bool) i j => C j i) (measurable_of_finite _)
  let y := fun z : E (d + 1) => z j
  let D := fun z : V => vectorPriorSignCoordinateCoefficient j z.1 * (y z.2 - (z.1 j).1)
  let G := fun z : V => (z.1 j).1 * y z.2
  have hy : Measurable y := (EuclideanSpace.proj j).continuous.measurable
  have hY' (C : C) : ∀ᵐ z ∂K C, |y z| ≤ 1 := hY _
  have hf : Measurable f := by
    apply Measurable.prodMk _ measurable_snd
    apply Measurable.of_eval
    intro l
    have hθ : Measurable (fun z : B => z.1.1 l) :=
      (measurable_pi_apply l).comp (measurable_fst.comp measurable_fst)
    have hS : Measurable (fun z : B => fun i => z.1.2 i l) :=
      (measurable_of_finite (fun (U : S) i => U i l)).comp (measurable_snd.comp measurable_fst)
    exact hθ.prodMk hS
  have hθ : Measurable (fun z : V => (z.1 j).1) :=
    measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)
  have hD : Measurable D :=
    ((vectorPriorSignCoordinateCoefficient_measurable j).comp measurable_fst).mul
      ((hy.comp measurable_snd).sub hθ)
  have hG : Measurable G := hθ.mul (hy.comp measurable_snd)
  have hTransport : P.map f = vectorPriorSignOutputLaw K := vectorPriorSignOutputLaw_eq_rows_output M
  have h := vectorPriorSignOutputLaw_coordinate_sharedScore j K y hy hY'
  change (∫ z, D z ∂vectorPriorSignOutputLaw K) = 2 * ∫ z, G z ∂vectorPriorSignOutputLaw K at h
  rw [← hTransport, integral_map hf.aemeasurable hD.aestronglyMeasurable,
    integral_map hf.aemeasurable hG.aestronglyMeasurable] at h
  exact h

end DirectRowIdentity

end FormalDP
