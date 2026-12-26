import FormalDP.Papers.FiniteSample.VectorUpper
import FormalDP.Papers.FiniteSample.VectorScorePrior
import FormalDP.Papers.FiniteSample.VectorScoreComparison
import FormalDP.Probability.GaussianTanhMean
import FormalDP.PrivateStatistics.ReplicatedRelease
import FormalDP.Statistics.Models.GaussianSignRelease
import FormalDP.Probability.UniformPMF
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Gaussian type populations, their risks, and the independent type-score factor. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP

/-- After a type has been independently refreshed, the old Gaussian type
supplies the same scalar tail factor in every output-dependent direction.
The multiplier vanishes when the direction is zero. -/
theorem vectorTypeScore_independentGaussian_tailFactor {B : Type*} [MeasurableSpace B]
    {d : ℕ} (μ : Measure B) [IsProbabilityMeasure μ]
    (T : ℝ) (u : B → E d) (hu : Measurable u)
    (f : B → ℝ) (hf : Integrable f μ) (hzero : ∀ b, u b = 0 → f b = 0) :
    (∫ z : B × E d, f z.1 * standardNormalHingeStein T
        ⟪‖u z.1‖⁻¹ • u z.1, z.2⟫ ∂(μ.prod (stdGaussian (E d)))) =
      (∫ b, f b ∂μ) * (gaussianReal 0 1).real (Set.Ioi T) := by
  let v (b : B) := ‖u b‖⁻¹ • u b
  have hv : Measurable v := hu.norm.inv.smul hu
  let g : B × E d → ℝ := fun z => f z.1 * standardNormalHingeStein T ⟪v z.1, z.2⟫
  have hweight : Measurable (fun z : B × E d => standardNormalHingeStein T ⟪v z.1, z.2⟫) :=
    (continuous_standardNormalHingeStein T).measurable.comp ((hv.comp measurable_fst).inner measurable_snd)
  have hfp : Integrable (fun z : B × E d => f z.1) (μ.prod (stdGaussian (E d))) := by
    let h := measurePreserving_fst (μ := μ) (ν := stdGaussian (E d))
    exact (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hG : Integrable g (μ.prod (stdGaussian (E d))) := by
    refine hfp.mono (hfp.aestronglyMeasurable.mul hweight.aestronglyMeasurable) ?_
    apply Filter.Eventually.of_forall
    intro z
    have hw := standardNormalHingeStein_bounds T ⟪v z.1, z.2⟫
    change ‖f z.1 * standardNormalHingeStein T ⟪v z.1, z.2⟫‖ ≤ ‖f z.1‖
    rw [norm_mul, Real.norm_of_nonneg hw.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hw.2
  change (∫ z, g z ∂(μ.prod (stdGaussian (E d)))) = _
  rw [integral_prod g hG, ← integral_mul_const]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro b
  change (∫ y, f b * standardNormalHingeStein T ⟪v b, y⟫ ∂stdGaussian (E d)) = _
  rw [integral_const_mul]
  by_cases hz : u b = 0
  · simp [hzero b hz]
  · have hv1 : ‖v b‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    rw [stdGaussian_hingeStein_integral T _ hv1]

variable {d m n : ℕ}

/-- The mean of one type at the given location and Gaussian perturbation. -/
def vectorGaussianTypeMean (θ z : E d) : E d :=
  WithLp.toLp 2 (fun j : Fin d => Real.tanh (θ j + z j))

private theorem vectorGaussianTypeMean_measurable (θ : E d) :
    Measurable (vectorGaussianTypeMean θ) := by
  apply (euclideanCoordinateEquiv d).measurable.comp
  apply Measurable.of_eval
  intro j
  have htanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  exact htanh.measurable.comp
    (measurable_const.add ((EuclideanSpace.proj j).continuous.measurable))

private theorem vectorGaussianTypeMean_norm (θ z : E d) :
    ‖vectorGaussianTypeMean θ z‖ ≤ Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg (vectorGaussianTypeMean θ z)), EuclideanSpace.real_norm_sq_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ j : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_tanh_lt_one _).le
    _ = d := by simp

/-- The conditional mean averaged over the Gaussian type perturbation. -/
def vectorGaussianTypeCenterMean (θ : E d) : E d :=
  ∫ z, vectorGaussianTypeMean θ z ∂stdGaussian (E d)

/-- Each center coordinate is the Gaussian-smoothed hyperbolic tangent. -/
theorem vectorGaussianTypeCenterMean_apply (θ : E d) (j : Fin d) :
    vectorGaussianTypeCenterMean θ j = standardNormalTanhMean (θ j) := by
  have hi : Integrable (vectorGaussianTypeMean θ) (stdGaussian (E d)) :=
    Integrable.of_bound (vectorGaussianTypeMean_measurable θ).aestronglyMeasurable (Real.sqrt d)
      (Filter.Eventually.of_forall (vectorGaussianTypeMean_norm θ))
  change (EuclideanSpace.proj j) (∫ z, vectorGaussianTypeMean θ z ∂stdGaussian (E d)) = _
  rw [← (EuclideanSpace.proj j).integral_comp_comm hi]
  let f := fun u : ℝ => Real.tanh (θ j + u)
  have hf : Continuous f := by
    unfold f
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro u
    exact (Real.cosh_pos (θ j + u)).ne'
  change (∫ z : E d, f (z j) ∂stdGaussian (E d)) = _
  have hf' : Measurable (fun z : E d => f (z j)) :=
    hf.measurable.comp (EuclideanSpace.proj j).continuous.measurable
  rw [stdGaussian_eq_coordinateGaussian, coordinateGaussian, integral_map
    (euclideanCoordinateEquiv d).measurable.aemeasurable hf'.aestronglyMeasurable]
  have hm := measurePreserving_eval (fun i : Fin d => gaussianReal ((0 : E d) i) 1) j
  change (∫ x : Fin d → ℝ, f (x j) ∂Measure.pi (fun i : Fin d => gaussianReal ((0 : E d) i) 1)) = _
  rw [← integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable, hm.map_eq]
  rfl

/-- The central correlation of the actual Gaussian-smoothed target is
uniformly positive over the original center cube. -/
theorem vectorGaussianTypeCenterMean_inner_lower :
    ∃ c > (0 : ℝ), ∀ (d : ℕ) (θ : E d), (∀ j : Fin d, |θ j| ≤ 1 / 2) →
      c * ‖θ‖ ^ 2 ≤ ⟪θ, vectorGaussianTypeCenterMean θ⟫ := by
  obtain ⟨c, hc, h⟩ := exists_standardNormalTanhMean_mul_lower
  refine ⟨c, hc, ?_⟩
  intro d θ hθ
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]
  apply Finset.sum_le_sum
  intro i _
  simpa [vectorGaussianTypeCenterMean_apply, mul_comm] using h (θ i) (hθ i)

/-- One type supplies independent sign coordinates with the prescribed
coordinatewise natural parameters. -/
def vectorGaussianTypeRecordLaw (θ z : E d) : Measure (VectorSignRecord d) :=
  logisticSignProductLaw (fun j : Fin d => θ j + z j)

instance (θ z : E d) : IsProbabilityMeasure (vectorGaussianTypeRecordLaw θ z) := by
  unfold vectorGaussianTypeRecordLaw logisticSignProductLaw
  infer_instance

theorem vectorGaussianTypeRecordLaw_mean (θ z : E d) :
    (∫ x, vectorSignRecordValue x ∂vectorGaussianTypeRecordLaw θ z) = vectorGaussianTypeMean θ z := by
  apply PiLp.ext
  intro j
  change (EuclideanSpace.proj j) _ = Real.tanh (θ j + z j)
  have hi : Integrable (vectorSignRecordValue (d := d)) (vectorGaussianTypeRecordLaw θ z) :=
    Integrable.of_finite
  rw [← (EuclideanSpace.proj j).integral_comp_comm hi]
  let s : Bool → ℝ := logisticSignValue
  let p := logisticSignSuccess (θ j + z j)
  have h := (measurePreserving_eval (fun i : Fin d =>
    bernoulliMeasure true false (logisticSignSuccess (θ i + z i))) j).map_eq
  change (∫ x, s (x j) ∂vectorGaussianTypeRecordLaw θ z) = _
  rw [← integral_map (measurable_pi_apply j).aemeasurable (measurable_of_finite s).aestronglyMeasurable]
  change (∫ x, s x ∂(vectorGaussianTypeRecordLaw θ z).map (Function.eval j)) = _
  rw [show (vectorGaussianTypeRecordLaw θ z).map (Function.eval j) =
    bernoulliMeasure true false p from h, integral_bernoulliMeasure]
  simp [s, p, logisticSignValue, logisticSignSuccess]
  ring

/-- A record is sampled from a uniformly selected Gaussian type. -/
def vectorGaussianTypePopulation [NeZero m] (θ : E d) (H : Dataset (E d) m) :
    Measure (VectorSignRecord d) :=
  cellKernel (fun j : Fin m => vectorGaussianTypeRecordLaw θ (H j)) ∘ₘ
    (uniformOfFintype (Fin m)).toMeasure

instance [NeZero m] (θ : E d) (H : Dataset (E d) m) :
    IsProbabilityMeasure (vectorGaussianTypePopulation θ H) := by
  unfold vectorGaussianTypePopulation
  infer_instance

/-- The actual sign-mixture population mean equals the arithmetic average
of the latent type means. -/
theorem vectorGaussianTypePopulation_mean [NeZero m] (θ : E d) (H : Dataset (E d) m) :
    (∫ x, vectorSignRecordValue x ∂vectorGaussianTypePopulation θ H) =
      boundedVectorMean (vectorGaussianTypeMean θ) m H := by
  let Q (j : Fin m) := vectorGaussianTypeRecordLaw θ (H j)
  let ν := (uniformOfFintype (Fin m)).toMeasure
  let f : Fin m × VectorSignRecord d → E d := fun x => vectorSignRecordValue x.2
  have hf : Integrable f (ν ⊗ₘ cellKernel Q) := Integrable.of_finite
  change (∫ x, vectorSignRecordValue x ∂(cellKernel Q ∘ₘ ν)) = _
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  change (∫ x, f x ∂(ν ⊗ₘ cellKernel Q)) = _
  rw [Measure.integral_compProd hf]
  have hmean (j : Fin m) : (∫ x, f (j, x) ∂cellKernel Q j) = vectorGaussianTypeMean θ (H j) :=
    vectorGaussianTypeRecordLaw_mean θ (H j)
  simp_rw [hmean]
  rw [integral_fintype Integrable.of_finite, boundedVectorMean, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ν.real {i} = (m : ℝ)⁻¹ by
    rw [measureReal_def, show ν = (uniformOfFintype (Fin m)).toMeasure from rfl,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformOfFintype_apply,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]]

/-- Gaussian fluctuations of the actual mixture mean contribute at most
one squared-radius term divided by the number of independent types. -/
theorem vectorGaussianTypePopulation_mean_variance_le [NeZero m] (θ : E d) :
    let γ := stdGaussian (E d)
    let b := ∫ z, vectorGaussianTypeMean θ z ∂γ
    (∫⁻ H : Dataset (E d) m, ENNReal.ofReal
      (‖(∫ x, vectorSignRecordValue x ∂vectorGaussianTypePopulation θ H) - b‖ ^ 2)
        ∂iidLaw γ m) ≤ ENNReal.ofReal ((d : ℝ) / m) := by
  simp_rw [vectorGaussianTypePopulation_mean]
  have h := boundedVectorMean_sampling (vectorGaussianTypeMean θ) (vectorGaussianTypeMean_measurable θ)
    (Real.sqrt_nonneg (d : ℝ)) (vectorGaussianTypeMean_norm θ) (stdGaussian (E d))
    (Nat.pos_of_ne_zero (NeZero.ne m))
  rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at h

/-- Risk transfer from the actual conditional type mixture to its expectation
over the Gaussian perturbations. It holds for arbitrary Markov mechanisms. -/
theorem vectorGaussianTypePopulation_releaseRisk_le [NeZero m] (θ : E d)
    (M : Mechanism (VectorSignRecord d) (E d) n) (R : ℝ≥0∞)
    (hR : ∀ P : ProbabilityMeasure (VectorSignRecord d),
      mechanismRisk M (iidLaw (P : Measure (VectorSignRecord d)) n)
        (fun y => ENNReal.ofReal (‖y - ∫ x, vectorSignRecordValue x
          ∂(P : Measure (VectorSignRecord d))‖ ^ 2)) ≤ R) :
    let γ := stdGaussian (E d)
    let b := ∫ z, vectorGaussianTypeMean θ z ∂γ
    (∫⁻ H : Dataset (E d) m, mechanismRisk M (iidLaw (vectorGaussianTypePopulation θ H) n)
        (fun y => ENNReal.ofReal (‖y - b‖ ^ 2)) ∂iidLaw γ m) ≤
      2 * R + 2 * ENNReal.ofReal ((d : ℝ) / m) := by
  dsimp only
  let γ := stdGaussian (E d)
  let b := ∫ z, vectorGaussianTypeMean θ z ∂γ
  let a := boundedVectorMean (vectorGaussianTypeMean θ) m
  let L (v y : E d) := ENNReal.ofReal (‖y - v‖ ^ 2)
  have hL (v : E d) : Measurable (L v) := by dsimp [L]; fun_prop
  have hLin (H : Dataset (E d) m) :
      mechanismRisk M (iidLaw (vectorGaussianTypePopulation θ H) n) (L b) ≤
        2 * R + 2 * L b (a H) := by
    let P := vectorGaussianTypePopulation θ H
    have hP := hR (⟨P, inferInstance⟩ : ProbabilityMeasure (VectorSignRecord d))
    have hmean : (∫ x, vectorSignRecordValue x ∂P) = a H :=
      vectorGaussianTypePopulation_mean θ H
    change mechanismRisk M (iidLaw P n) (L (∫ x, vectorSignRecordValue x ∂P)) ≤ R at hP
    rw [hmean] at hP
    have hpoint (y : E d) : L b y ≤ 2 * L (a H) y + 2 * L b (a H) := by
      have hnorm : ‖y-b‖ ≤ ‖y-a H‖ + ‖a H-b‖ := by
        rw [← sub_add_sub_cancel y (a H) b]
        exact norm_add_le _ _
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
      have h := sq_nonneg (‖y-a H‖ - ‖a H-b‖)
      dsimp [L]
      have he (r : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (2*r) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      rw [he, he, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [hsq, h])
    rw [mechanismRisk_iidOutputLaw M P _ (hL b)]
    rw [mechanismRisk_iidOutputLaw M P _ (hL (a H))] at hP
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_add_left (measurable_const.fun_mul (hL (a H))),
      lintegral_const_mul _ (hL (a H)), lintegral_const, measure_univ, mul_one]
    exact add_le_add (mul_le_mul_right hP _) le_rfl
  refine (lintegral_mono hLin).trans ?_
  have hm : Measurable (fun H => L b (a H)) :=
    (hL b).comp (boundedVectorMean_measurable _ (vectorGaussianTypeMean_measurable θ) m)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hm]
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  have h := vectorGaussianTypePopulation_mean_variance_le (m := m) θ
  simp_rw [vectorGaussianTypePopulation_mean] at h
  exact h

/-- The sign coordinates grouped by row, preserving the index of each record. -/
def vectorGaussianTypeGroupSigns (a : Fin n × Fin d → Bool) : Dataset (VectorSignRecord d) n :=
  fun i k => a (i,k)

/-- Conditional on the actual latent Gaussian vectors and sampled labels,
the flattened signs regroup into independent typed rows. -/
theorem vectorGaussianTypeGroupSigns_law (θ : E d) (H : Dataset (E d) m)
    (g : Dataset (Fin m) n) :
    (gaussianTypeSignKernel
      (fun i : Fin n × Fin d => θ i.2) Prod.snd (g ∘ Prod.fst) H).map
      vectorGaussianTypeGroupSigns =
        Measure.pi (fun i : Fin n => vectorGaussianTypeRecordLaw θ (H (g i))) := by
  classical
  apply Measure.ext_of_singleton
  intro a
  let f : (Fin n × Fin d → Bool) → Dataset (VectorSignRecord d) n :=
    vectorGaussianTypeGroupSigns
  let s := fun i : Fin n × Fin d => a i.1 i.2
  have hf : Measurable f := measurable_of_finite f
  have he : f ⁻¹' {a} = {s} := by
    ext S
    change f S = a ↔ S = s
    constructor
    · intro h
      funext i
      exact congrFun (congrFun h i.1) i.2
    · rintro rfl
      rfl
  rw [Measure.map_apply hf (measurableSet_singleton a), he]
  change logisticSignProductLaw
    (gaussianTypeSignParameter (fun i : Fin n × Fin d => θ i.2) Prod.snd (g ∘ Prod.fst) H) {s} =
      Measure.pi (fun i : Fin n => vectorGaussianTypeRecordLaw θ (H (g i))) {a}
  simp only [logisticSignProductLaw, gaussianTypeSignParameter, Measure.pi_singleton,
    Function.comp_apply, vectorGaussianTypeRecordLaw]
  exact Fintype.prod_prod_type _

abbrev GaussianTypeContext (d m n : ℕ) := E d × Dataset (Fin m) n

def gaussianTypeCenter (b : GaussianTypeContext d m n) (i : Fin n × Fin d) : ℝ :=
  b.1 i.2

def gaussianTypeLabel (b : GaussianTypeContext d m n) (i : Fin n × Fin d) : Fin m :=
  b.2 i.1

theorem gaussianTypeLabel_measurable :
    Measurable (@gaussianTypeLabel d m n) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i.1).comp measurable_snd

theorem vectorTypeParameter_measurable :
    Measurable (fun q : GaussianTypeContext d m n × Dataset (E d) m =>
      gaussianTypeSignParameter (gaussianTypeCenter q.1) Prod.snd (gaussianTypeLabel q.1) q.2) := by
  apply Measurable.of_eval
  intro i
  have hθ : Measurable (fun q : GaussianTypeContext d m n × Dataset (E d) m => gaussianTypeCenter q.1 i) :=
    (EuclideanSpace.proj i.2).continuous.measurable.comp (measurable_fst.comp measurable_fst)
  have hH : Measurable (fun q : GaussianTypeContext d m n × Dataset (E d) m =>
      q.2 (gaussianTypeLabel q.1 i) i.2) := by
    let f : Dataset (E d) m × Fin m → ℝ := fun q => q.1 q.2 i.2
    have hf : Measurable f := by
      apply measurable_from_prod_countable_left
      intro j
      exact (EuclideanSpace.proj i.2).continuous.measurable.comp (measurable_pi_apply j)
    exact hf.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp
      (gaussianTypeLabel_measurable.comp measurable_fst)))
  exact hθ.add hH

/-- An outcome retains the center, type labels, Gaussian perturbations, signs, and release. -/
abbrev VectorGaussianSignOutcome (d m n : ℕ) (Y : Type*) :=
  GaussianTypeContext d m n × ((Dataset (E d) m × (Fin n × Fin d → Bool)) × Y)

def vectorGaussianTypeDirection {Y : Type*} (U : E d × Y → E d)
    (q : VectorGaussianSignOutcome d m n Y) : E d :=
  U (q.1.1, q.2.2)

def vectorGaussianTypeProjection {Y : Type*} (U : E d × Y → E d) (j : Fin m)
    (q : VectorGaussianSignOutcome d m n Y) : ℝ :=
  ⟪vectorGaussianTypeDirection U q, q.2.1.1 j⟫ / ‖vectorGaussianTypeDirection U q‖

def vectorGaussianTypeHingeWeight {Y : Type*} (T : ℝ) (U : E d × Y → E d) (j : Fin m)
    (q : VectorGaussianSignOutcome d m n Y) : ℝ :=
  standardNormalHingeStein T (vectorGaussianTypeProjection U j q)

def vectorGaussianTypeCenteredRow {Y : Type*} (q : VectorGaussianSignOutcome d m n Y)
    (i : Fin n) : E d :=
  vectorSignRecordValue (vectorGaussianTypeGroupSigns q.2.1.2 i) -
    vectorGaussianTypeMean q.1.1 (q.2.1.1 (q.1.2 i))

def vectorGaussianTypeRowScore {Y : Type*} (U : E d × Y → E d) (i : Fin n)
    (q : VectorGaussianSignOutcome d m n Y) : ℝ :=
  ⟪vectorGaussianTypeDirection U q, vectorGaussianTypeCenteredRow q i⟫

theorem vectorGaussianTypeDirection_measurable {Y : Type*} [MeasurableSpace Y]
    (U : E d × Y → E d) (hU : Measurable U) :
    Measurable (vectorGaussianTypeDirection (m := m) (n := n) U) :=
  hU.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

theorem vectorGaussianTypeProjection_measurable {Y : Type*} [MeasurableSpace Y]
    (U : E d × Y → E d) (hU : Measurable U) (j : Fin m) :
    Measurable (vectorGaussianTypeProjection (n := n) U j) := by
  have hV := vectorGaussianTypeDirection_measurable (m := m) (n := n) U hU
  have hH : Measurable (fun q : VectorGaussianSignOutcome d m n Y => q.2.1.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  exact (hV.inner hH).div hV.norm

theorem vectorGaussianTypeHingeWeight_measurable {Y : Type*} [MeasurableSpace Y]
    (T : ℝ) (U : E d × Y → E d) (hU : Measurable U) (j : Fin m) :
    Measurable (vectorGaussianTypeHingeWeight (n := n) T U j) :=
  (continuous_standardNormalHingeStein T).measurable.comp
    (vectorGaussianTypeProjection_measurable U hU j)

/-- The full experiment samples the uniform center, uniform labels, independent
Gaussian types, actual sign rows, and the output of the supplied mechanism. -/
def vectorGaussianSignExperimentLaw [NeZero m] {Y : Type*} [MeasurableSpace Y]
    (M : Mechanism (VectorSignRecord d) Y n) :
    Measure (VectorGaussianSignOutcome d m n Y) :=
  ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)).prod (replicatedLabelLaw m n) ⊗ₘ
    gaussianTypeSignFamily gaussianTypeCenter Prod.snd gaussianTypeLabel vectorTypeParameter_measurable
      (M.kernel.comap vectorGaussianTypeGroupSigns (measurable_of_finite _))

instance [NeZero m] {Y : Type*} [MeasurableSpace Y] (M : Mechanism (VectorSignRecord d) Y n) :
    IsProbabilityMeasure (vectorGaussianSignExperimentLaw (m := m) M) := by
  haveI : IsProbabilityMeasure ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)) :=
    (Measure.isProbabilityMeasure_map_iff (euclideanCoordinateEquiv d).measurable.aemeasurable).mpr inferInstance
  unfold vectorGaussianSignExperimentLaw
  infer_instance

/-- The exact Gaussian tail-transfer identity in the full two-level
experiment for an arbitrary record mechanism, including zero directions. -/
theorem vectorGaussianSignExperiment_tailTransfer [NeZero m] {Y : Type*} [MeasurableSpace Y]
    (M : Mechanism (VectorSignRecord d) Y n) (T : ℝ) (j : Fin m)
    (U : E d × Y → E d) (hU : Measurable U) {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C) :
    let P := vectorGaussianSignExperimentLaw (m := m) M
    let v := fun q : GaussianTypeContext d m n × ((Dataset (E d) m × (Fin n × Fin d → Bool)) × Y) =>
      U (q.1.1, q.2.2)
    let z := fun q : GaussianTypeContext d m n × ((Dataset (E d) m × (Fin n × Fin d → Bool)) × Y) =>
      ⟪v q, q.2.1.1 j⟫ / ‖v q‖
    (∫ q, ‖v q‖ * (max 0 (z q - T) - ∫ x, max 0 (x - T) ∂gaussianReal 0 1) ∂P) =
      ∫ q, standardNormalHingeStein T (z q) *
        gaussianTypeSignScore (gaussianTypeCenter q.1) Prod.snd (gaussianTypeLabel q.1) j
          q.2.1.2 (v q) q.2.1.1 ∂P := by
  let ν := ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)).prod (replicatedLabelLaw m n)
  let K := M.kernel.comap vectorGaussianTypeGroupSigns (measurable_of_finite _)
  haveI : IsProbabilityMeasure ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)) :=
    (Measure.isProbabilityMeasure_map_iff (euclideanCoordinateEquiv d).measurable.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let U' : GaussianTypeContext d m n × Y → E d := fun q => U (q.1.1, q.2)
  have hU' : Measurable U' := hU.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact gaussianTypeSignFamily_tailTransfer ν T gaussianTypeCenter Prod.snd gaussianTypeLabel j
    gaussianTypeLabel_measurable vectorTypeParameter_measurable K U' hU' (fun q => hC (q.1.1,q.2))

private theorem vectorGaussianTypeCenteredRow_measurable {Y : Type*} [MeasurableSpace Y]
    (i : Fin n) : Measurable (fun q : VectorGaussianSignOutcome d m n Y =>
      vectorGaussianTypeCenteredRow q i) := by
  apply (euclideanCoordinateEquiv d).measurable.comp
  apply Measurable.of_eval
  intro k
  let x : VectorGaussianSignOutcome d m n Y → ℝ := fun q =>
    gaussianTypeSignParameter (gaussianTypeCenter q.1) Prod.snd (gaussianTypeLabel q.1) q.2.1.1 (i,k)
  have hx : Measurable x := (measurable_pi_apply (i,k)).comp (vectorTypeParameter_measurable.comp
    (measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd))))
  have hs : Measurable (fun q : VectorGaussianSignOutcome d m n Y => logisticSignValue (q.2.1.2 (i,k))) :=
    (measurable_of_finite _ : Measurable logisticSignValue).comp ((measurable_pi_apply (i,k)).comp
      (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  change Measurable (fun q => logisticSignValue (q.2.1.2 (i,k)) - Real.tanh (x q))
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  exact hs.sub ((Real.continuous_sinh.measurable.comp hx).div (Real.continuous_cosh.measurable.comp hx))

theorem vectorGaussianSignExperiment_type_marginal [NeZero m] {Y : Type*} [MeasurableSpace Y]
    (M : Mechanism (VectorSignRecord d) Y n) :
    MeasurePreserving (fun q : VectorGaussianSignOutcome d m n Y => q.2.1.1)
      (vectorGaussianSignExperimentLaw M) (iidLaw (stdGaussian (E d)) m) := by
  let ν := ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)).prod (replicatedLabelLaw m n)
  let K := M.kernel.comap vectorGaussianTypeGroupSigns (measurable_of_finite _)
  let R := gaussianTypeSignFamily (m := m) gaussianTypeCenter Prod.snd gaussianTypeLabel
    vectorTypeParameter_measurable K
  let μ := iidLaw (stdGaussian (E d)) m
  haveI : IsProbabilityMeasure ((vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)) :=
    (Measure.isProbabilityMeasure_map_iff (euclideanCoordinateEquiv d).measurable.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hH : Measurable (fun q : VectorGaussianSignOutcome d m n Y => q.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  refine ⟨hH, ?_⟩
  ext A hA
  rw [vectorGaussianSignExperimentLaw, Measure.map_apply hH hA, Measure.compProd_apply (hA.preimage hH)]
  have hs (b : GaussianTypeContext d m n) :
      (R b) ((fun w : (Dataset (E d) m × (Fin n × Fin d → Bool)) × Y => w.1.1) ⁻¹' A) = μ A := by
    rw [show R = _ from rfl, gaussianTypeSignFamily_apply _ _ _ _ _ b]
    let Rb := (μ ⊗ₘ gaussianTypeSignKernel (gaussianTypeCenter b) Prod.snd (gaussianTypeLabel b)) ⊗ₘ
      K.comap Prod.snd measurable_snd
    change Rb ((Prod.fst ∘ Prod.fst) ⁻¹' A) = μ A
    rw [← Measure.map_apply (measurable_fst.comp measurable_fst) hA,
      ← Measure.map_map measurable_fst measurable_fst]
    change Rb.fst.fst A = μ A
    simp [Rb, Measure.fst_compProd]
  change (∫⁻ b, (R b) ((fun w : (Dataset (E d) m × (Fin n × Fin d → Bool)) × Y => w.1.1) ⁻¹' A)
    ∂ν) = μ A
  simp [hs]

private theorem vectorGaussianTypeSignScore_eq_rows {Y : Type*} (U : E d × Y → E d)
    (j : Fin m) (q : VectorGaussianSignOutcome d m n Y) :
    gaussianTypeSignScore (gaussianTypeCenter q.1) Prod.snd (gaussianTypeLabel q.1) j
      q.2.1.2 (vectorGaussianTypeDirection U q) q.2.1.1 =
      ∑ i, if q.1.2 i = j then vectorGaussianTypeRowScore U i q else 0 := by
  rw [gaussianTypeSignScore, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : q.1.2 i = j
  · simp only [gaussianTypeLabel, hi, if_true]
    rw [vectorGaussianTypeRowScore, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_comm, Real.inner_apply]
    rfl
  · simp [gaussianTypeLabel, hi]

set_option maxHeartbeats 750000 in
/-- Summing Gaussian tail transfer over types turns the large projections into
weighted row scores, with the contribution of the central projections bounded
by the actual second moment of the release direction. -/
theorem vectorGaussianSignExperiment_typeScores_le [NeZero m] {Y : Type*} [MeasurableSpace Y]
    (M : Mechanism (VectorSignRecord d) Y n) (T : ℝ) (hT : 0 ≤ T)
    (U : E d × Y → E d) (hU : Measurable U) {C r : ℝ}
    (hC : ∀ x, ‖U x‖ ≤ C) (hr : 0 ≤ r)
    (hr₂ : (∫⁻ q, ENNReal.ofReal (‖vectorGaussianTypeDirection U q‖ ^ 2)
      ∂vectorGaussianSignExperimentLaw (m := m) M) ≤ ENNReal.ofReal r) :
    let P := vectorGaussianSignExperimentLaw (m := m) M
    (∑ j : Fin m, ∫ q, ⟪vectorGaussianTypeDirection U q, q.2.1.1 j⟫ ∂P) ≤
      (m : ℝ) * (T+1) * Real.sqrt r +
        ∑ i : Fin n, ∫ q, vectorGaussianTypeHingeWeight T U (q.1.2 i) q *
          vectorGaussianTypeRowScore U i q ∂P := by
  dsimp only
  let P := vectorGaussianSignExperimentLaw (m := m) M
  let v := vectorGaussianTypeDirection (m := m) (n := n) U
  let c := ∫ x, max 0 (x - T) ∂gaussianReal 0 1
  let F (i : Fin n) (j : Fin m) q := if q.1.2 i = j then
    vectorGaussianTypeHingeWeight T U j q * vectorGaussianTypeRowScore U i q else (0 : ℝ)
  have hv := vectorGaussianTypeDirection_measurable (m := m) (n := n) U hU
  have hvb : ∀ q, ‖v q‖ ≤ C := fun q => hC _
  have hc := standardNormal_hinge_mean_le_one hT
  have hvi : Integrable (fun q => ‖v q‖) P := by
    apply Integrable.of_bound hv.norm.aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun q => by simpa using hvb q
  have hvm : (∫ q, ‖v q‖ ∂P) ≤ Real.sqrt r := by
    have h := abs_integral_le_sqrt_of_secondMoment (fun q => ‖v q‖) hv.norm hvi hr hr₂
    simpa only [abs_norm] using h
  have hf (i : Fin n) (j : Fin m) : Integrable (F i j) P := by
    have hl : Measurable (fun q : VectorGaussianSignOutcome d m n Y => q.1.2 i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have hmeas : Measurable (F i j) := (Measurable.ite (hl (measurableSet_singleton j))
      ((vectorGaussianTypeHingeWeight_measurable T U hU j).mul
        (hv.inner (vectorGaussianTypeCenteredRow_measurable i))) measurable_const)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (C * (2 * Real.sqrt d)) ?_
    refine Filter.Eventually.of_forall fun q => ?_
    have hC₀ := (norm_nonneg _).trans (hvb q)
    by_cases h : q.1.2 i = j
    · have hb : ‖vectorGaussianTypeCenteredRow q i‖ ≤ 2 * Real.sqrt d := by
        unfold vectorGaussianTypeCenteredRow
        calc
          _ ≤ _ := norm_sub_le _ _
          _ ≤ Real.sqrt d + Real.sqrt d := add_le_add (vectorSignRecordValue_norm _).le
            (vectorGaussianTypeMean_norm _ _)
          _ = _ := by ring
      obtain ⟨h₀,h₁⟩ : 0 ≤ vectorGaussianTypeHingeWeight T U j q ∧
          vectorGaussianTypeHingeWeight T U j q ≤ 1 :=
        standardNormalHingeStein_bounds T (vectorGaussianTypeProjection U j q)
      rw [show F i j q = _ from ite_eq_left h, norm_mul,
        Real.norm_of_nonneg h₀, Real.norm_eq_abs]
      calc
        _ ≤ 1 * |vectorGaussianTypeRowScore U i q| := mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
        _ = _ := one_mul _
        _ ≤ ‖v q‖ * ‖vectorGaussianTypeCenteredRow q i‖ := abs_real_inner_le_norm _ _
        _ ≤ _ := mul_le_mul (hvb q) hb (norm_nonneg _) hC₀
    · simpa [F, h] using mul_nonneg hC₀ (by positivity : 0 ≤ 2 * Real.sqrt (d : ℝ))
  have hsingle (j : Fin m) :
      (∫ q, ⟪v q, q.2.1.1 j⟫ ∂P) ≤ (T+1) * Real.sqrt r + ∑ i, ∫ q, F i j q ∂P := by
    let z := vectorGaussianTypeProjection (n := n) U j
    let H (q : VectorGaussianSignOutcome d m n Y) := q.2.1.1 j
    let g (q : VectorGaussianSignOutcome d m n Y) := ‖v q‖ * (max 0 (z q - T) - c)
    have hH : MeasurePreserving H P (stdGaussian (E d)) :=
      (measurePreserving_eval (fun _ : Fin m => stdGaussian (E d)) j).comp
        (vectorGaussianSignExperiment_type_marginal (m := m) M)
    have hHi : Integrable (fun q => ‖H q‖) P := hH.integrable_comp_of_integrable
      ((IsGaussian.integrable_id (μ := stdGaussian (E d))).norm)
    have hIn : Integrable (fun q => ⟪v q, H q⟫) P := by
      refine (hHi.const_mul C).mono' (hv.inner hH.measurable).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun q => (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hvb q) (norm_nonneg _))
    have hz := vectorGaussianTypeProjection_measurable (n := n) U hU j
    have hg : Integrable g P := by
      refine (((hHi.add (integrable_const |T|)).add (integrable_const |c|)).const_mul C).mono'
        (hv.norm.mul ((measurable_const.max (hz.sub_const T)).sub_const c)).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun q => ?_
      have hza : |z q| ≤ ‖H q‖ := by
        change |⟪v q, H q⟫ / ‖v q‖| ≤ _
        by_cases hn : ‖v q‖ = 0
        · simp [hn]
        · rw [abs_div, abs_norm]
          exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))).2
            (by rw [mul_comm]; exact abs_real_inner_le_norm _ _)
      have hb : |max 0 (z q - T) - c| ≤ ‖H q‖ + |T| + |c| := calc
        _ ≤ |max 0 (z q - T)| + |c| := abs_sub _ _
        _ ≤ (|z q| + |T|) + |c| := by
          rw [abs_of_nonneg (le_max_left (0 : ℝ) (z q - T))]
          have hmax : max 0 (z q - T) ≤ |z q| + |T| :=
            max_le (by positivity) ((le_abs_self _).trans (abs_sub _ _))
          exact add_le_add hmax le_rfl
        _ ≤ _ := by linarith
      change ‖‖v q‖ * (max 0 (z q - T) - c)‖ ≤ C * _
      rw [norm_mul, Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
      exact mul_le_mul (hvb q) hb (abs_nonneg _) ((norm_nonneg _).trans (hvb q))
    have he : (∫ q, g q ∂P) = ∑ i, ∫ q, F i j q ∂P := by
      rw [← integral_finsetSum _ (fun i _ => hf i j)]
      refine (vectorGaussianSignExperiment_tailTransfer M T j U hU hC).trans (integral_congr_ae ?_)
      refine Filter.Eventually.of_forall fun q => ?_
      change vectorGaussianTypeHingeWeight T U j q *
        gaussianTypeSignScore (gaussianTypeCenter q.1) Prod.snd (gaussianTypeLabel q.1) j
          q.2.1.2 (vectorGaussianTypeDirection U q) q.2.1.1 = ∑ i, F i j q
      rw [vectorGaussianTypeSignScore_eq_rows, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : q.1.2 i = j <;> simp [F, h]
    calc
      _ ≤ ∫ q, (T+1) * ‖v q‖ + g q ∂P := by
        apply integral_mono hIn ((hvi.const_mul _).add hg)
        intro q
        have hs : ‖v q‖ * z q = ⟪v q, H q⟫ := by
          change ‖v q‖ * (⟪v q, H q⟫ / ‖v q‖) = _
          by_cases hn : ‖v q‖ = 0
          · simp [norm_eq_zero.mp hn]
          · field_simp
        change ⟪v q, H q⟫ ≤ (T+1)*‖v q‖ + g q
        rw [← hs]
        have hb : z q ≤ (T+1) + (max 0 (z q - T) - c) := by
          change c ≤ 1 at hc
          linarith [le_max_right 0 (z q - T)]
        change ‖v q‖ * z q ≤ (T+1)*‖v q‖ + ‖v q‖*(max 0 (z q - T)-c)
        nlinarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (v q))]
      _ ≤ _ := by
        rw [integral_add (hvi.const_mul _) hg, integral_const_mul, he]
        exact add_le_add (mul_le_mul_of_nonneg_left hvm (show 0 ≤ T + 1 by linarith)) le_rfl
  calc
    _ ≤ ∑ j : Fin m, ((T+1) * Real.sqrt r + ∑ i, ∫ q, F i j q ∂P) :=
      Finset.sum_le_sum (fun j _ => hsingle j)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_finsetSum _ (fun j _ => hf i j)]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun q => ?_
      simp [F, Finset.sum_ite_eq]

theorem vectorGaussianTypeCenterMean_measurable :
    Measurable (@vectorGaussianTypeCenterMean d) := by
  have he : vectorGaussianTypeCenterMean (d := d) =
      fun θ => euclideanCoordinateEquiv d (fun j => standardNormalTanhMean (θ j)) := by
    funext θ
    apply PiLp.ext
    exact vectorGaussianTypeCenterMean_apply θ
  rw [he]
  apply (euclideanCoordinateEquiv d).measurable.comp
  exact Measurable.of_eval fun j =>
    continuous_standardNormalTanhMean.measurable.comp (EuclideanSpace.proj j).continuous.measurable

set_option maxHeartbeats 700000 in
/-- Under the actual label/type mixture, the output risk about the smoothed
target is bounded by twice the original worst-case risk plus the type variance. -/
theorem vectorGaussianSignExperiment_risk_le [NeZero m]
    (M : Mechanism (VectorSignRecord d) (E d) n) (R : ℝ≥0∞)
    (hR : ∀ P : ProbabilityMeasure (VectorSignRecord d),
      mechanismRisk M (iidLaw (P : Measure (VectorSignRecord d)) n)
        (fun y => ENNReal.ofReal (‖y - ∫ x, vectorSignRecordValue x
          ∂(P : Measure (VectorSignRecord d))‖ ^ 2)) ≤ R) :
    (∫⁻ q, ENNReal.ofReal (‖q.2.2 - vectorGaussianTypeCenterMean q.1.1‖ ^ 2)
      ∂vectorGaussianSignExperimentLaw (m := m) M) ≤
      2 * R + 2 * ENNReal.ofReal ((d : ℝ) / m) := by
  let μ := iidLaw (stdGaussian (E d)) m
  let ν := (vectorScoreParameterLaw d).map (euclideanCoordinateEquiv d)
  let Q := replicatedLabelLaw m n
  let K := M.kernel.comap vectorGaussianTypeGroupSigns (measurable_of_finite _)
  let A := gaussianTypeSignFamily (m := m) gaussianTypeCenter Prod.snd gaussianTypeLabel
    vectorTypeParameter_measurable K
  let loss (θ y : E d) := ENNReal.ofReal (‖y - vectorGaussianTypeCenterMean θ‖ ^ 2)
  let x : GaussianTypeContext d m n × ((Dataset (E d) m × (Fin n × Fin d → Bool)) × E d) → ℝ≥0∞ :=
    fun q => loss q.1.1 q.2.2
  have hx : Measurable x :=
    ((((measurable_snd.comp measurable_snd).sub
      (vectorGaussianTypeCenterMean_measurable.comp (measurable_fst.comp measurable_fst))).norm).pow_const _).ennreal_ofReal
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (euclideanCoordinateEquiv d).measurable.aemeasurable).mpr inferInstance
  change (∫⁻ q, x q ∂(ν.prod Q ⊗ₘ A)) ≤ _
  rw [Measure.lintegral_compProd hx, lintegral_prod _ (hx.lintegral_kernel_prod_right' (κ := A)).aemeasurable]
  refine (lintegral_mono (g := fun _ => 2 * R + 2 * ENNReal.ofReal ((d : ℝ) / m)) fun θ => ?_).trans_eq (by simp)
  let I (gs : Dataset (Fin m) n) (H : Dataset (E d) m) :=
    ∫⁻ b, (∫⁻ y, loss θ y ∂K b) ∂gaussianTypeSignKernel
      (gaussianTypeCenter (θ,gs)) Prod.snd (gaussianTypeLabel (θ,gs)) H
  have hK (θ : E d) : Measurable (loss θ) := by dsimp [loss]; fun_prop
  have hI : Measurable (fun q : Dataset (Fin m) n × Dataset (E d) m => I q.1 q.2) := by
    apply measurable_from_prod_countable_right
    intro gs
    let L := gaussianTypeSignKernel (gaussianTypeCenter (θ,gs))
      Prod.snd (gaussianTypeLabel (θ,gs))
    change Measurable (fun H => ∫⁻ b, (∫⁻ y, loss θ y ∂K b) ∂L H)
    exact ((hK θ).lintegral_kernel (κ := K)).lintegral_kernel (κ := L)
  have hF (gs : Dataset (Fin m) n) :
      (∫⁻ y, x ((θ, gs), y) ∂A (θ, gs)) = ∫⁻ H, I gs H ∂μ := by
    let L := gaussianTypeSignKernel (gaussianTypeCenter (θ,gs))
      Prod.snd (gaussianTypeLabel (θ,gs))
    have hA : A (θ, gs) = (μ ⊗ₘ L) ⊗ₘ K.comap Prod.snd measurable_snd :=
      gaussianTypeSignFamily_apply gaussianTypeCenter Prod.snd gaussianTypeLabel
        vectorTypeParameter_measurable K (θ,gs)
    have hy : Measurable (fun y : (Dataset (E d) m × (Fin n × Fin d → Bool)) × E d => loss θ y.2) :=
      (hK θ).comp measurable_snd
    change (∫⁻ y, loss θ y.2 ∂A (θ,gs)) = _
    rw [hA, Measure.lintegral_compProd hy]
    let F := fun b : Dataset (E d) m × (Fin n × Fin d → Bool) => ∫⁻ y, loss θ y ∂K b.2
    have hf : Measurable F := ((hK θ).lintegral_kernel (κ := K)).comp measurable_snd
    change (∫⁻ b, F b ∂(μ ⊗ₘ gaussianTypeSignKernel (gaussianTypeCenter (θ,gs))
      Prod.snd (gaussianTypeLabel (θ,gs)))) = _
    rw [Measure.lintegral_compProd hf]
  simp_rw [hF]
  rw [← lintegral_prod _ hI.aemeasurable, lintegral_prod_symm _ hI.aemeasurable]
  have hIavg (H : Dataset (E d) m) :
      (∫⁻ gs, I gs H ∂Q) =
        mechanismRisk M (iidLaw (vectorGaussianTypePopulation θ H) n) (loss θ) := by
    let W : Fin m → Measure (VectorSignRecord d) := fun i => vectorGaussianTypeRecordLaw θ (H i)
    let f : Dataset (VectorSignRecord d) n → ℝ≥0∞ := fun S => ∫⁻ y, loss θ y ∂M.kernel S
    have hf : Measurable f := (hK θ).lintegral_kernel (κ := M.kernel)
    have hi (gs : Dataset (Fin m) n) : I gs H = ∫⁻ S, f S ∂cellDatasetKernel W gs := by
      change (∫⁻ b, f (vectorGaussianTypeGroupSigns b) ∂_) = _
      rw [← lintegral_map hf (measurable_of_finite _)]
      exact congrArg (fun ν => ∫⁻ S, f S ∂ν)
        (vectorGaussianTypeGroupSigns_law θ H gs)
    simp_rw [hi]
    rw [← Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
    change (∫⁻ S, f S ∂(cellDatasetKernel W ∘ₘ Q)) = _
    rw [show cellDatasetKernel W ∘ₘ Q = iidLaw (vectorGaussianTypePopulation θ H) n from
      cellDatasetKernel_iidLaw W ((uniformOfFintype (Fin m)).toMeasure)]
    rfl
  simp_rw [hIavg]
  exact vectorGaussianTypePopulation_releaseRisk_le (m := m) θ M R hR

/-- Product-prior correlation of the smoothed population target. -/
theorem vectorGaussianType_prior_target_correlation (d : ℕ) :
    let μ := vectorScoreParameterLaw d
    let θ (t : Fin d → ℝ) : E d := WithLp.toLp 2 t
    let b (t : Fin d → ℝ) : E d := WithLp.toLp 2 (fun j => standardNormalTanhMean (t j))
    (∫ t, ⟪θ t, b t⟫ ∂μ) =
      (d : ℝ) * ∫ t, t * standardNormalTanhMean t ∂uniformHalfLaw := by
  dsimp only
  let μ := vectorScoreParameterLaw d
  let F (t : ℝ) := t * standardNormalTanhMean t
  have hFc : Continuous F := continuous_id.mul continuous_standardNormalTanhMean
  have hI : Integrable F uniformHalfLaw := by
    unfold uniformHalfLaw
    exact hFc.continuousOn.integrableOn_compact isCompact_Icc
  have hp (j : Fin d) : MeasurePreserving (fun t : Fin d → ℝ => t j) μ uniformHalfLaw :=
    measurePreserving_eval _ j
  have hi (j : Fin d) : Integrable (fun t : Fin d → ℝ => F (t j)) μ :=
    (hp j).integrable_comp_of_integrable hI
  have hm (j : Fin d) :
      (∫ t : Fin d → ℝ, F (t j) ∂μ) = ∫ t, F t ∂uniformHalfLaw :=
    by
      rw [← (hp j).map_eq]
      exact (integral_map (hp j).measurable.aemeasurable hFc.aestronglyMeasurable).symm
  have he (t : Fin d → ℝ) : ⟪(WithLp.toLp 2 t : E d),
        (WithLp.toLp 2 (fun j => standardNormalTanhMean (t j)) : E d)⟫ =
      ∑ j : Fin d, F (t j) := by
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply, F, mul_comm]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [hm]
  simp [nsmul_eq_mul, F]

/-- A positive target–prior correlation and a small quadratic risk force
a linear-in-dimension correlation for the released estimate. -/
theorem vectorSharedScore_correlation_ge_of_target {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (θ B Y : Ω → E d)
    (hθm : Measurable θ) (hBm : Measurable B) (hYm : Measurable Y)
    (hθi : Integrable (fun ω => ‖θ ω‖ ^ 2) μ)
    (hBi : Integrable (fun ω => ⟪θ ω, B ω⟫) μ)
    (hYi : Integrable (fun ω => ‖Y ω - B ω‖ ^ 2) μ)
    (hθ : (∫ ω, ‖θ ω‖ ^ 2 ∂μ) = (d : ℝ) / 12)
    {c : ℝ} (hc : 0 < c)
    (hB : c * (d : ℝ) ≤ ∫ ω, ⟪θ ω, B ω⟫ ∂μ)
    (hR : (∫ ω, ‖Y ω - B ω‖ ^ 2 ∂μ) ≤ 3 * c ^ 2 * (d : ℝ)) :
    c * (d : ℝ) ≤ 2 * ∫ ω, ⟪θ ω, Y ω⟫ ∂μ := by
  let t := 3 * c
  let Δ (ω : Ω) := Y ω - B ω
  have ht : 0 < t := by dsimp [t]; positivity
  have haux (x y : ℝ) : x * y ≤ t * x^2 + (4 * t)⁻¹ * y^2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4 * t by positivity)).1
    calc
      _ ≤ (4 * t) ^ 2 / 4 * x^2 + y^2 := by nlinarith [sq_nonneg (2 * t * x - y)]
      _ = _ := by field_simp
  have hpoint (ω : Ω) : |⟪θ ω, Δ ω⟫| ≤
      t * ‖θ ω‖ ^ 2 + (4 * t)⁻¹ * ‖Δ ω‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans (haux _ _)
  have hΔm : Measurable Δ := hYm.sub hBm
  have hIm : Measurable (fun ω => ⟪θ ω, Δ ω⟫) := hθm.inner hΔm
  have hI : Integrable (fun ω => ⟪θ ω, Δ ω⟫) μ := by
    refine ((hθi.const_mul t).add (hYi.const_mul (4 * t)⁻¹)).mono' hIm.aestronglyMeasurable ?_
    exact ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hpoint ω)
  have hLo : -(t * ((d : ℝ) / 12) + (4 * t)⁻¹ * (3 * c ^ 2 * (d : ℝ))) ≤
      ∫ ω, ⟪θ ω, Δ ω⟫ ∂μ := by
    have h := integral_mono hI.neg ((hθi.const_mul t).add (hYi.const_mul (4 * t)⁻¹))
      (fun ω => (neg_le_abs _).trans (hpoint ω))
    change (∫ ω, -⟪θ ω, Δ ω⟫ ∂μ) ≤
      ∫ ω, (t * ‖θ ω‖ ^ 2 + (4 * t)⁻¹ * ‖Δ ω‖ ^ 2) ∂μ at h
    rw [integral_neg, integral_add (hθi.const_mul _) (hYi.const_mul _), integral_const_mul,
      integral_const_mul, hθ] at h
    exact neg_le.mp (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR (by positivity))))
  have hcale : t * ((d : ℝ) / 12) + (4 * t)⁻¹ * (3 * c ^ 2 * (d : ℝ)) =
      c * (d : ℝ) / 2 := by dsimp [t]; field_simp; ring
  rw [hcale] at hLo
  have he (ω : Ω) : ⟪θ ω, Y ω⟫ = ⟪θ ω, B ω⟫ + ⟪θ ω, Δ ω⟫ := by
    unfold Δ
    rw [inner_sub_right]
    ring
  simp_rw [he]
  rw [integral_add hBi hI]
  linarith

end FormalDP
