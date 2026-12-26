import FormalDP.Analysis.Lp
import FormalDP.Statistics.DQM.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import FormalDP.Statistics.Scores.Covariance
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistrib

/-!
# Product Bernoulli observations

Actual independent-coordinate probability laws and their canonical score
formula, with an actual counting-density DQM model and an L¹ density map
smooth of every order on the open parameter cube.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP

/-- The open cube of independent Bernoulli success probabilities. -/
def openBernoulliCube (p : ℕ) : Set (E p) := {q | ∀ i, 0 < q i ∧ q i < 1}
abbrev ProductBernoulliParameter (p : ℕ) := openBernoulliCube p

def productBernoulliCenter (p : ℕ) : ProductBernoulliParameter p :=
  ⟨WithLp.toLp 2 (fun _ => 1 / 2), fun _ => by constructor <;> norm_num⟩

def bernoulliCoordinateLaw {p : ℕ} (q : ProductBernoulliParameter p) (i : Fin p) : Measure Bool :=
  bernoulliMeasure true false ⟨q.val i, (q.property i).1.le, (q.property i).2.le⟩

instance bernoulliCoordinateLaw_isProbability {p : ℕ} (q : ProductBernoulliParameter p) (i : Fin p) :
    IsProbabilityMeasure (bernoulliCoordinateLaw q i) := by unfold bernoulliCoordinateLaw; infer_instance

def productBernoulliLaw {p : ℕ} (q : ProductBernoulliParameter p) : Measure (Fin p → Bool) :=
  Measure.pi (bernoulliCoordinateLaw q)

instance productBernoulliLaw_isProbability {p : ℕ} (q : ProductBernoulliParameter p) :
    IsProbabilityMeasure (productBernoulliLaw q) := by unfold productBernoulliLaw; infer_instance

variable {p : ℕ}

theorem productBernoulliLaw_memLp {F : Type*} [NormedAddCommGroup F]
    (q : ProductBernoulliParameter p) (f : (Fin p → Bool) → F) (r : ℝ≥0∞) :
    MemLp f r (productBernoulliLaw q) := by
  apply MemLp.of_bound (SimpleFunc.ofFinite f).stronglyMeasurable.aestronglyMeasurable (∑ y, ‖f y‖)
  exact Filter.Eventually.of_forall fun y =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ y)

theorem productBernoulliLaw_integral_coordinate {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (q : ProductBernoulliParameter p) (i : Fin p) (f : Bool → F) :
    (∫ y, f (y i) ∂productBernoulliLaw q) = q.val i • f true + (1 - q.val i) • f false := by
  have he := integral_map (μ := productBernoulliLaw q) (measurable_pi_apply i).aemeasurable
    (SimpleFunc.ofFinite f).stronglyMeasurable.aestronglyMeasurable
  rw [show (productBernoulliLaw q).map (Function.eval i) = bernoulliCoordinateLaw q i from
    (measurePreserving_eval (bernoulliCoordinateLaw q) i).map_eq] at he
  exact he.symm.trans (integral_bernoulliMeasure _ _ _ _)

theorem productBernoulliLaw_integral_apply (q : ProductBernoulliParameter p)
    (f : (Fin p → Bool) → E p) (i : Fin p) :
    (∫ y, f y ∂productBernoulliLaw q) i = ∫ y, f y i ∂productBernoulliLaw q :=
  ((EuclideanSpace.proj i).integral_comp_comm
    ((productBernoulliLaw_memLp q f 2).integrable (by norm_num))).symm

def bernoulliObservation (y : Fin p → Bool) : E p :=
  WithLp.toLp 2 (fun i => if y i then 1 else 0)

theorem productBernoulliLaw_mean (q : ProductBernoulliParameter p) :
    (∫ y, bernoulliObservation y ∂productBernoulliLaw q) = q.val := by
  ext i
  rw [productBernoulliLaw_integral_apply]
  change (∫ y, (if y i then (1 : ℝ) else 0) ∂productBernoulliLaw q) = q.val i
  rw [productBernoulliLaw_integral_coordinate q i (fun b => if b then (1 : ℝ) else 0)]
  simp

/-- Canonical coordinate score formula on the open cube. -/
def productBernoulliScoreVector (q : ProductBernoulliParameter p) (y : Fin p → Bool) : E p :=
  WithLp.toLp 2 (fun i => if y i then (q.val i)⁻¹ else -(1 - q.val i)⁻¹)

theorem productBernoulliScoreVector_mean (q : ProductBernoulliParameter p) :
    (∫ y, productBernoulliScoreVector q y ∂productBernoulliLaw q) = 0 := by
  ext i
  rw [productBernoulliLaw_integral_apply]
  change (∫ y, (if y i then (q.val i)⁻¹ else -(1 - q.val i)⁻¹) ∂productBernoulliLaw q) = 0
  rw [productBernoulliLaw_integral_coordinate q i
      (fun b => if b then (q.val i)⁻¹ else -(1 - q.val i)⁻¹)]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  have hq : q.val i ≠ 0 := (q.property i).1.ne'
  have hq' : 1 - q.val i ≠ 0 := (sub_pos.mpr (q.property i).2).ne'
  field_simp
  ring

def productBernoulliScore (q : ProductBernoulliParameter p) : Score (productBernoulliLaw q) p where
  toFun := productBernoulliScoreVector q
  memLp := productBernoulliLaw_memLp q _ 2
  centered := productBernoulliScoreVector_mean q

theorem productBernoulliCenter_score (y : Fin p → Bool) (i : Fin p) :
    (productBernoulliScore (productBernoulliCenter p)).toFun y i = if y i then 2 else -2 := by
  cases h : y i <;> norm_num [productBernoulliScore, productBernoulliScoreVector, productBernoulliCenter, h]

theorem productBernoulliCenter_score_norm_sq (y : Fin p → Bool) :
    ‖(productBernoulliScore (productBernoulliCenter p)).toFun y‖^2 = (p : ℝ) * 4 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [productBernoulliCenter_score]
  have h (b : Bool) : ‖(if b then (2 : ℝ) else -2)‖^2 = 4 := by cases b <;> norm_num
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


theorem productBernoulliScore_coordinate_mean (q : ProductBernoulliParameter p) (i : Fin p) :
    (∫ y, (productBernoulliScore q).toFun y i ∂productBernoulliLaw q) = 0 := by
  have h := congrArg (fun v : E p => v i) (productBernoulliScoreVector_mean q)
  rw [productBernoulliLaw_integral_apply] at h
  exact h

/-- Independent coordinates give zero off-diagonal score moments at the center. -/
theorem productBernoulliCenter_score_cross (i j : Fin p) :
    (∫ y, (productBernoulliScore (productBernoulliCenter p)).toFun y i *
      (productBernoulliScore (productBernoulliCenter p)).toFun y j
      ∂productBernoulliLaw (productBernoulliCenter p)) = if i = j then 4 else 0 := by
  by_cases hij : i = j
  · subst j
    have he (y : Fin p → Bool) :
        (productBernoulliScore (productBernoulliCenter p)).toFun y i *
        (productBernoulliScore (productBernoulliCenter p)).toFun y i = (4 : ℝ) := by
      rw [productBernoulliCenter_score]
      cases y i <;> norm_num
    simp [he]
  · have hi : iIndepFun (fun i (y : Fin p → Bool) => if y i then (2 : ℝ) else -2)
        (productBernoulliLaw (productBernoulliCenter p)) :=
      iIndepFun_pi (μ := bernoulliCoordinateLaw (productBernoulliCenter p))
        (X := fun _ b => if b then (2 : ℝ) else -2)
        (fun _ => (measurable_of_finite _).aemeasurable)
    have he := (hi.indepFun hij).integral_mul_eq_mul_integral
      (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable
    have hmi := productBernoulliScore_coordinate_mean (productBernoulliCenter p) i
    have hmj := productBernoulliScore_coordinate_mean (productBernoulliCenter p) j
    simp only [productBernoulliCenter_score] at hmi hmj ⊢
    simp only [Pi.mul_apply] at he
    rw [he, hmi, hmj]
    simp [hij]

/-- The actual center score has Fisher matrix 4I. -/
theorem productBernoulliCenter_fisher :
    operatorMatrix p (fisherInformation (productBernoulliScore (productBernoulliCenter p))) =
      (4 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext i j
  rw [operatorMatrix_apply, fisherInformation, scoreOperator_apply,
    ← integral_inner (score_integrand_integrable _
      (productBernoulliScore (productBernoulliCenter p)).memLp _)]
  simp only [inner_smul_right, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    one_mul, conj_trivial]
  rw [productBernoulliCenter_score_cross]
  simp [Matrix.one_apply, eq_comm]

/-- Flipping every Bernoulli bit preserves the actual center probability law. -/
theorem productBernoulliCenter_flip_map :
    (productBernoulliLaw (productBernoulliCenter p)).map (fun y i => !(y i)) =
      productBernoulliLaw (productBernoulliCenter p) := by
  unfold productBernoulliLaw
  rw [Measure.pi_map_pi (fun _ => (measurable_of_finite Bool.not).aemeasurable)]
  congr 1
  funext i
  unfold bernoulliCoordinateLaw
  rw [map_bernoulliMeasure]
  norm_num [bernoulliMeasure_def, productBernoulliCenter, unitInterval.symm]
  exact add_comm _ _

/-- Symmetry is proved for the law; it is not supplied as a score certificate. -/
theorem productBernoulliCenter_score_symmetric :
    IdentDistrib (productBernoulliScore (productBernoulliCenter p)).toFun
      (fun y => -(productBernoulliScore (productBernoulliCenter p)).toFun y)
      (productBernoulliLaw (productBernoulliCenter p))
      (productBernoulliLaw (productBernoulliCenter p)) := by
  let s := (productBernoulliScore (productBernoulliCenter p)).toFun
  have he : (fun y => -s y) = fun y => s (fun i => !(y i)) := by
    funext y
    ext i
    change -(s y i) = s (fun i => !(y i)) i
    dsimp [s]
    rw [productBernoulliCenter_score, productBernoulliCenter_score]
    cases y i <;> norm_num
  refine ⟨(measurable_of_finite _).aemeasurable, (measurable_of_finite _).aemeasurable, ?_⟩
  change (productBernoulliLaw (productBernoulliCenter p)).map s =
    (productBernoulliLaw (productBernoulliCenter p)).map (fun y => -s y)
  rw [he]
  change _ = (productBernoulliLaw (productBernoulliCenter p)).map (s ∘ (fun y i => !(y i)))
  rw [← Measure.map_map (measurable_of_finite s) (measurable_of_finite _),
    productBernoulliCenter_flip_map]

theorem productBernoulliCenter_fisherOperator :
    fisherInformation (productBernoulliScore (productBernoulliCenter p)) =
      (4 : ℝ) • ContinuousLinearMap.id ℝ (E p) := by
  apply (operatorMatrix p).injective
  rw [productBernoulliCenter_fisher, map_smul]
  congr 1
  change (1 : Matrix (Fin p) (Fin p) ℝ) = LinearMap.toMatrix _ _ LinearMap.id
  exact (LinearMap.toMatrix_id _).symm


/-- Coordinate mass, extended as an affine function outside the parameter cube. -/
def bernoulliCoordinateWeight (q : E p) (i : Fin p) (b : Bool) : ℝ :=
  if b then q i else 1 - q i

def productBernoulliWeight (q : E p) (y : Fin p → Bool) : ℝ :=
  ∏ i, bernoulliCoordinateWeight q i (y i)

theorem bernoulliCoordinateWeight_pos (q : ProductBernoulliParameter p) (i : Fin p) (b : Bool) :
    0 < bernoulliCoordinateWeight q.val i b := by
  cases b
  · exact sub_pos.mpr (q.property i).2
  · exact (q.property i).1

theorem productBernoulliWeight_pos (q : ProductBernoulliParameter p) (y : Fin p → Bool) :
    0 < productBernoulliWeight q.val y :=
  Finset.prod_pos fun i _ => bernoulliCoordinateWeight_pos q i (y i)

def bernoulliCoordinateDerivative (i : Fin p) (b : Bool) : E p →L[ℝ] ℝ :=
  if b then EuclideanSpace.proj i else -EuclideanSpace.proj i

theorem bernoulliCoordinateWeight_hasFDerivAt (q : E p) (i : Fin p) (b : Bool) :
    HasFDerivAt (fun q => bernoulliCoordinateWeight q i b) (bernoulliCoordinateDerivative i b) q := by
  cases b
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_sub (1 : ℝ))
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

def productBernoulliWeightDerivative (q : E p) (y : Fin p → Bool) : E p →L[ℝ] ℝ :=
  ∑ i : Fin p, (∏ j ∈ Finset.univ.erase i, bernoulliCoordinateWeight q j (y j)) •
    bernoulliCoordinateDerivative i (y i)

theorem productBernoulliWeight_hasFDerivAt (q : E p) (y : Fin p → Bool) :
    HasFDerivAt (fun q => productBernoulliWeight q y) (productBernoulliWeightDerivative q y) q :=
  HasFDerivAt.finsetProd fun i _ => bernoulliCoordinateWeight_hasFDerivAt q i (y i)

/-- The derivative of the actual product mass is mass times the canonical score. -/
theorem productBernoulliWeightDerivative_score (q : ProductBernoulliParameter p)
    (y : Fin p → Bool) (h : E p) :
    productBernoulliWeightDerivative q.val y h =
      productBernoulliWeight q.val y * ⟪productBernoulliScoreVector q y, h⟫ := by
  have hc (i : Fin p) : bernoulliCoordinateDerivative i (y i) h =
      bernoulliCoordinateWeight q.val i (y i) * productBernoulliScoreVector q y i * h i := by
    have hi := (q.property i).1.ne'
    have hi' := (sub_pos.mpr (q.property i).2).ne'
    cases he : y i <;> simp [bernoulliCoordinateDerivative, bernoulliCoordinateWeight,
      productBernoulliScoreVector, he, hi, hi']
  simp only [productBernoulliWeightDerivative, sum_apply, smul_apply, smul_eq_mul, hc]
  rw [show ⟪productBernoulliScoreVector q y, h⟫ =
      ∑ i, productBernoulliScoreVector q y i * h i by
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hm := Finset.mul_prod_erase Finset.univ
    (fun j => bernoulliCoordinateWeight q.val j (y j)) (Finset.mem_univ i)
  change bernoulliCoordinateWeight q.val i (y i) *
    (∏ j ∈ Finset.univ.erase i, bernoulliCoordinateWeight q.val j (y j)) =
      productBernoulliWeight q.val y at hm
  rw [← hm]
  ring

def productBernoulliDensity (q : E p) (y : Fin p → Bool) : ℝ≥0 :=
  Real.toNNReal (productBernoulliWeight q y)

theorem productBernoulliDensity_coe (q : ProductBernoulliParameter p) (y : Fin p → Bool) :
    (productBernoulliDensity q.val y : ℝ) = productBernoulliWeight q.val y :=
  Real.coe_toNNReal _ (productBernoulliWeight_pos q y).le

/-- The product probability law equals its actual density with respect to counting measure. -/
theorem productBernoulliLaw_eq_withDensity (q : ProductBernoulliParameter p) :
    productBernoulliLaw q = (Measure.count : Measure (Fin p → Bool)).withDensity
      (fun y => (productBernoulliDensity q.val y : ℝ≥0∞)) := by
  apply Measure.ext_of_singleton
  intro y
  rw [productBernoulliLaw, Measure.pi_singleton, withDensity_apply _ (measurableSet_singleton y)]
  simp only [lintegral_singleton, Measure.count_singleton, mul_one]
  rw [show (productBernoulliDensity q.val y : ℝ≥0∞) =
      ENNReal.ofReal (productBernoulliWeight q.val y) by rfl]
  rw [productBernoulliWeight, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => (bernoulliCoordinateWeight_pos q i (y i)).le)]
  apply Finset.prod_congr rfl
  intro i _
  unfold bernoulliCoordinateLaw
  rw [bernoulliMeasure_apply _ (measurableSet_singleton _)]
  cases y i <;> simp [bernoulliCoordinateWeight, unitInterval.toNNReal, unitInterval.symm]
  all_goals exact ENNReal.ofReal_coe_nnreal.symm


theorem openBernoulliCube_isOpen (p : ℕ) : IsOpen (openBernoulliCube p) := by
  simp only [openBernoulliCube, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous (continuous_const (y := (1 : ℝ))))

def productBernoulliSqrtDensity (q : E p) : Lp ℝ 2 (Measure.count : Measure (Fin p → Bool)) :=
  finiteCountingL2 (fun y => Real.sqrt (productBernoulliWeight q y))

def productBernoulliSqrtDerivative (q : ProductBernoulliParameter p) :
    E p →L[ℝ] Lp ℝ 2 (Measure.count : Measure (Fin p → Bool)) :=
  finiteCountingL2.comp (ContinuousLinearMap.pi (fun y =>
    (1 / (2 * Real.sqrt (productBernoulliWeight q.val y))) • productBernoulliWeightDerivative q.val y))

theorem productBernoulliSqrtDensity_hasFDerivAt (q : ProductBernoulliParameter p) :
    HasFDerivAt productBernoulliSqrtDensity (productBernoulliSqrtDerivative q) q.val := by
  apply finiteCountingL2.hasFDerivAt.comp
  exact hasFDerivAt_pi.mpr fun y =>
    (productBernoulliWeight_hasFDerivAt q.val y).sqrt (productBernoulliWeight_pos q y).ne'

theorem productBernoulliSqrtDerivative_coe (q : ProductBernoulliParameter p) (h : E p) :
    (productBernoulliSqrtDerivative q h : (Fin p → Bool) → ℝ) =ᵐ[Measure.count]
      (fun y => (1 / 2 : ℝ) * ⟪productBernoulliScoreVector q y, h⟫ *
        Real.sqrt (productBernoulliDensity q.val y : ℝ)) := by
  have he := finiteCountingL2_coe (fun y : Fin p → Bool =>
    (1 / (2 * Real.sqrt (productBernoulliWeight q.val y))) * productBernoulliWeightDerivative q.val y h)
  filter_upwards [he] with y hy
  change (finiteCountingL2 (fun y => (1 / (2 * Real.sqrt (productBernoulliWeight q.val y))) *
    productBernoulliWeightDerivative q.val y h)) y = _
  rw [hy, productBernoulliWeightDerivative_score, productBernoulliDensity_coe]
  have hw := productBernoulliWeight_pos q y
  have hs : Real.sqrt (productBernoulliWeight q.val y) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hc : (1 / (2 * Real.sqrt (productBernoulliWeight q.val y))) * productBernoulliWeight q.val y =
      (1 / 2 : ℝ) * Real.sqrt (productBernoulliWeight q.val y) := by
    field_simp
    nlinarith [Real.sq_sqrt hw.le]
  calc
    _ = ((1 / (2 * Real.sqrt (productBernoulliWeight q.val y))) * productBernoulliWeight q.val y) *
        ⟪productBernoulliScoreVector q y, h⟫ := by ring
    _ = _ := by rw [hc]; ring

/-- The same actual score, transported to the counting-density representation. -/
def productBernoulliDensityScore (q : ProductBernoulliParameter p) :
    Score ((Measure.count : Measure (Fin p → Bool)).withDensity
      (fun y => (productBernoulliDensity q.val y : ℝ≥0∞))) p where
  toFun := productBernoulliScoreVector q
  memLp := by rw [← productBernoulliLaw_eq_withDensity]; exact (productBernoulliScore q).memLp
  centered := by rw [← productBernoulliLaw_eq_withDensity]; exact productBernoulliScoreVector_mean q

/-- Full dominated DQM model of independent Bernoulli coordinates. -/
def productBernoulliDQM (p : ℕ) :
    DQMDensityModel (Measure.count : Measure (Fin p → Bool)) (openBernoulliCube p) where
  open_domain := openBernoulliCube_isOpen p
  density := productBernoulliDensity
  measurable_density := fun _ => (measurable_of_finite _).aemeasurable
  probability := fun q => by
    rw [← productBernoulliLaw_eq_withDensity]
    infer_instance
  score := productBernoulliDensityScore
  sqrtDensityMap := productBernoulliSqrtDensity
  sqrtDensityMap_eq := by
    intro q
    filter_upwards [finiteCountingL2_coe (fun y => Real.sqrt (productBernoulliWeight q.val y))] with y hy
    change finiteCountingL2 (fun y => Real.sqrt (productBernoulliWeight q.val y)) y = _
    rw [hy, productBernoulliDensity_coe]
  derivative := productBernoulliSqrtDerivative
  dqm := productBernoulliSqrtDensity_hasFDerivAt
  derivative_eq := productBernoulliSqrtDerivative_coe

theorem productBernoulliDQM_law (q : ProductBernoulliParameter p) :
    (Measure.count : Measure (Fin p → Bool)).withDensity
      (fun y => ((productBernoulliDQM p).density q.val y : ℝ≥0∞)) = productBernoulliLaw q :=
  (productBernoulliLaw_eq_withDensity q).symm

theorem productBernoulliDQM_score (q : ProductBernoulliParameter p) :
    ((productBernoulliDQM p).score q).toFun = (productBernoulliScore q).toFun := rfl

theorem productBernoulliWeight_contDiff (y : Fin p → Bool) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun q : E p => productBernoulliWeight q y) := by
  unfold productBernoulliWeight
  apply contDiff_prod
  intro i _
  cases y i
  · exact contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem productBernoulliDQM_densityL1_eq (q : ProductBernoulliParameter p) :
    (productBernoulliDQM p).densityL1Map q.val =
      finiteCountingL1 (fun y => productBernoulliWeight q.val y) := by
  apply Lp.ext
  filter_upwards [(productBernoulliDQM p).densityL1Map_coe q,
    finiteCountingL1_coe (fun y => productBernoulliWeight q.val y)] with y hy hz
  rw [hy, hz]
  exact productBernoulliDensity_coe q y

/-- The actual L¹ density map is smooth of every order on the open cube. -/
theorem productBernoulliDQM_densityL1_contDiff (r : WithTop ℕ∞) :
    ContDiffOn ℝ r (productBernoulliDQM p).densityL1Map (openBernoulliCube p) := by
  have h : ContDiff ℝ r (fun q : E p => finiteCountingL1 (fun y => productBernoulliWeight q y)) :=
    finiteCountingL1.contDiff.comp (contDiff_pi.mpr fun y => productBernoulliWeight_contDiff y r)
  exact h.contDiffOn.congr fun q hq => productBernoulliDQM_densityL1_eq ⟨q, hq⟩


/-- Fisher information is unchanged by the counting-density representation. -/
theorem productBernoulliDQM_fisher (q : ProductBernoulliParameter p) :
    fisherInformation ((productBernoulliDQM p).score q) =
      fisherInformation (productBernoulliScore q) := by
  apply ContinuousLinearMap.ext
  intro h
  change (∫ y, ⟪productBernoulliScoreVector q y, h⟫ • productBernoulliScoreVector q y
    ∂(Measure.count : Measure (Fin p → Bool)).withDensity
      (fun y => (productBernoulliDensity q.val y : ℝ≥0∞))) =
    ∫ y, ⟪productBernoulliScoreVector q y, h⟫ • productBernoulliScoreVector q y ∂productBernoulliLaw q
  rw [← productBernoulliLaw_eq_withDensity]

theorem productBernoulliDQM_center_fisher :
    fisherInformation ((productBernoulliDQM p).score (productBernoulliCenter p)) =
      (4 : ℝ) • ContinuousLinearMap.id ℝ (E p) := by
  rw [productBernoulliDQM_fisher, productBernoulliCenter_fisherOperator]

theorem productBernoulliDQM_center_symmetric :
    IdentDistrib ((productBernoulliDQM p).score (productBernoulliCenter p)).toFun
      (fun y => -((productBernoulliDQM p).score (productBernoulliCenter p)).toFun y)
      ((Measure.count : Measure (Fin p → Bool)).withDensity
        (fun y => ((productBernoulliDQM p).density (productBernoulliCenter p).val y : ℝ≥0∞)))
      ((Measure.count : Measure (Fin p → Bool)).withDensity
        (fun y => ((productBernoulliDQM p).density (productBernoulliCenter p).val y : ℝ≥0∞))) := by
  change IdentDistrib (productBernoulliScoreVector (productBernoulliCenter p))
    (fun y => -productBernoulliScoreVector (productBernoulliCenter p) y)
    ((Measure.count : Measure (Fin p → Bool)).withDensity
      (fun y => (productBernoulliDensity (productBernoulliCenter p).val y : ℝ≥0∞)))
    ((Measure.count : Measure (Fin p → Bool)).withDensity
      (fun y => (productBernoulliDensity (productBernoulliCenter p).val y : ℝ≥0∞)))
  rw [← productBernoulliLaw_eq_withDensity]
  exact productBernoulliCenter_score_symmetric

end FormalDP
end
