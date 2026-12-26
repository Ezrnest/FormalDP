import FormalDP.Papers.PreciseEfficiency.Contraction.Transition.ShiftIdentity
import FormalDP.Privacy.PrivacyLoss
import FormalDP.Statistics.VanTrees.Projection
import FormalDP.Statistics.Models.Categorical.Model
import FormalDP.Probability.Counts

/-!
# Papers / PreciseEfficiency / Contraction / Transition / PriorGram

Splitting count shifts into prior and privacy terms isolates the prior Gram approximation.
-/

section

/-! Exact prior/privacy decomposition of the count-shift Gram matrix.
Manuscript: `eq:trans-count-shift-score-notation`, `eq:trans-joint-score-gram-split`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace FormalDP
variable {d n : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- The count-law shift score, with the manuscript's zero boundary convention. -/
def countPriorDifference (q : CategoricalParameter d) (a : Fin d)
    (c : DatasetCountProfile (Option (Fin d)) n) : ℝ :=
  if 0 < c.val none then
    (categoricalWeight q.val (some a) * (c.val none : ℝ)) /
      (categoricalWeight q.val none * ((c.val (some a) : ℝ) + 1)) - 1
  else 0

/-- The weighted privacy-channel shift score r_a(L_a-1). -/
def Mechanism.countPrivacyDifference (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (a : Fin d)
    (z : DatasetCountProfile (Option (Fin d)) n × Y) : ℝ :=
  if hc : 0 < z.1.val none then
    ((categoricalWeight q.val (some a) * (z.1.val none : ℝ)) /
      (categoricalWeight q.val none * ((z.1.val (some a) : ℝ) + 1))) *
      (((M.countChannel (countShift z.1 none (some a) (by simp) hc)).rnDeriv
        (M.countChannel z.1) z.2).toReal - 1)
  else 0

/-- The actual joint difference splits pointwise into its count and privacy parts. -/
theorem Mechanism.countDifference_split (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (a : Fin d)
    (z : DatasetCountProfile (Option (Fin d)) n × Y) :
    M.countDifference q a z = countPriorDifference q a z.1 + M.countPrivacyDifference q a z := by
  by_cases hc : 0 < z.1.val none
  · simp only [countDifference, countPriorDifference, countPrivacyDifference, dite_eq_left hc, ite_eq_left hc]
    ring
  · simp [countDifference, countPriorDifference, countPrivacyDifference, hc]

/-- Each privacy part is a measurable output function at a fixed count. -/
theorem Mechanism.countPrivacyDifference_measurable (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (a : Fin d) (c : DatasetCountProfile (Option (Fin d)) n) :
    Measurable (fun y => M.countPrivacyDifference q a (c, y)) := by
  by_cases hc : 0 < c.val none
  · simp only [countPrivacyDifference, dite_eq_left hc]
    have hl := (Measure.measurable_rnDeriv
      (M.countChannel (countShift c none (some a) (by simp) hc)) (M.countChannel c)).ennreal_toReal
    fun_prop
  · simp only [countPrivacyDifference, dite_eq_right hc]
    exact measurable_const

/-- Finite zCDP bounds imply L² integrability of each conditional privacy component.
No small-budget or positive-budget assumption is imposed. -/
theorem Mechanism.countPrivacyDifference_memLp (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) (a : Fin d)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    MemLp (fun y => M.countPrivacyDifference q a (c, y)) 2 (M.countChannel c) := by
  by_cases hc : 0 < c.val none
  · let c' := countShift c none (some a) (by simp) hc
    have hadj := countShift_adjacent c none (some a) (by simp) hc
    have hb := M.countChannel_renyi_le hM c' c hadj.symm renyiOrderTwo
    have ha := (M.countChannel_mutuallyAC hM c c' hadj).2
    have hm := (renyiDivergence_le_iff_moment renyiOrderTwo (M.countChannel c') (M.countChannel c)
      ((renyiOrderTwo : ℝ) * ρ)).mp hb
    have hf := likelihoodRatio_memLp_two (M.countChannel c') (M.countChannel c) ha
      (ne_of_lt (lt_of_le_of_lt hm ENNReal.ofReal_lt_top))
    convert! (hf.sub (memLp_const (1 : ℝ))).const_smul
      ((categoricalWeight q.val (some a) * (c.val none : ℝ)) /
        (categoricalWeight q.val none * ((c.val (some a) : ℝ) + 1))) using 1
    funext y
    simp [countPrivacyDifference, hc, likelihoodRatio, c']
  · simpa only [countPrivacyDifference, dite_eq_right hc] using (memLp_const (0 : ℝ) (p := 2) (μ := M.countChannel c))

/-- Conditioning on the count makes the privacy component mean zero. -/
theorem Mechanism.countPrivacyDifference_centered (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) (a : Fin d)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    (∫ y, M.countPrivacyDifference q a (c, y) ∂(M.countChannel c)) = 0 := by
  by_cases hc : 0 < c.val none
  · let c' := countShift c none (some a) (by simp) hc
    have ha := (M.countChannel_mutuallyAC hM c c' (countShift_adjacent c none (some a) (by simp) hc)).2
    have hi : Integrable (fun y => ((M.countChannel c').rnDeriv (M.countChannel c) y).toReal) (M.countChannel c) :=
      (integrable_toReal_rnDeriv_mul_iff ha).mpr (integrable_const (1 : ℝ)) |>.congr
        (Filter.Eventually.of_forall (fun y => mul_one _))
    simp only [countPrivacyDifference, dite_eq_left hc]
    rw [integral_const_mul, integral_sub hi (integrable_const (1 : ℝ))]
    have he := likelihoodRatio_integral (M.countChannel c') (M.countChannel c) ha
    change (∫ y, ((M.countChannel c').rnDeriv (M.countChannel c) y).toReal ∂(M.countChannel c)) = 1 at he
    simp only [c'] at he
    rw [he]
    simp
  · simp [countPrivacyDifference, hc]

/-- The exact Gram split already holds under each individual count-channel law. -/
theorem Mechanism.countDifference_conditional_gram (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) (a b : Fin d)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    (∫ y, M.countDifference q a (c, y) * M.countDifference q b (c, y) ∂(M.countChannel c)) =
      countPriorDifference q a c * countPriorDifference q b c +
        ∫ y, M.countPrivacyDifference q a (c, y) * M.countPrivacyDifference q b (c, y) ∂(M.countChannel c) := by
  simp_rw [M.countDifference_split]
  exact integral_affine_centered_product _ _ (M.countPrivacyDifference_memLp hM q a c)
    (M.countPrivacyDifference_memLp hM q b c) (M.countPrivacyDifference_centered hM q a c)
    (M.countPrivacyDifference_centered hM q b c) _ _

/-- The complete joint difference is square integrable under each count-channel law. -/
theorem Mechanism.countDifference_memLp (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) (a : Fin d)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    MemLp (fun y => M.countDifference q a (c, y)) 2 (M.countChannel c) := by
  have he : (fun y => M.countDifference q a (c, y)) =
      (fun y => countPriorDifference q a c + M.countPrivacyDifference q a (c, y)) :=
    funext (fun y => M.countDifference_split q a (c, y))
  rw [he]
  exact (memLp_const (countPriorDifference q a c) (p := 2) (μ := M.countChannel c)).add
    (M.countPrivacyDifference_memLp hM q a c)

/-- Every entry of the joint difference Gram matrix is integrable under the actual law. -/
theorem Mechanism.countDifference_product_integrable (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) (a b : Fin d) :
    Integrable (fun z => M.countDifference q a z * M.countDifference q b z)
      (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel) := by
  apply finiteKernel_integrable
  · intro c
    exact ((M.countDifference_measurable q a).comp (measurable_const.prodMk measurable_id)).mul
      ((M.countDifference_measurable q b).comp (measurable_const.prodMk measurable_id))
  · intro c
    exact integrable_product_of_memLp_two (M.countDifference_memLp hM q a c) (M.countDifference_memLp hM q b c)

/-- Every entry of the privacy Gram matrix is integrable under the same joint law. -/
theorem Mechanism.countPrivacyDifference_product_integrable (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) (a b : Fin d) :
    Integrable (fun z => M.countPrivacyDifference q a z * M.countPrivacyDifference q b z)
      (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel) := by
  apply finiteKernel_integrable
  · intro c
    exact (M.countPrivacyDifference_measurable q a c).mul (M.countPrivacyDifference_measurable q b c)
  · intro c
    exact integrable_product_of_memLp_two (M.countPrivacyDifference_memLp hM q a c)
      (M.countPrivacyDifference_memLp hM q b c)

/-- Actual count-law contribution to the joint shift Gram matrix. -/
def countPriorGram (q : CategoricalParameter d) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => ∑ c : DatasetCountProfile (Option (Fin d)) n,
    (iidCountLaw (categoricalLaw q) n {c}).toReal * countPriorDifference q a c * countPriorDifference q b c

/-- Actual privacy-channel contribution, including the count likelihood weights. -/
def Mechanism.countPrivacyGram (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => ∫ z, M.countPrivacyDifference q a z * M.countPrivacyDifference q b z
    ∂(iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)

/-- Actual full Gram matrix E[DDᵀ] on the same count/output experiment as the residual. -/
def Mechanism.countJointGram (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => ∫ z, M.countDifference q a z * M.countDifference q b z
    ∂(iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)

/-- Exact matrix decomposition E[DDᵀ]=J_prior+H_priv from `eq:trans-joint-score-gram-split`.
The mixed terms vanish by proven conditional centering; no asymptotic or Gram identity
is assumed. Zero samples, zero-dimensional models and all finite privacy budgets are included. -/
theorem Mechanism.countJointGram_split (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) :
    M.countJointGram q = countPriorGram q n + M.countPrivacyGram q := by
  ext a b
  change (∫ z, M.countDifference q a z * M.countDifference q b z
    ∂(iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)) = _
  rw [Measure.integral_compProd (M.countDifference_product_integrable hM q a b)]
  simp_rw [M.countDifference_conditional_gram hM q a b]
  have hf (f : DatasetCountProfile (Option (Fin d)) n → ℝ) :
      Integrable f (iidCountLaw (categoricalLaw q) n) :=
    ((SimpleFunc.ofFinite f).memLp_of_isFiniteMeasure 1 _).integrable le_rfl
  rw [integral_add (hf _) (hf _), integral_fintype (hf _)]
  change (∑ c : DatasetCountProfile (Option (Fin d)) n,
      (iidCountLaw (categoricalLaw q) n {c}).toReal * (countPriorDifference q a c * countPriorDifference q b c)) +
      (∫ c, ∫ y, M.countPrivacyDifference q a (c, y) * M.countPrivacyDifference q b (c, y)
        ∂(M.countChannel c) ∂(iidCountLaw (categoricalLaw q) n)) = _
  rw [← Measure.integral_compProd (M.countPrivacyDifference_product_integrable hM q a b)]
  simp only [countPriorGram, countPrivacyGram, Matrix.add_apply, mul_assoc]

/-- One vector-valued version of the actual lattice difference on the joint experiment. -/
def Mechanism.countDifferenceVector (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (z : DatasetCountProfile (Option (Fin d)) n × Y) : E d :=
  WithLp.toLp 2 (fun i => M.countDifference q i z)

/-- Finite zCDP supplies the actual joint L² hypothesis for the lattice difference. -/
theorem Mechanism.countDifferenceVector_memLp (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) :
    MemLp (M.countDifferenceVector q) 2
      (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel) := by
  apply memLp_piLp_iff.mpr
  intro i
  apply (memLp_two_iff_integrable_sq (M.countDifference_measurable q i).aestronglyMeasurable).mpr
  simpa only [pow_two] using M.countDifference_product_integrable hM q i i

/-- The matrix previously estimated is the actual vector second moment. -/
theorem Mechanism.countJointGram_secondMoment (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) :
    operatorMatrix d (secondMoment (M.countDifferenceVector q)
      (M.countDifferenceVector_memLp hM q)) = M.countJointGram q := by
  ext i j
  exact secondMoment_matrix_apply _ _ i j

/-- The actual total Gram is positive semidefinite at every sample size. -/
theorem Mechanism.countJointGram_posSemidef (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) :
    (M.countJointGram q).PosSemidef := by
  rw [← M.countJointGram_secondMoment hM q]
  exact (operatorMatrix_posSemidef_iff _).mpr (secondMoment_positiveSemidefinite _ _)

/-- The already constructed cross matrix is the vector mixed moment under the same law. -/
theorem Mechanism.countCrossMatrix_crossMoment (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) :
    operatorMatrix d (crossMoment (M.countResidualVector q) (M.countResidualVector_memLp q)
      (M.countDifferenceVector q) (M.countDifferenceVector_memLp hM q)) = M.countCrossMatrix q := by
  ext i j
  exact crossMoment_matrix_apply _ _ _ _ i j

/-- Raw residual covariance on the actual joint count/output experiment. -/
def Mechanism.countResidualGram (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) : Matrix (Fin d) (Fin d) ℝ :=
  operatorMatrix d (secondMoment (M.countResidualVector q) (M.countResidualVector_memLp q))

/-- The residual Gram entries are the actual residual product integrals. -/
theorem Mechanism.countResidualGram_apply (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (i j : Fin d) :
    M.countResidualGram q i j = ∫ z, M.countResidualVector q z i * M.countResidualVector q z j
      ∂(iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel) :=
  secondMoment_matrix_apply _ _ i j

/-- Actual count-residual projection, with no supplied integrability or cross-moment identities.
Invertibility is the sole extra condition, subsequently obtained uniformly from the Gram limit. -/
theorem Mechanism.countResidualGram_projection (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d)
    (hu : IsUnit (M.countJointGram q)) :
    (M.countResidualGram q - M.countCrossMatrix q * (M.countJointGram q)⁻¹ *
      (M.countCrossMatrix q).transpose).PosSemidef := by
  let D := M.countDifferenceVector q
  let R := M.countResidualVector q
  have hD := M.countDifferenceVector_memLp hM q
  have hR := M.countResidualVector_memLp q
  have hpos : PositiveDefinite (secondMoment D hD) := by
    apply (operatorMatrix_posDef_iff _).mp
    rw [M.countJointGram_secondMoment hM q]
    exact (M.countJointGram_posSemidef hM q).posDef_iff_isUnit.mpr hu
  have h := secondMoment_projection_cross_lowerBound hR hD hpos
    (crossMoment R hR D hD) (fun a b => (crossMoment_bilinear R hR D hD a b).symm)
  have hm := (loewnerLE_iff_matrix _ _).mp h
  dsimp only [R, D] at hm
  simpa only [countResidualGram, operatorMatrix_comp, operatorMatrix_adjoint, matrixInverseOperator,
    (operatorMatrix d).apply_symm_apply, M.countCrossMatrix_crossMoment hM q,
    M.countJointGram_secondMoment hM q, ← Matrix.mul_assoc] using hm

end FormalDP
end

end

section

/-! Exact linearization of the actual count-law shift score, with a deterministic remainder.
Manuscript: the prior term following `eq:trans-prior-central-tail-split`. -/
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace FormalDP
variable {d n : ℕ}

/-- Centered full count coordinate, including the baseline category. -/
def centeredCountCoordinate (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Option (Fin d)) : ℝ :=
  (c.val a : ℝ) - (n : ℝ) * categoricalWeight q.val a

/-- The manuscript's linear approximation to the count shift score. -/
def countPriorLinear (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Fin d) : ℝ :=
  centeredCountCoordinate q c none / ((n : ℝ) * categoricalWeight q.val none) -
    centeredCountCoordinate q c (some a) / ((n : ℝ) * categoricalWeight q.val (some a))

/-- Exact nonlinear remainder; its denominator is positive even at a zero target count. -/
def countPriorRemainder (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Fin d) : ℝ :=
  -(1 + (centeredCountCoordinate q c (some a) + 1) * countPriorLinear q c a) /
    ((c.val (some a) : ℝ) + 1)

/-- Exact linearization of the true count score, on precisely the nonempty-baseline region. -/
theorem countPriorDifference_linearization (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Fin d)
    (hn : 0 < n) (hc : 0 < c.val none) :
    countPriorDifference q a c = countPriorLinear q c a + countPriorRemainder q c a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq0 := (categoricalWeight_pos q none).ne'
  have hqa := (categoricalWeight_pos q (some a)).ne'
  have hm : (c.val (some a) : ℝ) + 1 ≠ 0 := by positivity
  simp only [countPriorDifference, ite_eq_left hc, countPriorLinear, countPriorRemainder, centeredCountCoordinate]
  field_simp
  ring

/-- The exact remainder has a deterministic numerator bound before any tail estimate is used. -/
theorem countPriorRemainder_abs_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Fin d) :
    |countPriorRemainder q c a| ≤
      (1 + (|centeredCountCoordinate q c (some a)| + 1) * |countPriorLinear q c a|) /
        ((c.val (some a) : ℝ) + 1) := by
  have hm : 0 < (c.val (some a) : ℝ) + 1 := by positivity
  rw [countPriorRemainder, abs_div, abs_neg, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  calc
    _ ≤ |(1 : ℝ)| + |(centeredCountCoordinate q c (some a) + 1) * countPriorLinear q c a| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_one]
      gcongr
      simpa using abs_add_le (centeredCountCoordinate q c (some a)) 1

/-- A common interior margin and coordinate-deviation bounds control the linear term. -/
theorem countPriorLinear_abs_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Fin d) (hn : 0 < n)
    {η Δ : ℝ} (hη : 0 < η) (hq : ∀ b, η ≤ categoricalWeight q.val b)
    (h0 : |centeredCountCoordinate q c none| ≤ Δ)
    (ha : |centeredCountCoordinate q c (some a)| ≤ Δ) :
    |countPriorLinear q c a| ≤ 2 * Δ / ((n : ℝ) * η) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := mul_pos hn' hη
  have hb (b : Option (Fin d)) : 0 < (n : ℝ) * categoricalWeight q.val b := mul_pos hn' (categoricalWeight_pos q b)
  have hd (b : Option (Fin d)) : (n : ℝ) * η ≤ (n : ℝ) * categoricalWeight q.val b := mul_le_mul_of_nonneg_left (hq b) hn'.le
  have hdiv (b : Option (Fin d)) (h : |centeredCountCoordinate q c b| ≤ Δ) :
      |centeredCountCoordinate q c b / ((n : ℝ) * categoricalWeight q.val b)| ≤ Δ / ((n : ℝ) * η) := by
    rw [abs_div, abs_of_pos (hb b)]
    exact div_le_div₀ ((abs_nonneg _).trans h) h hp (hd b)
  unfold countPriorLinear
  have h := abs_sub_le (centeredCountCoordinate q c none / ((n : ℝ) * categoricalWeight q.val none)) 0
    (centeredCountCoordinate q c (some a) / ((n : ℝ) * categoricalWeight q.val (some a)))
  simp only [sub_zero, zero_sub, abs_neg] at h
  calc
    _ ≤ _ := h
    _ ≤ Δ / ((n : ℝ) * η) + Δ / ((n : ℝ) * η) := add_le_add (hdiv none h0) (hdiv (some a) ha)
    _ = _ := by ring

/-- On a central region, the target-count denominator has a common positive lower bound. -/
theorem countPrior_denominator_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Fin d) (hn : 0 < n)
    {η Δ : ℝ} (hη : 0 < η) (hqa : η ≤ categoricalWeight q.val (some a))
    (ha : |centeredCountCoordinate q c (some a)| ≤ Δ)
    (hΔ : Δ ≤ (n : ℝ) * η / 2) :
    0 < (n : ℝ) * η / 2 ∧ (n : ℝ) * η / 2 ≤ (c.val (some a) : ℝ) + 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := (abs_le.mp ha).1
  have hq := mul_le_mul_of_nonneg_left hqa hn'.le
  dsimp only [centeredCountCoordinate] at hl
  exact ⟨by positivity, by linarith⟩

/-- Uniform deterministic remainder estimate in terms of a common coordinate-deviation bound.
This retains the full expression before choosing the manuscript's n^(2/3) central radius. -/
theorem countPriorRemainder_central_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Fin d) (hn : 0 < n)
    {η Δ : ℝ} (hη : 0 < η) (hq : ∀ b, η ≤ categoricalWeight q.val b)
    (h0 : |centeredCountCoordinate q c none| ≤ Δ)
    (ha : |centeredCountCoordinate q c (some a)| ≤ Δ)
    (hΔ : Δ ≤ (n : ℝ) * η / 2) :
    |countPriorRemainder q c a| ≤
      (1 + (Δ + 1) * (2 * Δ / ((n : ℝ) * η))) / ((n : ℝ) * η / 2) := by
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans ha
  have hl := countPriorLinear_abs_le q c a hn hη hq h0 ha
  obtain ⟨hd0, hd⟩ := countPrior_denominator_le q c a hn hη (hq (some a)) ha hΔ
  apply (countPriorRemainder_abs_le q c a).trans
  apply div_le_div₀
  · positivity
  · gcongr
  · exact hd0
  · exact hd

/-- A central region also avoids the baseline-zero boundary once its deterministic lower bound
exceeds zero. No probability or tail assumption is hidden in the linearization call. -/
theorem countPrior_central_baseline_pos (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (hn : 0 < n)
    {η Δ : ℝ} (hη : 0 < η) (hq : η ≤ categoricalWeight q.val none)
    (h0 : |centeredCountCoordinate q c none| ≤ Δ)
    (hΔ : Δ ≤ (n : ℝ) * η / 2) : 0 < c.val none := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) * η := mul_pos hn' hη
  have hq' := mul_le_mul_of_nonneg_left hq hn'.le
  have hl := (abs_le.mp h0).1
  dsimp only [centeredCountCoordinate] at hl
  have hc : 0 < (c.val none : ℝ) := by linarith
  exact_mod_cast hc

/-- Complete central-region approximation of the actual count score.
Baseline positivity and the exact remainder representation are derived internally. -/
theorem countPriorDifference_central_error_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Fin d) (hn : 0 < n)
    {η Δ : ℝ} (hη : 0 < η) (hq : ∀ b, η ≤ categoricalWeight q.val b)
    (h0 : |centeredCountCoordinate q c none| ≤ Δ)
    (ha : |centeredCountCoordinate q c (some a)| ≤ Δ)
    (hΔ : Δ ≤ (n : ℝ) * η / 2) :
    |countPriorDifference q a c - countPriorLinear q c a| ≤
      (1 + (Δ + 1) * (2 * Δ / ((n : ℝ) * η))) / ((n : ℝ) * η / 2) := by
  rw [countPriorDifference_linearization q c a hn
    (countPrior_central_baseline_pos q c hn hη (hq none) h0 hΔ), add_sub_cancel_left]
  exact countPriorRemainder_central_le q c a hn hη hq h0 ha hΔ

/-- Summing a categorical score coordinate counts its positive and baseline occurrences. -/
theorem categoricalSumScore_coordinate (q : CategoricalParameter d)
    (S : Dataset (Option (Fin d)) n) (a : Fin d) :
    (iidScore (categoricalProbabilityScore q) n).toFun S a =
      (datasetCounts S (some a) : ℝ) / categoricalWeight q.val (some a) -
        (datasetCounts S none : ℝ) / categoricalWeight q.val none := by
  change (∑ j, categoricalScoreVector q (S j)) a = _
  change (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) a) (∑ j, categoricalScoreVector q (S j)) = _
  rw [map_sum]
  change (∑ j, categoricalScore q.val (S j) a) = _
  rw [← Fintype.sum_fiberwise S (fun j => categoricalScore q.val (S j) a)]
  have hs (b : Option (Fin d)) :
      (∑ j : {j // S j = b}, categoricalScore q.val (S j) a) =
        (datasetCounts S b : ℝ) * categoricalScore q.val b a := by
    calc
      _ = ∑ _ : {j // S j = b}, categoricalScore q.val b a :=
        Finset.sum_congr rfl (fun j _ => by rw [j.property])
      _ = _ := by simp [datasetCounts, Fintype.card_subtype, nsmul_eq_mul]
  simp_rw [hs]
  simp [categoricalScore, categoricalWeight, mul_ite, mul_neg, div_eq_mul_inv, sub_eq_add_neg, add_comm]

/-- The linear approximation is precisely minus the average of the actual iid score.
No positivity of a sample count is needed; only the sample size is positive. -/
theorem countPriorLinear_eq_average_score (q : CategoricalParameter d)
    (S : Dataset (Option (Fin d)) n) (a : Fin d) (hn : 0 < n) :
    countPriorLinear q (datasetCountProfile S) a =
      -(n : ℝ)⁻¹ * (iidScore (categoricalProbabilityScore q) n).toFun S a := by
  rw [categoricalSumScore_coordinate]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq0 := (categoricalWeight_pos q none).ne'
  have hqa := (categoricalWeight_pos q (some a)).ne'
  simp only [countPriorLinear, centeredCountCoordinate, datasetCountProfile]
  field_simp
  ring

/-- Exact second moment of the linear term on the genuine count experiment. -/
theorem countPriorLinear_secondMoment (q : CategoricalParameter d) (a b : Fin d) (hn : 0 < n) :
    (∫ c, countPriorLinear q c a * countPriorLinear q c b ∂(iidCountLaw (categoricalLaw q) n)) =
      (n : ℝ)⁻¹ * categoricalPrecision q.val a b := by
  rw [iidCountLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable (fun c : DatasetCountProfile (Option (Fin d)) n =>
      countPriorLinear q c a * countPriorLinear q c b)).aestronglyMeasurable]
  simp_rw [countPriorLinear_eq_average_score q _ _ hn]
  have hm : operatorMatrix d (fisherInformation (iidScore (categoricalProbabilityScore q) n)) =
      (n : ℝ) • categoricalPrecision q.val := by
    rw [iidScore_fisher, map_smul, categoricalProbabilityScore_fisher]
  have hab := congrArg (fun A => A a b) hm
  rw [← secondMoment_score, secondMoment_matrix_apply] at hab
  have he : (fun S => (-(n : ℝ)⁻¹ * (iidScore (categoricalProbabilityScore q) n).toFun S a) *
      (-(n : ℝ)⁻¹ * (iidScore (categoricalProbabilityScore q) n).toFun S b)) =
      (fun S => ((n : ℝ)⁻¹)^2 * ((iidScore (categoricalProbabilityScore q) n).toFun S a *
        (iidScore (categoricalProbabilityScore q) n).toFun S b)) := by funext S; ring
  rw [he, integral_const_mul, hab]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- Linear coordinates have actual L² moments, independently of any asymptotic approximation. -/
theorem countPriorLinear_memLp (q : CategoricalParameter d) (a : Fin d) :
    MemLp (fun c : DatasetCountProfile (Option (Fin d)) n => countPriorLinear q c a)
      2 (iidCountLaw (categoricalLaw q) n) :=
  (SimpleFunc.ofFinite _).memLp_of_isFiniteMeasure 2 _

/-- The linear approximation is exactly centered under the actual count law. -/
theorem countPriorLinear_centered (q : CategoricalParameter d) (a : Fin d) (hn : 0 < n) :
    (∫ c, countPriorLinear q c a ∂(iidCountLaw (categoricalLaw q) n)) = 0 := by
  rw [iidCountLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable (fun c : DatasetCountProfile (Option (Fin d)) n =>
      countPriorLinear q c a)).aestronglyMeasurable]
  simp_rw [countPriorLinear_eq_average_score q _ _ hn]
  rw [integral_const_mul]
  let e := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) a
  have hi := e.integral_comp_comm ((iidScore (categoricalProbabilityScore q) n).memLp.integrable (by norm_num))
  rw [(iidScore (categoricalProbabilityScore q) n).centered, map_zero] at hi
  change (∫ S, (iidScore (categoricalProbabilityScore q) n).toFun S a ∂(iidLaw (categoricalLaw q) n)) = 0 at hi
  rw [hi, mul_zero]

/-- Exact full matrix second moment of the linear approximation. -/
theorem countPriorLinear_gram (q : CategoricalParameter d) (hn : 0 < n) :
    (fun a b : Fin d => ∫ c, countPriorLinear q c a * countPriorLinear q c b
      ∂(iidCountLaw (categoricalLaw q) n)) = (n : ℝ)⁻¹ • categoricalPrecision q.val := by
  ext a b
  exact countPriorLinear_secondMoment q a b hn

/-- Globally, each centered count coordinate is bounded by the sample size. -/
theorem centeredCountCoordinate_abs_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Option (Fin d)) :
    |centeredCountCoordinate q c a| ≤ (n : ℝ) := by
  have hc : (c.val a : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (countRepresentative_counts c ▸ datasetCounts_le (countRepresentative c) a)
  have hq := mul_le_mul_of_nonneg_left (categoricalWeight_le_one q a) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hp := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (categoricalWeight_pos q a).le
  have hc0 : (0 : ℝ) ≤ c.val a := Nat.cast_nonneg _
  rw [centeredCountCoordinate, abs_le]
  constructor <;> linarith

/-- A global bound on the actual prior score, including the baseline-zero branch. -/
theorem countPriorDifference_abs_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Fin d)
    {η : ℝ} (hη : 0 < η) (hq : η ≤ categoricalWeight q.val none) :
    |countPriorDifference q a c| ≤ (n : ℝ) / η + 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : (c.val none : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (countRepresentative_counts c ▸ datasetCounts_le (countRepresentative c) none)
  have hc0 : (0 : ℝ) ≤ c.val none := Nat.cast_nonneg _
  have hd : η ≤ categoricalWeight q.val none * ((c.val (some a) : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (c.val (some a) : ℝ) + 1 by have := (Nat.cast_nonneg (c.val (some a)) : (0 : ℝ) ≤ _); linarith)
      (categoricalWeight_pos q none).le
    simp only [mul_one] at h
    exact hq.trans h
  have hu : categoricalWeight q.val (some a) * (c.val none : ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right (categoricalWeight_le_one q (some a)) hc0).trans (by simpa using hc)
  have hr : categoricalWeight q.val (some a) * (c.val none : ℝ) /
      (categoricalWeight q.val none * ((c.val (some a) : ℝ) + 1)) ≤ (n : ℝ) / η :=
    div_le_div₀ hn hu hη hd
  unfold countPriorDifference
  split
  · apply (abs_sub _ _).trans
    have hqa := (categoricalWeight_pos q (some a)).le
    have hq0 := (categoricalWeight_pos q none).le
    rw [abs_of_nonneg (by positivity), abs_one]
    exact add_le_add hr le_rfl
  · simp only [abs_zero]
    positivity

/-- Exponentially small prior Gram tail, with explicit dependence on the common margin. -/
theorem countPriorGram_tail_le (q : CategoricalParameter d) (a b : Fin d)
    {η t : ℝ} (hη : 0 < η) (hq : η ≤ categoricalWeight q.val none) (ht : 0 ≤ t) :
    |∫ c in {c | ∃ j, t ≤ |centeredCountCoordinate q c j|},
      countPriorDifference q a c * countPriorDifference q b c ∂iidCountLaw (categoricalLaw q) n| ≤
      ((n : ℝ) / η + 1)^2 *
        (2 * (d + 1 : ℝ) * Real.exp (-2 * t ^ 2 / (n : ℝ))) := by
  have h := iidCountLaw_tail_integral_le (categoricalLaw q) n
    (fun c => countPriorDifference q a c * countPriorDifference q b c)
    (C := ((n : ℝ) / η + 1)^2) (sq_nonneg _) ht (fun c => by
      rw [abs_mul, pow_two]
      exact mul_le_mul (countPriorDifference_abs_le q c a hη hq)
        (countPriorDifference_abs_le q c b hη hq) (abs_nonneg _) (by positivity))
  simpa [centeredCountCoordinate, measureReal_def, categoricalLaw_singleton,
    ENNReal.toReal_ofReal (categoricalWeight_pos q _).le] using h

/-- The linear Gram tail is exponentially small under the same actual count law. -/
theorem countPriorLinear_tail_le (q : CategoricalParameter d) (a b : Fin d) (hn : 0 < n)
    {η t : ℝ} (hη : 0 < η) (hq : ∀ j, η ≤ categoricalWeight q.val j) (ht : 0 ≤ t) :
    |∫ c in {c | ∃ j, t ≤ |centeredCountCoordinate q c j|},
      countPriorLinear q c a * countPriorLinear q c b ∂iidCountLaw (categoricalLaw q) n| ≤
      (2 / η)^2 * (2 * (d + 1 : ℝ) * Real.exp (-2 * t ^ 2 / (n : ℝ))) := by
  have hb (c : DatasetCountProfile (Option (Fin d)) n) (a : Fin d) :
      |countPriorLinear q c a| ≤ 2 / η := by
    have h := countPriorLinear_abs_le q c a hn hη hq
      (centeredCountCoordinate_abs_le q c none) (centeredCountCoordinate_abs_le q c (some a))
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have he : 2 * (n : ℝ) / ((n : ℝ) * η) = 2 / η := by field_simp
    rwa [he] at h
  have h := iidCountLaw_tail_integral_le (categoricalLaw q) n
    (fun c => countPriorLinear q c a * countPriorLinear q c b)
    (C := (2 / η)^2) (sq_nonneg _) ht (fun c => by
      rw [abs_mul, pow_two]
      exact mul_le_mul (hb c a) (hb c b) (abs_nonneg _) (by positivity))
  simpa [centeredCountCoordinate, measureReal_def, categoricalLaw_singleton,
    ENNReal.toReal_ofReal (categoricalWeight_pos q _).le] using h


/-- Explicit central-region remainder bound before choosing a radius sequence. -/
def countPriorRemainderBound (n : ℕ) (η t : ℝ) : ℝ :=
  (1 + (t + 1) * (2 * t / ((n : ℝ) * η))) / ((n : ℝ) * η / 2)

/-- Central Gram error controlled by the exact full linear moments. -/
theorem countPriorGram_central_error_le (q : CategoricalParameter d) (a b : Fin d)
    (hn : 0 < n) {η t δ : ℝ} (hη : 0 < η) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hq : ∀ j, η ≤ categoricalWeight q.val j) (htn : t ≤ (n : ℝ) * η / 2) :
    |∫ c in {c | ∀ j, |centeredCountCoordinate q c j| < t},
      countPriorDifference q a c * countPriorDifference q b c -
        countPriorLinear q c a * countPriorLinear q c b ∂iidCountLaw (categoricalLaw q) n| ≤
      δ / 2 * ((n : ℝ)⁻¹ * categoricalPrecision q.val a a +
        (n : ℝ)⁻¹ * categoricalPrecision q.val b b) +
        (1 + δ⁻¹) * (countPriorRemainderBound n η t)^2 := by
  have hε : 0 ≤ countPriorRemainderBound n η t := by unfold countPriorRemainderBound; positivity
  have hb (i : Fin d) (c : DatasetCountProfile (Option (Fin d)) n)
      (hc : ∀ j, |centeredCountCoordinate q c j| < t) :
      |countPriorDifference q i c - countPriorLinear q c i| ≤ countPriorRemainderBound n η t :=
    countPriorDifference_central_error_le q c i hn hη hq (hc none).le (hc (some i)).le htn
  have h := setIntegral_product_perturbation_le
    (μ := iidCountLaw (categoricalLaw q) n) (s := {c | ∀ j, |centeredCountCoordinate q c j| < t})
    (u := countPriorDifference q a) (v := countPriorDifference q b)
    ((Set.toFinite _).measurableSet) (countPriorLinear_memLp q a) (countPriorLinear_memLp q b)
    hε hδ (hb a) (hb b)
  simpa only [pow_two, countPriorLinear_secondMoment q a a hn,
    countPriorLinear_secondMoment q b b hn] using h

/-- The finite-mass definition of the prior Gram is its actual integral. -/
theorem countPriorGram_integral (q : CategoricalParameter d) (a b : Fin d) :
    countPriorGram q n a b = ∫ c, countPriorDifference q a c * countPriorDifference q b c
      ∂iidCountLaw (categoricalLaw q) n := by
  have hi : Integrable (fun c : DatasetCountProfile (Option (Fin d)) n =>
      countPriorDifference q a c * countPriorDifference q b c) (iidCountLaw (categoricalLaw q) n) :=
    ((SimpleFunc.ofFinite _).memLp_of_isFiniteMeasure 1 _).integrable le_rfl
  rw [integral_fintype hi]
  simp [countPriorGram, smul_eq_mul, mul_assoc, measureReal_def]

/-- Full nonasymptotic prior Gram error: central perturbation plus both exponential tails. -/
theorem countPriorGram_error_le (q : CategoricalParameter d) (a b : Fin d)
    (hn : 0 < n) {η t δ : ℝ} (hη : 0 < η) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hq : ∀ j, η ≤ categoricalWeight q.val j) (htn : t ≤ (n : ℝ) * η / 2) :
    |countPriorGram q n a b - (n : ℝ)⁻¹ * categoricalPrecision q.val a b| ≤
      δ / 2 * ((n : ℝ)⁻¹ * categoricalPrecision q.val a a +
        (n : ℝ)⁻¹ * categoricalPrecision q.val b b) +
        (1 + δ⁻¹) * (countPriorRemainderBound n η t)^2 +
        (((n : ℝ) / η + 1)^2 + (2 / η)^2) *
          (2 * (d + 1 : ℝ) * Real.exp (-2 * t^2 / (n : ℝ))) := by
  let μ := iidCountLaw (categoricalLaw q) n
  let C : Set (DatasetCountProfile (Option (Fin d)) n) := {c | ∀ j, |centeredCountCoordinate q c j| < t}
  let A : DatasetCountProfile (Option (Fin d)) n → ℝ := fun c => countPriorDifference q a c * countPriorDifference q b c
  let L : DatasetCountProfile (Option (Fin d)) n → ℝ := fun c => countPriorLinear q c a * countPriorLinear q c b
  have hiA : Integrable A μ := ((SimpleFunc.ofFinite A).memLp_of_isFiniteMeasure 1 _).integrable le_rfl
  have hiL : Integrable L μ := ((SimpleFunc.ofFinite L).memLp_of_isFiniteMeasure 1 _).integrable le_rfl
  have hs : MeasurableSet C := (Set.toFinite _).measurableSet
  have hc : Cᶜ = {c | ∃ j, t ≤ |centeredCountCoordinate q c j|} := by ext c; simp [C]
  have hA := integral_add_compl hs hiA
  have hL := integral_add_compl hs hiL
  have he : countPriorGram q n a b - (n : ℝ)⁻¹ * categoricalPrecision q.val a b =
      (∫ c in C, A c - L c ∂μ) + (∫ c in Cᶜ, A c ∂μ) - (∫ c in Cᶜ, L c ∂μ) := by
    rw [countPriorGram_integral, ← countPriorLinear_secondMoment q a b hn]
    rw [integral_sub hiA.integrableOn hiL.integrableOn]
    change (∫ c, A c ∂μ) - (∫ c, L c ∂μ) = _
    linarith
  rw [he]
  have hcentral := countPriorGram_central_error_le q a b hn hη ht hδ hq htn
  have hAtail := countPriorGram_tail_le (n := n) q a b hη (hq none) ht
  have hLtail := countPriorLinear_tail_le q a b hn hη hq ht
  rw [← hc] at hAtail hLtail
  have htri := (abs_sub ( (∫ c in C, A c - L c ∂μ) + ∫ c in Cᶜ, A c ∂μ)
    (∫ c in Cᶜ, L c ∂μ)).trans (add_le_add (abs_add_le _ _) le_rfl)
  dsimp only [C, A, L, μ] at htri ⊢
  dsimp only [C, A, L, μ] at hAtail hLtail
  nlinarith


/-- A parameter-free error envelope for a fixed dimension and common interior margin. -/
def countPriorGramErrorBound (d n : ℕ) (η t δ : ℝ) : ℝ :=
  2 * δ / ((n : ℝ) * η) + (1 + δ⁻¹) * (countPriorRemainderBound n η t)^2 +
    (((n : ℝ) / η + 1)^2 + (2 / η)^2) *
      (2 * (d + 1 : ℝ) * Real.exp (-2 * t^2 / (n : ℝ)))

/-- One explicit error envelope controls the full prior Gram matrix over a common interior. -/
theorem countPriorGram_norm_error_le (q : CategoricalParameter d) (hn : 0 < n)
    {η t δ : ℝ} (hη : 0 < η) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hq : ∀ j, η ≤ categoricalWeight q.val j) (htn : t ≤ (n : ℝ) * η / 2) :
    ‖countPriorGram q n - (n : ℝ)⁻¹ • categoricalPrecision q.val‖ ≤
      countPriorGramErrorBound d n η t δ := by
  have hdiag (a : Fin d) : categoricalPrecision q.val a a ≤ 2 / η := by
    have h0 := one_div_le_one_div_of_le hη (hq none)
    have ha := one_div_le_one_div_of_le hη (hq (some a))
    simp [categoricalWeight] at h0 ha
    simp only [categoricalPrecision, Matrix.add_apply, Matrix.diagonal_apply_eq,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one, div_eq_mul_inv]
    linarith
  have hB : 0 ≤ countPriorGramErrorBound d n η t δ := by
    unfold countPriorGramErrorBound; positivity
  apply (Matrix.norm_le_iff hB).mpr
  intro a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  apply (countPriorGram_error_le q a b hn hη ht hδ hq htn).trans
  have hi : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left (hdiag a) hi
  have h2 := mul_le_mul_of_nonneg_left (hdiag b) hi
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ δ / 2 by positivity)
  have he : δ / 2 * ((n : ℝ)⁻¹ * (2 / η) + (n : ℝ)⁻¹ * (2 / η)) =
      2 * δ / ((n : ℝ) * η) := by ring
  rw [he] at h3
  exact add_le_add (add_le_add h3 le_rfl) le_rfl

/-- A compact interior admits a single envelope, before radius or balancing sequences are chosen. -/
theorem countPriorGram_compact_error_bound (K : Set (CategoricalParameter d)) (hK : IsCompact K) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ (n : ℕ) (t δ : ℝ),
      0 < n → 0 ≤ t → 0 < δ → t ≤ (n : ℝ) * η / 2 →
      ∀ q ∈ K, ‖countPriorGram q n - (n : ℝ)⁻¹ • categoricalPrecision q.val‖ ≤
        countPriorGramErrorBound d n η t δ := by
  obtain ⟨η, hη, hη1, hq⟩ := categoricalCompact_margin K hK
  refine ⟨η, hη, hη1, ?_⟩
  intro n t δ hn ht hδ htn q hqK
  exact countPriorGram_norm_error_le q hn hη ht hδ (hq q hqK) htn

end FormalDP
end

end
