import FormalDP.Statistics.Models.BernoulliSample
import FormalDP.Statistics.Experiments.BernoulliComparison
import FormalDP.Probability.RandomOperatorNorm
import FormalDP.Privacy.ConditionalDefect
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Exact score identity for one coordinate of the bounded-vector experiment. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Interval RealInnerProductSpace ProbabilityTheory

namespace FormalDP

variable {m : ℕ}

private def bernoulliSignValue (c : Bool) : ℝ := if c then 1 else -1

private def bernoulliSignMeanMass (t : ℝ) (c : Bool) : ℝ :=
  (1 + bernoulliSignValue c * t) / 2

/-- The mass of a finite column of independent signs with common mean t. -/
def bernoulliSignColumnMass (t : ℝ) (c : Fin m → Bool) : ℝ :=
  ∏ i, bernoulliSignMeanMass t (c i)

private def bernoulliSignColumnDerivative (t : ℝ) (c : Fin m → Bool) : ℝ := by
  classical
  exact ∑ i, (∏ j ∈ Finset.univ.erase i, bernoulliSignMeanMass t (c j)) *
    (bernoulliSignValue (c i) / 2)

private theorem bernoulliSignColumnMass_hasDerivAt (t : ℝ) (c : Fin m → Bool) :
    HasDerivAt (fun x => bernoulliSignColumnMass x c) (bernoulliSignColumnDerivative t c) t := by
  classical
  have h (i : Fin m) : HasDerivAt (fun x => bernoulliSignMeanMass x (c i))
      (bernoulliSignValue (c i) / 2) t := by
    unfold bernoulliSignMeanMass
    simpa using (((hasDerivAt_id t).const_mul (bernoulliSignValue (c i))).const_add 1).div_const 2
  simpa only [bernoulliSignColumnMass, bernoulliSignColumnDerivative, smul_eq_mul] using
    HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h i)

private theorem bernoulliSignColumnMass_sum (t : ℝ) :
    (∑ c : Fin m → Bool, bernoulliSignColumnMass t c) = 1 := by
  classical
  unfold bernoulliSignColumnMass
  rw [← Fintype.prod_sum (fun (_ : Fin m) c => bernoulliSignMeanMass t c)]
  have h : (∑ c : Bool, bernoulliSignMeanMass t c) = 1 := by
    rw [Fintype.sum_bool]
    simp [bernoulliSignMeanMass, bernoulliSignValue]
    ring
  simp only [h, Finset.prod_const_one]

private theorem bernoulliSignColumnDerivative_eq_score {t : ℝ} (ht : 1 - t ^ 2 ≠ 0)
    (c : Fin m → Bool) :
    bernoulliSignColumnDerivative t c =
      bernoulliSignColumnMass t c * ∑ i, (bernoulliSignValue (c i) - t) / (1 - t ^ 2) := by
  classical
  unfold bernoulliSignColumnDerivative
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hw (b : Bool) : bernoulliSignValue b / 2 =
      bernoulliSignMeanMass t b * ((bernoulliSignValue b - t) / (1 - t ^ 2)) := by
    cases b <;> simp only [bernoulliSignMeanMass, bernoulliSignValue, Bool.false_eq_true,
      ↓reduceIte] <;> field_simp <;> ring
  rw [hw, ← mul_assoc, Finset.prod_erase_mul _ _ hi]
  rfl

private def bernoulliSignColumnExpectation (a : (Fin m → Bool) → ℝ) (t : ℝ) : ℝ :=
  ∑ c, bernoulliSignColumnMass t c * a c

private def bernoulliSignColumnExpectationDerivative (a : (Fin m → Bool) → ℝ) (t : ℝ) : ℝ :=
  ∑ c, bernoulliSignColumnDerivative t c * a c

private theorem bernoulliSignColumnExpectation_hasDerivAt (a : (Fin m → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (bernoulliSignColumnExpectation a) (bernoulliSignColumnExpectationDerivative a t) t := by
  classical
  unfold bernoulliSignColumnExpectation bernoulliSignColumnExpectationDerivative
  have h := HasDerivAt.sum fun c (_ : c ∈ (Finset.univ : Finset (Fin m → Bool))) =>
    (bernoulliSignColumnMass_hasDerivAt t c).mul_const (a c)
  have he : (∑ c : Fin m → Bool, fun u => bernoulliSignColumnMass u c * a c) =
      (fun u => ∑ c : Fin m → Bool, bernoulliSignColumnMass u c * a c) := by
    funext u
    simp only [Finset.sum_apply]
  rwa [he] at h

private theorem bernoulliSignColumnExpectationDerivative_const (t : ℝ) :
    (∑ c : Fin m → Bool, bernoulliSignColumnDerivative t c) = 0 := by
  have h := bernoulliSignColumnExpectation_hasDerivAt (m := m) (fun _ => 1) t
  have hc : bernoulliSignColumnExpectation (m := m) (fun _ => 1) = fun _ => 1 := by
    funext x
    simp [bernoulliSignColumnExpectation, bernoulliSignColumnMass_sum]
  rw [hc] at h
  simpa only [bernoulliSignColumnExpectationDerivative, mul_one] using
    h.unique (hasDerivAt_const t (1 : ℝ))

private theorem bernoulliSignColumnExpectationDerivative_eq_centered
    (a : (Fin m → Bool) → ℝ) {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    bernoulliSignColumnExpectationDerivative a t =
      ∑ c, bernoulliSignColumnMass t c * (a c - t) *
        ∑ i, (bernoulliSignValue (c i) - t) / (1 - t ^ 2) := by
  have hc : (∑ c, bernoulliSignColumnDerivative t c * (a c - t)) =
      bernoulliSignColumnExpectationDerivative a t := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      bernoulliSignColumnExpectationDerivative_const, zero_mul, sub_zero,
      bernoulliSignColumnExpectationDerivative]
  rw [← hc]
  apply Finset.sum_congr rfl
  intro c hc
  rw [bernoulliSignColumnDerivative_eq_score ht]
  ring

/-- Shared-score identity for one coordinate conditional on all the
other latent columns. The readout may be the conditional expectation of
any randomized estimator after fixing the complete sign matrix. -/
theorem bernoulliSignColumn_sharedScore (a : (Fin m → Bool) → ℝ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ i, ∑ c : Fin m → Bool,
      bernoulliSignColumnMass t c * ((1 / 4 - t ^ 2) / (1 - t ^ 2)) *
        (a c - t) * ((if c i then 1 else -1) - t)) =
      2 * ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        t * ∑ c : Fin m → Bool, bernoulliSignColumnMass t c * a c := by
  let f := bernoulliSignColumnExpectation a
  let f' := bernoulliSignColumnExpectationDerivative a
  let w := fun t : ℝ => 1 / 4 - t ^ 2
  let w' := fun t : ℝ => -2 * t
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hw' : Continuous w' := by dsimp [w']; fun_prop
  have hf : Continuous f := continuous_iff_continuousAt.mpr
    fun t => (bernoulliSignColumnExpectation_hasDerivAt a t).continuousAt
  have hf' : Continuous f' := by
    classical
    unfold f' bernoulliSignColumnExpectationDerivative bernoulliSignColumnDerivative
      bernoulliSignMeanMass
    fun_prop
  have hdw (t : ℝ) : HasDerivAt w (w' t) t := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    simpa only [w, w', neg_mul] using h.const_sub (1 / 4 : ℝ)
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hw.continuousOn hf.continuousOn
    (fun t _ => hdw t) (fun t _ => bernoulliSignColumnExpectation_hasDerivAt a t)
    (hw'.intervalIntegrable _ _) (hf'.intervalIntegrable _ _)
  have hw₁ : w (-(1 : ℝ) / 2) = 0 := by norm_num [w]
  have hw₂ : w (1 / 2 : ℝ) = 0 := by norm_num [w]
  rw [hw₁, hw₂, zero_mul, zero_mul, sub_self] at hip
  calc
    _ = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), w t * f' t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : (-1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 := by
        rw [uIcc_of_le (by norm_num)] at ht
        exact ht
      have hneg : 0 ≤ t + 1 / 2 := by linarith [ht'.1]
      have hpos : 0 ≤ 1 / 2 - t := by linarith [ht'.2]
      have hn : 1 - t ^ 2 ≠ 0 := ne_of_gt (by nlinarith [mul_nonneg hneg hpos])
      change (∑ i, ∑ c : Fin m → Bool, bernoulliSignColumnMass t c *
        ((1 / 4 - t ^ 2) / (1 - t ^ 2)) * (a c - t) * (bernoulliSignValue (c i) - t)) = w t * f' t
      rw [show f' t = _ from bernoulliSignColumnExpectationDerivative_eq_centered a hn,
        Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      unfold w
      ring
    _ = 0 - ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), w' t * f t := hip
    _ = _ := by
      have he : (fun t => w' t * f t) = fun t => (-2 : ℝ) * (t * f t) := by
        funext t
        unfold w'
        ring
      rw [he, intervalIntegral.integral_const_mul]
      unfold f bernoulliSignColumnExpectation
      ring


/-- The column weights are the singleton probabilities in the actual iid sign experiment. -/
theorem bernoulliSignColumnLaw_singleton (t : ℝ) (ht : |t| ≤ 1) (c : Fin m → Bool) :
    iidLaw (bernoulliSignLaw t ht) m {c} = ENNReal.ofReal (bernoulliSignColumnMass t c) := by
  have hn (b : Bool) : 0 ≤ bernoulliSignMeanMass t b := by
    obtain ⟨ha, hb⟩ := abs_le.mp ht
    cases b <;> simp only [bernoulliSignMeanMass, bernoulliSignValue,
      Bool.false_eq_true, ↓reduceIte] <;> linarith
  rw [iidLaw, Measure.pi_singleton, bernoulliSignColumnMass,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hn (c i))]
  apply Finset.prod_congr rfl
  intro i hi
  unfold bernoulliSignLaw
  cases hb : c i
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    congr 1
    change 1 - (1 + t) / 2 = (1 + bernoulliSignValue false * t) / 2
    simp only [bernoulliSignValue, Bool.false_eq_true, ↓reduceIte]
    ring
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    simp [bernoulliSignParameter, bernoulliSignMeanMass, bernoulliSignValue]

/-- Summing the score identities over coordinates, with all the other latent
columns and external randomness averaged by a coordinate-specific measure. -/
theorem bernoulliSignColumns_sharedScore {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Fin d → Measure Ω) (a : Fin d → Ω → (Fin m → Bool) → ℝ) :
    (∑ j : Fin d, ∫ z, (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ i, ∑ c : Fin m → Bool,
      bernoulliSignColumnMass t c * ((1 / 4 - t ^ 2) / (1 - t ^ 2)) *
        (a j z c - t) * ((if c i then 1 else -1) - t)) ∂μ j) =
      2 * ∑ j : Fin d, ∫ z, (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        t * ∑ c : Fin m → Bool, bernoulliSignColumnMass t c * a j z c) ∂μ j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => bernoulliSignColumn_sharedScore (a j z))

/-- Deterministic joint control of the forward score defects.
Each row uses the same vector and the weights need only lie in the unit interval. -/
theorem vectorSharedScore_weighted_rows {d : ℕ} (Z : E d →L[ℝ] E m) (u : E d) (W : Fin m → ℝ)
    (hW₀ : ∀ i, 0 ≤ W i) (hW₁ : ∀ i, W i ≤ 1) :
    ∑ i, W i * max 0 (Z u i) ≤ ‖Z‖ * ‖u‖ * Real.sqrt (∑ i, W i) := by
  have hmax (i : Fin m) : max 0 (Z u i) ≤ |Z u i| :=
    max_le (abs_nonneg _) (le_abs_self _)
  have hw : (∑ i, (W i) ^ 2) ≤ ∑ i, W i := by
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ = W i * W i := pow_two _
      _ ≤ W i * 1 := mul_le_mul_of_nonneg_left (hW₁ i) (hW₀ i)
      _ = W i := mul_one _
  have hz : Real.sqrt (∑ i : Fin m, (|Z u i|) ^ 2) = ‖Z u‖ := by
    simp only [sq_abs, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  calc
    _ ≤ ∑ i, W i * |Z u i| :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax i) (hW₀ i)
    _ ≤ Real.sqrt (∑ i, (W i) ^ 2) * Real.sqrt (∑ i : Fin m, (|Z u i|) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (∑ i, W i) * (‖Z‖ * ‖u‖) := by
      rw [hz]
      exact mul_le_mul (Real.sqrt_le_sqrt hw) (Z.le_opNorm u) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

section
variable {d : ℕ}


/-- Conditional on the mean vector, every entry of the latent sign matrix is
independent of the other entries, with the mean of its column. -/
def vectorSignMatrixLaw (m : ℕ) (θ : Fin d → ℝ) (hθ : ∀ j, |θ j| ≤ 1) :
    Measure ((Fin m × Fin d) → Bool) :=
  Measure.pi (fun ij : Fin m × Fin d => bernoulliSignLaw (θ ij.2) (hθ ij.2))

instance vectorSignMatrixLaw_isProbability (m : ℕ) (θ : Fin d → ℝ) (hθ : ∀ j, |θ j| ≤ 1) :
    IsProbabilityMeasure (vectorSignMatrixLaw m θ hθ) := by
  unfold vectorSignMatrixLaw
  infer_instance

/-- Independent Bernoulli signs with a separate mean at each matrix entry. -/
def vectorIndependentSignMatrixLaw (m : ℕ) (θ : (Fin m × Fin d) → ℝ) (hθ : ∀ j, |θ j| ≤ 1) :
    Measure ((Fin m × Fin d) → Bool) :=
  Measure.pi (fun ij : Fin m × Fin d => bernoulliSignLaw (θ ij) (hθ ij))

instance vectorIndependentSignMatrixLaw_isProbability (m : ℕ) (θ : (Fin m × Fin d) → ℝ) (hθ : ∀ j, |θ j| ≤ 1) :
    IsProbabilityMeasure (vectorIndependentSignMatrixLaw m θ hθ) := by
  unfold vectorIndependentSignMatrixLaw
  infer_instance

private def vectorCenteredSignEntry (t : ℝ) (b : Bool) : ℝ :=
  (if b then 1 else -1) - t

/-- The matrix with entries equal to the observed sign minus its population mean. -/
def vectorIndependentCenteredSignOperator (θ : (Fin m × Fin d) → ℝ) (x : (Fin m × Fin d) → Bool) :
    E d →L[ℝ] E m :=
  ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis).symm
      (fun i j => vectorCenteredSignEntry (θ (i, j)) (x (i, j)))).toContinuousLinearMap

theorem vectorIndependentCenteredSignOperator_matrix_apply (θ : (Fin m × Fin d) → ℝ)
    (x : (Fin m × Fin d) → Bool) (i : Fin m) (j : Fin d) :
    rectangularOperatorMatrix (vectorIndependentCenteredSignOperator θ x) i j =
      ((if x (i, j) then 1 else -1) - θ (i, j)) := by
  let e := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let M : Matrix (Fin m) (Fin d) ℝ := fun i j => vectorCenteredSignEntry (θ (i, j)) (x (i, j))
  change e (e.symm M) i j = M i j
  rw [e.apply_symm_apply]

/-- The actual centered latent sign-matrix operator has the required spectral
second moment uniformly over the conditional means. -/
theorem vectorIndependentCenteredSignOperator_secondMoment_le (hd : 0 < d) (hm : 0 < m)
    (θ : (Fin m × Fin d) → ℝ) (hθ : ∀ j, |θ j| ≤ 1) :
    (∫ x, ‖vectorIndependentCenteredSignOperator (m := m) θ x‖ ^ 2 ∂vectorIndependentSignMatrixLaw m θ hθ) ≤
      80 * ((d : ℝ) + m) := by
  classical
  let Ω := (Fin m × Fin d) → Bool
  let P := vectorIndependentSignMatrixLaw m θ hθ
  let Z := vectorIndependentCenteredSignOperator (m := m) θ
  let a := fun ij : Fin m × Fin d => -1 - θ ij
  let q := fun x : Ω => ‖Z x‖ ^ 2
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (vectorIndependentSignMatrixLaw m θ hθ))
  have hq : Integrable q P := by
    apply (integrable_const (∑ x : Ω, q x)).mono' (measurable_of_finite _).aestronglyMeasurable
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun y _ => sq_nonneg ‖Z y‖) (Finset.mem_univ x)
  let Q := fun ij : Fin m × Fin d => bernoulliSignLaw (θ ij) (hθ ij)
  have hInd : iIndepFun (fun ij : Fin m × Fin d => fun x : Ω => x ij) P :=
    iIndepFun_pi (μ := Q) (fun _ => aemeasurable_id)
  refine euclideanRandomOpNorm_secondMoment_le_of_boundedEntries hd hm Z hq ?_ a ?_ ?_ ?_
  · simp only [Z, vectorIndependentCenteredSignOperator_matrix_apply]
    exact hInd.comp (fun ij => vectorCenteredSignEntry (θ ij)) (fun _ => measurable_of_finite _)
  · intro ij
    exact (measurable_of_finite _).aemeasurable
  · intro ij
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [show rectangularOperatorMatrix (Z x) ij.1 ij.2 =
      vectorCenteredSignEntry (θ ij) (x ij) from vectorIndependentCenteredSignOperator_matrix_apply θ x _ _]
    change (if x ij then (1 : ℝ) else -1) - θ ij ∈ Icc _ _
    dsimp [a]
    cases x ij
    · simp [Set.mem_Icc]
    · simp [Set.mem_Icc]
      linarith
  · intro ij
    simp only [Z, vectorIndependentCenteredSignOperator_matrix_apply]
    have hPr := measurePreserving_eval Q ij
    have hr := integral_map (μ := P) (φ := fun x : Ω => x ij)
      (f := vectorCenteredSignEntry (θ ij)) hPr.measurable.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable
    rw [show P.map (fun x : Ω => x ij) = Q ij from hPr.map_eq] at hr
    change (∫ x : Ω, vectorCenteredSignEntry (θ ij) (x ij) ∂P) = 0
    rw [← hr]
    change (∫ b, vectorCenteredSignEntry (θ ij) b
      ∂bernoulliSignLaw (θ ij) (hθ ij)) = 0
    rw [bernoulliSignLaw, integral_bernoulliMeasure]
    simp only [bernoulliSignParameter, vectorCenteredSignEntry, Bool.false_eq_true, ↓reduceIte,
      smul_eq_mul]
    ring


/-- A centered sign matrix when the mean depends only on its column. -/
def vectorCenteredSignOperator (θ : Fin d → ℝ) (x : (Fin m × Fin d) → Bool) :
    E d →L[ℝ] E m :=
  vectorIndependentCenteredSignOperator (fun ij => θ ij.2) x

/-- The homogeneous-column case of the spectral second-moment bound. -/
theorem vectorCenteredSignOperator_secondMoment_le (hd : 0 < d) (hm : 0 < m)
    (θ : Fin d → ℝ) (hθ : ∀ j, |θ j| ≤ 1) :
    (∫ x, ‖vectorCenteredSignOperator (m := m) θ x‖ ^ 2 ∂vectorSignMatrixLaw m θ hθ) ≤
      80 * ((d : ℝ) + m) :=
  vectorIndependentCenteredSignOperator_secondMoment_le hd hm (fun ij => θ ij.2)
    (fun ij => hθ ij.2)


end


/-- In the shared-score identity the correlation is at least d/12 when the
quadratic error is at most d/48 and the parameter's second moment is d/12. -/
theorem vectorSharedScore_correlation_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (Θ Y : Ω → E d) (hΘm : Measurable Θ) (hYm : Measurable Y)
    (hΘi : Integrable (fun ω => ‖Θ ω‖ ^ 2) μ)
    (hRi : Integrable (fun ω => ‖Y ω - Θ ω‖ ^ 2) μ)
    (hΘ : (∫ ω, ‖Θ ω‖ ^ 2 ∂μ) = (d : ℝ) / 12)
    (hR : (∫ ω, ‖Y ω - Θ ω‖ ^ 2 ∂μ) ≤ (d : ℝ) / 48) :
    (d : ℝ) / 12 ≤ 2 * ∫ ω, ⟪Θ ω, Y ω⟫ ∂μ := by
  have hInner : Integrable (fun ω => ⟪Θ ω, Y ω⟫) μ := by
    refine ((hΘi.const_mul (3 / 2)).add (hRi.const_mul (1 / 2))).mono' (by fun_prop) ?_
    refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hY : ‖Y ω‖ ≤ ‖Θ ω‖ + ‖Y ω - Θ ω‖ := by
      have h := norm_add_le (Θ ω) (Y ω - Θ ω)
      have he : Θ ω + (Y ω - Θ ω) = Y ω := by abel
      rwa [he] at h
    have hBound := (abs_real_inner_le_norm (Θ ω) (Y ω)).trans
      (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
    dsimp
    nlinarith [sq_nonneg (‖Θ ω‖ - ‖Y ω - Θ ω‖)]
  have hP (ω : Ω) : (3 / 2 : ℝ) * ‖Θ ω‖ ^ 2 - 2 * ‖Y ω - Θ ω‖ ^ 2 ≤
      2 * ⟪Θ ω, Y ω⟫ := by
    have he : ⟪Θ ω, Y ω⟫ = ‖Θ ω‖ ^ 2 + ⟪Θ ω, Y ω - Θ ω⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have hh := (abs_le.mp (abs_real_inner_le_norm (Θ ω) (Y ω - Θ ω))).1
    nlinarith [sq_nonneg (‖Θ ω‖ / 2 - ‖Y ω - Θ ω‖)]
  have h := integral_mono ((hΘi.const_mul (3 / 2)).sub (hRi.const_mul 2))
    (hInner.const_mul 2) hP
  change (∫ ω, (3 / 2 : ℝ) * ‖Θ ω‖ ^ 2 - 2 * ‖Y ω - Θ ω‖ ^ 2 ∂μ) ≤ _ at h
  rw [integral_sub (hΘi.const_mul _) (hRi.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hΘ] at h
  linarith



/-- The common score vector controls the sum of the forward density excesses.
The squared operator norm depends only on the input, so the conditional
defect allowance can be averaged before taking the square root. -/
theorem vectorSharedScore_expected_weighted_rows
    {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated B Y] {d m : ℕ}
    (μ : Measure B) [SFinite μ] (K : Kernel B Y) [IsFiniteKernel K]
    (L : Fin m → Kernel B Y) [∀ i, IsFiniteKernel (L i)]
    (a b : Fin m → B → ℝ≥0∞) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hat : ∀ i x, a i x ≠ ⊤)
    (hDP : ∀ i x (A : Set Y), MeasurableSet A → K x A ≤ a i x * L i x A + b i x)
    (Z : B → (E d →L[ℝ] E m)) (hZ : Measurable Z)
    (U : B × Y → E d) (hU : Measurable U) :
    (∫⁻ z, ∑ i, kernelDefectWeight K (L i) (a i) z * ENNReal.ofReal (max 0 (Z z.1 (U z) i))
      ∂(μ ⊗ₘ K)) ≤
      (∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) ∂(μ ⊗ₘ K)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (‖Z x‖ ^ 2) * ∑ i, b i x ∂μ) ^ (1 / 2 : ℝ) := by
  let W := fun (i : Fin m) (z : B × Y) => kernelDefectWeight K (L i) (a i) z
  let S := fun z : B × Y => ∑ i, W i z
  let F := fun z : B × Y => ENNReal.ofReal ‖U z‖
  let G := fun z : B × Y => ENNReal.ofReal ‖Z z.1‖ * S z ^ (1 / 2 : ℝ)
  let Q := fun x : B => ENNReal.ofReal (‖Z x‖ ^ 2)
  have hW1 (i : Fin m) (z : B × Y) : W i z ≤ 1 := kernelDefectWeight_le_one _ _ _ _
  have hWt (i : Fin m) (z : B × Y) : W i z ≠ ⊤ :=
    ne_of_lt ((hW1 i z).trans_lt ENNReal.one_lt_top)
  have hSt (z : B × Y) : S z ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ => hWt i z)
  have hWm (i : Fin m) : Measurable (W i) := kernelDefectWeight_measurable _ _ _ (ha i)
  have hSm : Measurable S := Finset.measurable_fun_sum _ (fun i _ => hWm i)
  have hFm : Measurable F := hU.norm.ennreal_ofReal
  have hGm : Measurable G :=
    ((hZ.comp measurable_fst).norm.ennreal_ofReal).mul (hSm.pow_const _)
  have hQm : Measurable Q := (hZ.norm.pow_const _).ennreal_ofReal
  have hpoint (z : B × Y) : ∑ i, W i z * ENNReal.ofReal (max 0 (Z z.1 (U z) i)) ≤ F z * G z := by
    have hs := vectorSharedScore_weighted_rows (Z z.1) (U z) (fun i => (W i z).toReal)
      (fun _ => ENNReal.toReal_nonneg) (fun i => by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hW1 i z))
    have hL :
        ENNReal.ofReal (∑ i, (W i z).toReal * max 0 (Z z.1 (U z) i)) =
          ∑ i, W i z * ENNReal.ofReal (max 0 (Z z.1 (U z) i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ENNReal.toReal_nonneg (le_max_left _ _))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hWt i z)]
    have hR :
        ENNReal.ofReal (‖Z z.1‖ * ‖U z‖ * Real.sqrt (∑ i, (W i z).toReal)) = F z * G z := by
      have hSr := ENNReal.toReal_sum (s := (Finset.univ : Finset (Fin m)))
        (f := fun i => W i z) (fun i _ => hWt i z)
      change (S z).toReal = _ at hSr
      rw [← hSr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
        Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
        ENNReal.ofReal_toReal (hSt z)]
      unfold F G
      ring
    exact hL ▸ hR ▸ ENNReal.ofReal_le_ofReal hs
  have hFsq (z : B × Y) : F z ^ (2 : ℝ) = ENNReal.ofReal (‖U z‖ ^ 2) := by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  have hGsq (z : B × Y) : G z ^ (2 : ℝ) = Q z.1 * S z := by
    dsimp [G, Q]
    rw [ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hMass :
      (∫⁻ z, Q z.1 * S z ∂(μ ⊗ₘ K)) ≤ ∫⁻ x, Q x * ∑ i, b i x ∂μ := calc
    _ = ∑ i, ∫⁻ z, Q z.1 * W i z ∂(μ ⊗ₘ K) := by
      simp_rw [S, Finset.mul_sum]
      exact lintegral_finsetSum _ (fun i _ => (hQm.comp measurable_fst).mul (hWm i))
    _ ≤ ∑ i, ∫⁻ x, Q x * b i x ∂μ :=
      Finset.sum_le_sum fun i _ => kernelDefectWeight_compProd_lintegral_le K (L i)
        (a i) (b i) (ha i) (hat i) (hDP i) μ Q hQm
    _ ≤ _ := by
      simp_rw [Finset.mul_sum]
      exact (lintegral_finsetSum _ (fun i _ => hQm.mul (hb i))).symm.le
  calc
    _ ≤ ∫⁻ z, F z * G z ∂(μ ⊗ₘ K) := lintegral_mono hpoint
    _ ≤ (∫⁻ z, F z ^ (2 : ℝ) ∂(μ ⊗ₘ K)) ^ (1 / 2 : ℝ) *
        (∫⁻ z, G z ^ (2 : ℝ) ∂(μ ⊗ₘ K)) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
        hFm.aemeasurable hGm.aemeasurable
    _ ≤ _ := by
      simp_rw [hFsq, hGsq]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow hMass (by norm_num)) _

end FormalDP
