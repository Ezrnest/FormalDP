import FormalDP.Analysis.Asymptotics
import FormalDP.Statistics.Experiments.RefiningPartition
import FormalDP.Statistics.Scores.Moments.SecondMoment
import FormalDP.Probability.Counts
import Mathlib.Probability.Moments.Covariance

/-!
# Efficient finite-partition influences

The actual readout `T = J I⁻¹ Bᵀ diag(π)⁻¹` and its finite-valued influence
for `lem:finite-alphabet-sampling-attainment`,
`lem:influence-estimator-attainment`, and `eq:sampling-influence-estimator`.
The identities use full raw cell coordinates, before any half-L¹ embedding.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace Matrix
namespace FormalDP

variable {X C : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {P : Measure X} [IsProbabilityMeasure P] {p m : ℕ}

attribute [local instance] Classical.propDecidable

/-- The efficient full-count readout for a fixed positive partition. -/
def finitePartitionReadout (s : Score P p) (f : X → C)
    (J : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) C ℝ := by
  classical
  exact J * (finitePartitionInformationMatrix s f)⁻¹ *
    (finitePartitionScoreMatrix s f).transpose *
    Matrix.diagonal (fun c => (P.real (f ⁻¹' {c}))⁻¹)

omit [MeasurableSpace C] [MeasurableSingletonClass C] [IsProbabilityMeasure P] in
/-- The readout recovers the target derivative exactly. -/
theorem finitePartitionReadout_score (s : Score P p) (f : X → C)
    (J : Matrix (Fin m) (Fin p) ℝ)
    (hI : (finitePartitionInformationMatrix s f).PosDef) :
    finitePartitionReadout s f J * finitePartitionScoreMatrix s f = J := by
  classical
  have hi := Matrix.nonsing_inv_mul (finitePartitionInformationMatrix s f)
    (isUnit_iff_ne_zero.mpr hI.det_pos.ne')
  calc
    _ = J * ((finitePartitionInformationMatrix s f)⁻¹ *
        finitePartitionInformationMatrix s f) := by
      simp only [finitePartitionReadout, finitePartitionInformationMatrix, Matrix.mul_assoc]
    _ = J := by rw [hi, Matrix.mul_one]

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Multiplying the readout by the cell-mass diagonal cancels its cellwise
normalization. Every retained cell has genuinely nonzero mass. -/
theorem finitePartitionReadout_mul_mass (s : Score P p) (f : X → C)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) :
    finitePartitionReadout s f J * Matrix.diagonal (fun c => P.real (f ⁻¹' {c})) =
      J * (finitePartitionInformationMatrix s f)⁻¹ * (finitePartitionScoreMatrix s f).transpose := by
  classical
  have hd : Matrix.diagonal (fun c => (P.real (f ⁻¹' {c}))⁻¹) *
      Matrix.diagonal (fun c => P.real (f ⁻¹' {c})) = (1 : Matrix C C ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    have he : (fun c => (P.real (f ⁻¹' {c}))⁻¹ * P.real (f ⁻¹' {c})) = fun _ => (1 : ℝ) := by
      funext c
      exact inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩)
    rw [he, Matrix.diagonal_one]
  simp only [finitePartitionReadout, Matrix.mul_assoc, hd, Matrix.mul_one]

/-- The cell score rows sum to zero under the actual centered score. -/
theorem finitePartitionScoreMatrix_sum (s : Score P p) (f : X → C) (hf : Measurable f)
    (i : Fin p) : ∑ c, finitePartitionScoreMatrix s f c i = 0 := by
  have hsum := setIntegral_finite_fibers f hf s.toFun
    (s.memLp.integrable (by norm_num)) Set.univ
  simp only [Set.preimage_univ, setIntegral_univ, Set.mem_univ, Finset.filter_true,
    s.centered] at hsum
  have hc := congrArg (fun v : E p => v i) hsum.symm
  change ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ))
    (∑ c, ∫ x in f ⁻¹' {c}, s.toFun x ∂P)) i = 0 at hc
  rw [map_sum] at hc
  simpa only [Finset.sum_apply, PiLp.continuousLinearEquiv_apply,
    finitePartitionScoreMatrix] using hc

/-- The fixed readout annihilates the center cell probabilities. -/
theorem finitePartitionReadout_centered (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) :
    finitePartitionReadout s f J *ᵥ (fun c => P.real (f ⁻¹' {c})) = 0 := by
  classical
  have hmass : Matrix.diagonal (fun c => P.real (f ⁻¹' {c})) *ᵥ (fun _ => (1 : ℝ)) =
      (fun c => P.real (f ⁻¹' {c})) := by ext c; simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  rw [← hmass, Matrix.mulVec_mulVec, finitePartitionReadout_mul_mass s f J hp,
    ← Matrix.mulVec_mulVec]
  have hz : (finitePartitionScoreMatrix s f).transpose *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using finitePartitionScoreMatrix_sum s f hf i
  rw [hz, Matrix.mulVec_zero]

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The readout's uncentered sampling second moment equals inverse Fisher. -/
theorem finitePartitionReadout_secondMoment (s : Score P p) (f : X → C)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0)
    (hI : (finitePartitionInformationMatrix s f).PosDef) :
    finitePartitionReadout s f J * Matrix.diagonal (fun c => P.real (f ⁻¹' {c})) *
      (finitePartitionReadout s f J).transpose =
      J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose := by
  classical
  rw [finitePartitionReadout_mul_mass s f J hp, Matrix.mul_assoc,
    ← Matrix.transpose_mul, finitePartitionReadout_score s f J hI]

/-- The same identity for the full categorical covariance, including the
baseline category and its rank-one centering correction. -/
theorem finitePartitionReadout_covariance (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0)
    (hI : (finitePartitionInformationMatrix s f).PosDef) :
    finitePartitionReadout s f J *
      (Matrix.diagonal (fun c => P.real (f ⁻¹' {c})) -
        Matrix.vecMulVec (fun c => P.real (f ⁻¹' {c})) (fun c => P.real (f ⁻¹' {c}))) *
      (finitePartitionReadout s f J).transpose =
      J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose := by
  classical
  rw [Matrix.mul_sub, Matrix.sub_mul, finitePartitionReadout_secondMoment s f J hp hI,
    Matrix.mul_vecMulVec, finitePartitionReadout_centered s f hf J hp]
  simp

/-- The actual finite-valued influence, defined on every input record. -/
def finitePartitionInfluence (s : Score P p) (f : X → C)
    (J : Matrix (Fin m) (Fin p) ℝ) : X → E m :=
  fun x => WithLp.toLp 2 (fun i => finitePartitionReadout s f J i (f x))

omit [MeasurableSpace C] [MeasurableSingletonClass C] [IsProbabilityMeasure P] in
/-- Every record, including center-null records, obeys this finite bound. -/
theorem finitePartitionInfluence_norm_le (s : Score P p) (f : X → C)
    (J : Matrix (Fin m) (Fin p) ℝ) (x : X) :
    ‖finitePartitionInfluence s f J x‖ ≤
      ∑ c, ‖WithLp.toLp 2 (fun i => finitePartitionReadout s f J i c)‖ :=
  Finset.single_le_sum
    (fun c _ => norm_nonneg (WithLp.toLp 2 (fun i => finitePartitionReadout s f J i c)))
    (Finset.mem_univ (f x))

omit [IsProbabilityMeasure P] in
/-- Measurability is obtained from the actual finite observation. -/
theorem finitePartitionInfluence_measurable (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ) :
    Measurable (finitePartitionInfluence s f J) :=
  (measurable_of_finite (fun c => WithLp.toLp 2
    (fun i => finitePartitionReadout s f J i c))).comp hf

omit [IsProbabilityMeasure P] in
/-- All moments are finite under every finite observation law, not only the
center law used to choose the partition and readout. -/
theorem finitePartitionInfluence_memLp (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (Q : Measure X) [IsFiniteMeasure Q] (r : ℝ≥0∞) :
    MemLp (finitePartitionInfluence s f J) r Q := by
  apply MemLp.of_bound (finitePartitionInfluence_measurable s f hf J).aestronglyMeasurable
    (∑ c, ‖WithLp.toLp 2 (fun i => finitePartitionReadout s f J i c)‖)
  exact Filter.Eventually.of_forall (finitePartitionInfluence_norm_le s f J)

omit [MeasurableSpace C] [MeasurableSingletonClass C] [IsProbabilityMeasure P] in
/-- This count-column definition is exactly J I⁻¹ times the actual cell score. -/
theorem finitePartitionInfluence_eq_cellScore (s : Score P p) (f : X → C)
    (J : Matrix (Fin m) (Fin p) ℝ) (x : X) :
    finitePartitionInfluence s f J x = WithLp.toLp 2
      ((J * (finitePartitionInformationMatrix s f)⁻¹) *ᵥ
        (finiteCellMean P f s.toFun (f x)).ofLp) := by
  classical
  ext i
  simp only [finitePartitionInfluence, WithLp.ofLp_toLp]
  rw [finitePartitionReadout, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, finiteCellMean, PiLp.smul_apply, smul_eq_mul, finitePartitionScoreMatrix]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [IsProbabilityMeasure P] in
/-- The exact mean under any probability law is the fixed readout applied to its
actual cell masses. -/
theorem finitePartitionInfluence_integral (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] :
    (∫ x, finitePartitionInfluence s f J x ∂Q).ofLp =
      finitePartitionReadout s f J *ᵥ (fun c => Q.real (f ⁻¹' {c})) := by
  ext i
  have he := integral_inner (𝕜 := ℝ)
    ((finitePartitionInfluence_memLp s f hf J Q 2).integrable (by norm_num))
    (EuclideanSpace.basisFun (Fin m) ℝ i)
  simp only [EuclideanSpace.basisFun_inner] at he
  rw [← he]
  exact integral_comp_finite_fibers (P := Q) f hf
    (fun c => finitePartitionReadout s f J i c)

/-- At the center the actual influence is centered. -/
theorem finitePartitionInfluence_centered (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) :
    (∫ x, finitePartitionInfluence s f J x ∂P) = 0 := by
  apply WithLp.ofLp_injective 2
  rw [finitePartitionInfluence_integral s f hf J P,
    finitePartitionReadout_centered s f hf J hp]
  rfl

omit [IsProbabilityMeasure P] in
/-- Actual raw second moments retain the law's cell probabilities. -/
theorem finitePartitionInfluence_secondMoment (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] :
    operatorMatrix m (secondMoment (finitePartitionInfluence s f J)
      (finitePartitionInfluence_memLp s f hf J Q 2)) =
      finitePartitionReadout s f J * Matrix.diagonal (fun c => Q.real (f ⁻¹' {c})) *
        (finitePartitionReadout s f J).transpose := by
  classical
  ext i j
  rw [secondMoment_matrix_apply]
  change (∫ x, finitePartitionReadout s f J i (f x) *
    finitePartitionReadout s f J j (f x) ∂Q) = _
  rw [integral_comp_finite_fibers (P := Q) f hf
    (fun c => finitePartitionReadout s f J i c * finitePartitionReadout s f J j c)]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Measure.real]
  ring

omit [IsProbabilityMeasure P] in
/-- Centering under a varying probability law gives exactly the full
categorical covariance at that law, with the center-selected readout fixed. -/
theorem finitePartitionInfluence_covariance (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] :
    operatorMatrix m (secondMoment
      (fun x => finitePartitionInfluence s f J x - ∫ y, finitePartitionInfluence s f J y ∂Q)
      ((finitePartitionInfluence_memLp s f hf J Q 2).sub (memLp_const _))) =
      finitePartitionReadout s f J *
        (Matrix.diagonal (fun c => Q.real (f ⁻¹' {c})) -
          Matrix.vecMulVec (fun c => Q.real (f ⁻¹' {c})) (fun c => Q.real (f ⁻¹' {c}))) *
        (finitePartitionReadout s f J).transpose := by
  classical
  let Φ := finitePartitionInfluence s f J
  have hΦ := finitePartitionInfluence_memLp s f hf J Q 2
  have hcoord (i : Fin m) : (∫ x, Φ x i ∂Q) = (∫ x, Φ x ∂Q) i := by
    simpa only [EuclideanSpace.basisFun_inner] using
      integral_inner (𝕜 := ℝ) (hΦ.integrable (by norm_num))
        (EuclideanSpace.basisFun (Fin m) ℝ i)
  have hLp (i : Fin m) : MemLp (fun x => Φ x i) 2 Q := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      hΦ.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin m) ℝ i)
  have he : operatorMatrix m (secondMoment (fun x => Φ x - ∫ y, Φ y ∂Q)
      (hΦ.sub (memLp_const _))) = operatorMatrix m (secondMoment Φ hΦ) -
        Matrix.vecMulVec (∫ y, Φ y ∂Q).ofLp (∫ y, Φ y ∂Q).ofLp := by
    ext i j
    simp only [secondMoment_matrix_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      PiLp.sub_apply]
    rw [← hcoord i, ← hcoord j]
    exact ProbabilityTheory.covariance_eq_sub (hLp i) (hLp j)
  change operatorMatrix m (secondMoment (fun x => Φ x - ∫ y, Φ y ∂Q) _) = _
  rw [he]
  dsimp only [Φ]
  rw [finitePartitionInfluence_secondMoment s f hf J Q,
    finitePartitionInfluence_integral s f hf J Q,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  simp only [Matrix.vecMul_transpose]

/-- Its center covariance is exactly the target inverse-Fisher congruence. -/
theorem finitePartitionInfluence_secondMoment_center (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0)
    (hI : (finitePartitionInformationMatrix s f).PosDef) :
    operatorMatrix m (secondMoment (finitePartitionInfluence s f J)
      (finitePartitionInfluence_memLp s f hf J P 2)) =
      J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose := by
  rw [finitePartitionInfluence_secondMoment s f hf J P,
    finitePartitionReadout_secondMoment s f J hp hI]

omit [MeasurableSpace C] [MeasurableSingletonClass C] [IsProbabilityMeasure P] in
/-- Full counts and the sum of the actual record influences agree exactly,
including for a dataset of size zero. -/
theorem finitePartitionInfluence_counts (s : Score P p) (f : X → C)
    (J : Matrix (Fin m) (Fin p) ℝ) {n : ℕ} (S : Dataset X n) :
    finitePartitionReadout s f J *ᵥ
      (fun c => (datasetCounts (fun i => f (S i)) c : ℝ)) =
      (∑ i, finitePartitionInfluence s f J (S i)).ofLp := by
  classical
  ext j
  simp only [Matrix.mulVec, dotProduct, datasetCounts_eq_sum, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero,
    WithLp.ofLp_sum, Finset.sum_apply, finitePartitionInfluence]
  rw [Finset.sum_comm]
  simp

/-- The centered count readout is the same sum, since Tπ₀ = 0. -/
theorem finitePartitionInfluence_centered_counts (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) {n : ℕ} (S : Dataset X n) :
    finitePartitionReadout s f J *ᵥ
      (fun c => (datasetCounts (fun i => f (S i)) c : ℝ) - n * P.real (f ⁻¹' {c})) =
      (∑ i, finitePartitionInfluence s f J (S i)).ofLp := by
  change finitePartitionReadout s f J *ᵥ
    ((fun c => (datasetCounts (fun i => f (S i)) c : ℝ)) -
      (n : ℝ) • (fun c => P.real (f ⁻¹' {c}))) = _
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul,
    finitePartitionReadout_centered s f hf J hp, smul_zero, sub_zero,
    finitePartitionInfluence_counts]

/-- The actual empirical mean of the fixed partition influence. -/
def finitePartitionEmpiricalInfluence (s : Score P p) (f : X → C)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (S : Dataset X n) : E m :=
  (n : ℝ)⁻¹ • ∑ i, finitePartitionInfluence s f J (S i)

omit [IsProbabilityMeasure P] in
/-- The empirical influence has a measurable representative on all datasets. -/
theorem finitePartitionEmpiricalInfluence_measurable (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) :
    Measurable (finitePartitionEmpiricalInfluence s f J n) := by
  unfold finitePartitionEmpiricalInfluence
  exact (Finset.measurable_sum _ (fun i _ =>
    (finitePartitionInfluence_measurable s f hf J).comp
      (measurable_pi_apply i))).const_smul ((n : ℝ)⁻¹)

omit [IsProbabilityMeasure P] in
/-- Every empirical influence moment exists under every alternative
probability law, without positive cell masses at that law. -/
theorem finitePartitionEmpiricalInfluence_memLp (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] (n : ℕ) (r : ℝ≥0∞) :
    MemLp (finitePartitionEmpiricalInfluence s f J n) r (iidLaw Q n) := by
  have hi (i : Fin n) : MemLp
      (fun S : Dataset X n => finitePartitionInfluence s f J (S i)) r (iidLaw Q n) :=
    (finitePartitionInfluence_memLp s f hf J Q r).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => Q) i)
  exact (memLp_finsetSum Finset.univ (fun i _ => hi i)).const_smul ((n : ℝ)⁻¹)

/-- Exact identification with the center-count estimator used in the manuscript. -/
theorem finitePartitionEmpiricalInfluence_eq_readout (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) (n : ℕ) (S : Dataset X n) :
    finitePartitionEmpiricalInfluence s f J n S = (n : ℝ)⁻¹ • WithLp.toLp 2
      (finitePartitionReadout s f J *ᵥ
        (fun c => (datasetCounts (fun i => f (S i)) c : ℝ) - n * P.real (f ⁻¹' {c}))) := by
  rw [finitePartitionInfluence_centered_counts s f hf J hp S]
  rfl

omit [IsProbabilityMeasure P] in
/-- The actual empirical error has all finite-law moments. -/
theorem finitePartitionEmpiricalInfluence_error_memLp (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] (n : ℕ) (r : ℝ≥0∞) :
    MemLp (fun S => finitePartitionEmpiricalInfluence s f J n S -
      ∫ x, finitePartitionInfluence s f J x ∂Q) r (iidLaw Q n) := by
  exact (finitePartitionEmpiricalInfluence_memLp s f hf J Q n r).sub (memLp_const _)

omit [IsProbabilityMeasure P] in
/-- The actual empirical mean has the same expectation as one record. -/
theorem finitePartitionEmpiricalInfluence_integral (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n) :
    (∫ S, finitePartitionEmpiricalInfluence s f J n S ∂iidLaw Q n) =
      ∫ x, finitePartitionInfluence s f J x ∂Q := by
  have hc (i : Fin n) : Integrable
      (fun S : Dataset X n => finitePartitionInfluence s f J (S i)) (iidLaw Q n) :=
    ((finitePartitionInfluence_memLp s f hf J Q 1).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => Q) i)).integrable le_rfl
  have he (i : Fin n) :
      (∫ S : Dataset X n, finitePartitionInfluence s f J (S i) ∂iidLaw Q n) =
        ∫ x, finitePartitionInfluence s f J x ∂Q := by
    calc
      _ = ∫ x, finitePartitionInfluence s f J x ∂(iidLaw Q n).map (fun S => S i) :=
        (integral_map (measurable_pi_apply i).aemeasurable
          (finitePartitionInfluence_measurable s f hf J).aestronglyMeasurable).symm
      _ = _ := by rw [iidLaw_coordinate]
  simp only [finitePartitionEmpiricalInfluence, integral_smul]
  rw [integral_finsetSum _ (fun i _ => hc i)]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hnreal]

omit [IsProbabilityMeasure P] in
/-- Exact iid sampling covariance at every alternative law. The probabilities
are those of Q; only the readout was selected at the reference law P. -/
theorem finitePartitionEmpiricalInfluence_covariance (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n) :
    operatorMatrix m (secondMoment
      (fun S => finitePartitionEmpiricalInfluence s f J n S -
        ∫ x, finitePartitionInfluence s f J x ∂Q)
      (finitePartitionEmpiricalInfluence_error_memLp s f hf J Q n 2)) =
      (n : ℝ)⁻¹ • (finitePartitionReadout s f J *
        (Matrix.diagonal (fun c => Q.real (f ⁻¹' {c})) -
          Matrix.vecMulVec (fun c => Q.real (f ⁻¹' {c})) (fun c => Q.real (f ⁻¹' {c}))) *
        (finitePartitionReadout s f J).transpose) := by
  classical
  let Φ := finitePartitionInfluence s f J
  have hΦ := finitePartitionInfluence_memLp s f hf J Q 2
  have hcenter : (∫ x, Φ x - ∫ y, Φ y ∂Q ∂Q) = 0 := by
    rw [integral_sub (hΦ.integrable (by norm_num)) (integrable_const _)]
    simp [Φ]
  let t : Score Q m := ⟨(fun x => Φ x - ∫ y, Φ y ∂Q), hΦ.sub (memLp_const _), hcenter⟩
  have he : secondMoment
      (fun S => finitePartitionEmpiricalInfluence s f J n S - ∫ x, Φ x ∂Q)
      (finitePartitionEmpiricalInfluence_error_memLp s f hf J Q n 2) =
      (n : ℝ)⁻¹ • secondMoment t.toFun t.memLp := by
    apply selfAdjoint_eq_of_quadratic_eq (secondMoment_selfAdjoint _ _)
    · simp [secondMoment_selfAdjoint]
    · intro a
      rw [secondMoment_quadratic]
      have hid (S : Dataset X n) :
          ⟪finitePartitionEmpiricalInfluence s f J n S - ∫ x, Φ x ∂Q, a⟫ =
            (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪t.toFun (S i), a⟫ := by
        have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        simp only [finitePartitionEmpiricalInfluence, t, inner_sub_left, inner_smul_left,
          RCLike.conj_to_real, sum_inner, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [Φ]
        field_simp
      simp_rw [hid]
      rw [iid_centered_mean_second_moment (fun x => ⟪t.toFun x, a⟫)
        (t.memLp.inner_const a) (score_mean_inner t a) hn]
      simp only [smul_apply, inner_smul_right, secondMoment_quadratic]
  rw [he, map_smul]
  change (n : ℝ)⁻¹ • operatorMatrix m (secondMoment
    (fun x => finitePartitionInfluence s f J x - ∫ y, finitePartitionInfluence s f J y ∂Q) _) = _
  rw [finitePartitionInfluence_covariance s f hf J Q]

/-- At the reference law, the empirical influence is centered and has the
inverse-Fisher covariance divided by the actual sample size. -/
theorem finitePartitionEmpiricalInfluence_covariance_center (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0)
    (hI : (finitePartitionInformationMatrix s f).PosDef) {n : ℕ} (hn : 0 < n) :
    (∫ S, finitePartitionEmpiricalInfluence s f J n S ∂iidLaw P n) = 0 ∧
    operatorMatrix m (secondMoment
      (fun S => finitePartitionEmpiricalInfluence s f J n S -
        ∫ x, finitePartitionInfluence s f J x ∂P)
      (finitePartitionEmpiricalInfluence_error_memLp s f hf J P n 2)) =
      (n : ℝ)⁻¹ • (J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose) := by
  constructor
  · rw [finitePartitionEmpiricalInfluence_integral s f hf J P hn,
      finitePartitionInfluence_centered s f hf J hp]
  · rw [finitePartitionEmpiricalInfluence_covariance s f hf J P hn,
      finitePartitionReadout_covariance s f hf J hp hI]

end FormalDP

/-! Actual model derivatives and fixed-window sampling moments for
`lem:influence-estimator-attainment`. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace Matrix
namespace FormalDP
variable {X C : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure X} {p m : ℕ} {U : Set (E p)}

/-- All raw cell masses, including the baseline, as one continuous L¹ readout. -/
def fullPartitionMassOperator (f : X → C) (hf : Measurable f) :
    Lp ℝ 1 μ →L[ℝ] (C → ℝ) :=
  ContinuousLinearMap.pi fun c => L1.integralCLM.comp
    (cellRestrictionL1 (f ⁻¹' {c}) (hf (measurableSet_singleton _)))

namespace CentralL1DensityModel
variable (M : CentralL1DensityModel μ U) (f : X → C) (hf : Measurable f)

/-- The actual full cell masses of the model, with its existing center fallback. -/
def fullPartitionMass (θ : E p) : C → ℝ :=
  fun c => (M.modelProbability θ : Measure X).real (f ⁻¹' {c})

/-- Only the center derivative of the density is used. -/
theorem fullPartitionMass_hasFDerivAt :
    HasFDerivAt (M.fullPartitionMass f)
      ((fullPartitionMassOperator f hf).comp M.derivative) M.center := by
  apply ((fullPartitionMassOperator f hf).hasFDerivAt.comp M.center
    M.densityMap_hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [M.open_domain.mem_nhds M.center_mem] with θ hθ
  funext c
  simpa only [fullPartitionMass, M.modelProbability_coe_of_mem hθ,
    fullPartitionMassOperator, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, Function.comp_apply] using
    (M.cellMass_eq (f ⁻¹' {c}) (hf (measurableSet_singleton _)) ⟨θ, hθ⟩).symm

omit [Fintype C] in
/-- The full cell derivative is the integral of the original score on each cell. -/
theorem fullPartitionMass_derivative_apply (h : E p) (c : C) :
    ((fullPartitionMassOperator f hf).comp M.derivative) h c =
      ∫ x in f ⁻¹' {c}, ⟪M.score x, h⟫ ∂M.centerLaw := by
  change L1.integralCLM (cellRestrictionL1 (f ⁻¹' {c})
    (hf (measurableSet_singleton _)) (M.derivative h)) = _
  rw [cellRestrictionL1_integral]
  calc
    _ = ∫ x in f ⁻¹' {c}, (M.density M.center x : ℝ) * ⟪M.score x, h⟫ ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (M.derivative_eq h))
    _ = _ := by
      rw [centerLaw, setIntegral_withDensity_eq_setIntegral_smul₀
        (M.center_density_aemeasurable.mono_measure Measure.restrict_le_self) _
        (hf (measurableSet_singleton _))]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp [NNReal.smul_def]

omit [Fintype C] in
/-- The score matrix and density derivative refer to the same actual cells. -/
theorem fullPartitionMass_derivative_eq_score (s : Score M.centerLaw p)
    (hs : M.score = s.toFun) (h : E p) :
    ((fullPartitionMassOperator f hf).comp M.derivative) h =
      finitePartitionScoreMatrix s f *ᵥ h.ofLp := by
  ext c
  rw [M.fullPartitionMass_derivative_apply f hf h c, hs]
  have hi := integral_inner (𝕜 := ℝ)
    ((s.memLp.integrable (by norm_num)).integrableOn (s := f ⁻¹' {c})) h
  rw [show (fun x => ⟪s.toFun x, h⟫) = (fun x => ⟪h, s.toFun x⟫) from
    funext fun x => real_inner_comm _ _, hi]
  simp only [finitePartitionScoreMatrix, Matrix.mulVec, dotProduct,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

include hf in
/-- The center-selected efficient influence has exactly the target derivative. -/
theorem finitePartitionInfluence_mean_hasFDerivAt (s : Score M.centerLaw p)
    (hs : M.score = s.toFun) (J : Matrix (Fin m) (Fin p) ℝ)
    (hI : (finitePartitionInformationMatrix s f).PosDef) :
    HasFDerivAt
      (fun θ => ∫ x, finitePartitionInfluence s f J x ∂(M.modelProbability θ : Measure X))
      J.toEuclideanLin.toContinuousLinearMap M.center := by
  classical
  let T := finitePartitionReadout s f J
  let L : (C → ℝ) →L[ℝ] E m :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
      (Matrix.toLin' T).toContinuousLinearMap
  have hmean (θ : E p) : L (M.fullPartitionMass f θ) =
      ∫ x, finitePartitionInfluence s f J x ∂(M.modelProbability θ : Measure X) := by
    apply WithLp.ofLp_injective 2
    exact (finitePartitionInfluence_integral s f hf J (M.modelProbability θ)).symm
  have hder : L.comp ((fullPartitionMassOperator f hf).comp M.derivative) =
      J.toEuclideanLin.toContinuousLinearMap := by
    ext h i
    change (T *ᵥ (((fullPartitionMassOperator f hf).comp M.derivative) h)) i =
      (J *ᵥ h.ofLp) i
    rw [M.fullPartitionMass_derivative_eq_score f hf s hs h, Matrix.mulVec_mulVec,
      finitePartitionReadout_score s f J hI]
  have hd := L.hasFDerivAt.comp M.center (M.fullPartitionMass_hasFDerivAt f hf)
  rw [hder] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun θ => (hmean θ).symm)

end CentralL1DensityModel
end FormalDP

namespace FormalDP
open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace Matrix
attribute [local instance] Classical.propDecidable
namespace CentralL1DensityModel
variable {X C : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure X} {p m : ℕ} {U : Set (E p)}
  (M : CentralL1DensityModel μ U) (f : X → C) (hf : Measurable f)

include hf in
/-- Fixed-partition sampling covariance converges uniformly on every bounded
local window to the target inverse-information matrix, in weighted trace. -/
theorem finitePartitionInfluence_covariance_tendstoUniformlyOn
    (s : Score M.centerLaw p) (J : Matrix (Fin m) (Fin p) ℝ)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    (hI : (finitePartitionInformationMatrix s f).PosDef)
    (W : Matrix (Fin m) (Fin m) ℝ) (σ : ℕ → ℝ)
    (hσ : Tendsto σ atTop (𝓝 0)) {H : Set (E p)}
    (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    let T := finitePartitionReadout s f J
    TendstoUniformlyOn
      (fun n h => Matrix.trace (W * (T *
        (Matrix.diagonal (M.fullPartitionMass f (M.center + σ n • h)) -
          Matrix.vecMulVec (M.fullPartitionMass f (M.center + σ n • h))
            (M.fullPartitionMass f (M.center + σ n • h))) * T.transpose)))
      (fun _ => Matrix.trace (W * (J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose)))
      atTop H := by
  classical
  let T := finitePartitionReadout s f J
  let F : (C → ℝ) → ℝ := fun q =>
    Matrix.trace (W * (T * (Matrix.diagonal q - Matrix.vecMulVec q q) * T.transpose))
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hc := hF.continuousAt.comp (M.fullPartitionMass_hasFDerivAt f hf).continuousAt
  have hu := ContinuousAt.affineWindow_tendstoUniformlyOn hc σ hσ hH
  have heq : F (M.fullPartitionMass f M.center) =
      Matrix.trace (W * (J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose)) := by
    have hmass : M.fullPartitionMass f M.center =
        (fun c => M.centerLaw.real (f ⁻¹' {c})) := by
      funext c
      simp only [fullPartitionMass, M.modelProbability_coe_center]
    simp only [F, T, hmass, finitePartitionReadout_covariance s f hf J hp hI]
  simpa only [Function.comp_apply, heq] using hu

include hf in
/-- The actual influence mean and a differentiable target have the same
first-order displacement, uniformly on each bounded local window. -/
theorem finitePartitionInfluence_targetBias_tendstoUniformlyOn
    (s : Score M.centerLaw p) (hs : M.score = s.toFun)
    (J : Matrix (Fin m) (Fin p) ℝ)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    (hI : (finitePartitionInformationMatrix s f).PosDef)
    (ψ : E p → E m) (hψ : HasFDerivAt ψ J.toEuclideanLin.toContinuousLinearMap M.center)
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (hσpos : ∀ᶠ n in atTop, 0 < σ n)
    (hlim : Tendsto σ atTop (𝓝 0)) {H : Set (E p)}
    (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    TendstoUniformlyOn
      (fun n h => (σ n)⁻¹ • ((∫ x, finitePartitionInfluence s f J x
        ∂(M.modelProbability (M.center + σ n • h) : Measure X)) -
          (ψ (M.center + σ n • h) - ψ M.center)))
      (fun _ => (0 : E m)) atTop H := by
  have hd := (M.finitePartitionInfluence_mean_hasFDerivAt f hf s hs J hI).sub hψ
  rw [sub_self] at hd
  have hu := HasFDerivAt.normalized_affineWindow_tendstoUniformlyOn hd σ hσ hσpos hlim hH
  have hz : (∫ x, finitePartitionInfluence s f J x
      ∂(M.modelProbability M.center : Measure X)) = 0 := by
    rw [M.modelProbability_coe_center]
    exact finitePartitionInfluence_centered s f hf J hp
  convert hu using 1
  · funext n h
    simp only [Pi.sub_apply, hz]
    congr 1
    abel
  · ext h
    simp

end CentralL1DensityModel
end FormalDP
