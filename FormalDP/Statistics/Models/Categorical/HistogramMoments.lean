import Mathlib.MeasureTheory.Integral.Pi
import FormalDP.Statistics.Models.Categorical.Counts
import FormalDP.Statistics.Models.Categorical.CountLimits
import FormalDP.Statistics.Experiments.Counts

/-!
# Statistics / Models / Categorical / HistogramMoments

Exact finite-sample second moments and uniform fourth-moment bounds for
categorical histograms.
The statement is the finite-alphabet specialization of the centered histogram
input used in the privacy-regime construction.  It is kept separate from the
privacy and release modules: no noise law or asymptotic approximation is
hidden in this file.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace FormalDP

variable {d n : ℕ}

/-! ## Centered count and inverse-probability histogram coordinates -/

/- The exact diagonal of the existing count covariance is exposed here in the
   scalar notation used by the finite histogram construction. -/
theorem categoricalCountCoordinate_centered_secondMoment
    (q : CategoricalParameter d) (n : ℕ) (j : Fin d) :
    (∫ S, (categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2
      ∂iidLaw (categoricalLaw q) n) =
      (n : ℝ) * q.val j * (1 - q.val j) := by
  have hcov := categoricalCountVector_covariance q n
  have hjj := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j j) hcov
  have hscalar :
      (∫ S, (categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2
        ∂iidLaw (categoricalLaw q) n) =
        (n : ℝ) * (q.val j - q.val j * q.val j) := by
    simpa [secondMoment_matrix_apply, categoricalCountCoordinate,
      categoricalCountVector, categoricalCovariance, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, pow_two] using hjj
  rw [hscalar]
  ring

/- The vector form exposes the total sampling energy that is used by the
   finite-dimensional influence construction.  It is an exact finite-sample
   identity, so no CLT or asymptotic interchange is hidden here. -/
theorem categoricalCountVector_centered_secondMoment_trace
    (q : CategoricalParameter d) (n : ℕ) :
    (∫ S, ‖categoricalCountVector S - (n : ℝ) • q.val‖ ^ 2
      ∂iidLaw (categoricalLaw q) n) =
      (n : ℝ) * Matrix.trace (categoricalCovariance q.val) := by
  have htrace := secondMoment_trace
    (fun S : Dataset (Option (Fin d)) n =>
      categoricalCountVector S - (n : ℝ) • q.val)
    (categoricalCountVector_memLp q n)
  rw [← htrace, categoricalCountVector_covariance q n, Matrix.trace_smul]
  simp

/- The empirical-frequency scale is the normalization used by the histogram
   release.  The positive-sample hypothesis is explicit because the identity
   uses the inverse of `n`; this is still a finite-sample sampling identity,
   with no privacy or asymptotic assertion. -/
theorem categoricalCountVector_mean_centered_secondMoment_trace
    (q : CategoricalParameter d) (n : ℕ) (hn : 0 < n) :
    (∫ S, ‖(n : ℝ)⁻¹ • categoricalCountVector S - q.val‖ ^ 2
      ∂iidLaw (categoricalLaw q) n) =
      (n : ℝ)⁻¹ * Matrix.trace (categoricalCovariance q.val) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hscale : ∀ S : Dataset (Option (Fin d)) n,
      ‖(n : ℝ)⁻¹ • categoricalCountVector S - q.val‖ ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 *
          ‖categoricalCountVector S - (n : ℝ) • q.val‖ ^ 2 := by
    intro S
    have hvec : (n : ℝ)⁻¹ • categoricalCountVector S - q.val =
        (n : ℝ)⁻¹ • (categoricalCountVector S - (n : ℝ) • q.val) := by
      rw [smul_sub, smul_smul]
      ring_nf
      rw [mul_inv_cancel₀ hn', one_smul]
    rw [hvec, norm_smul]
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnreal.le)]
    ring
  simp_rw [hscale]
  rw [integral_const_mul, categoricalCountVector_centered_secondMoment_trace]
  field_simp

/- The inverse cell-probability scaling appearing in the ambient histogram
   has an exact scalar second moment.  Positivity of the cell is explicit so
   that the inverse is a genuine finite real scale. -/
def categoricalInverseProbabilityCountCoordinate
    (q : CategoricalParameter d) (n : ℕ) (j : Fin d) :
    Dataset (Option (Fin d)) n → ℝ :=
  fun S => (q.val j)⁻¹ *
    (categoricalCountCoordinate j S - (n : ℝ) * q.val j)

theorem categoricalInverseProbabilityCountCoordinate_measurable
    (q : CategoricalParameter d) (n : ℕ) (j : Fin d) :
    Measurable (categoricalInverseProbabilityCountCoordinate q n j) := by
  unfold categoricalInverseProbabilityCountCoordinate
  fun_prop

theorem categoricalInverseProbabilityCountCoordinate_centered_secondMoment
    (q : CategoricalParameter d) (n : ℕ) (j : Fin d) :
    (∫ S, (categoricalInverseProbabilityCountCoordinate q n j S) ^ 2
      ∂iidLaw (categoricalLaw q) n) =
      (n : ℝ) * (q.val j)⁻¹ * (1 - q.val j) := by
  have hq : q.val j ≠ 0 := (q.property.1 j).ne'
  have hbase := categoricalCountCoordinate_centered_secondMoment q n j
  have hrewrite : ∀ S : Dataset (Option (Fin d)) n,
      (categoricalInverseProbabilityCountCoordinate q n j S) ^ 2 =
        (q.val j)⁻¹ ^ 2 *
          (categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2 := by
    intro S
    simp only [categoricalInverseProbabilityCountCoordinate]
    ring
  simp_rw [hrewrite]
  rw [integral_const_mul, hbase]
  field_simp

/- The paper's `γ`-scaled histogram coordinate is just a scalar multiple of
   the preceding inverse-probability coordinate. -/
def categoricalScaledInverseProbabilityCountCoordinate
    (q : CategoricalParameter d) (n : ℕ) (j : Fin d) (γ : ℝ) :
    Dataset (Option (Fin d)) n → ℝ :=
  fun S => γ * categoricalInverseProbabilityCountCoordinate q n j S

theorem categoricalScaledInverseProbabilityCountCoordinate_measurable
    (q : CategoricalParameter d) (n : ℕ) (j : Fin d) (γ : ℝ) :
    Measurable (categoricalScaledInverseProbabilityCountCoordinate q n j γ) := by
  unfold categoricalScaledInverseProbabilityCountCoordinate
  fun_prop

theorem categoricalScaledInverseProbabilityCountCoordinate_centered_secondMoment
    (q : CategoricalParameter d) (n : ℕ) (j : Fin d) (γ : ℝ) :
    (∫ S, (categoricalScaledInverseProbabilityCountCoordinate q n j γ S) ^ 2
      ∂iidLaw (categoricalLaw q) n) =
      γ ^ 2 * ((n : ℝ) * (q.val j)⁻¹ * (1 - q.val j)) := by
  have hscale : ∀ S : Dataset (Option (Fin d)) n,
      (categoricalScaledInverseProbabilityCountCoordinate q n j γ S) ^ 2 =
        γ ^ 2 * (categoricalInverseProbabilityCountCoordinate q n j S) ^ 2 := by
    intro S
    simp only [categoricalScaledInverseProbabilityCountCoordinate]
    ring
  simp_rw [hscale]
  rw [integral_const_mul,
    categoricalInverseProbabilityCountCoordinate_centered_secondMoment]

/-! ## Uniform fourth moments of normalized categorical counts -/

private lemma categoricalCenteredIndicator_coordinate_norm_le_two
    (q : CategoricalParameter d) (a : Option (Fin d)) (j : Fin d) :
    ‖(categoricalCenteredIndicator q a) j‖ ≤ 2 := by
  calc
    ‖(categoricalCenteredIndicator q a) j‖ ≤
        ‖categoricalCenteredIndicator q a‖ :=
      PiLp.norm_apply_le _ _
    _ ≤ 2 := categoricalCenteredIndicator_norm_le_two q a

private lemma categoricalCenteredIndicator_coordinate_mean
    (q : CategoricalParameter d) (j : Fin d) :
    ∫ a, (categoricalCenteredIndicator q a) j ∂categoricalLaw q = 0 := by
  have hi := (categoricalLaw_memLp q (categoricalCenteredIndicator q) 2).integrable
    (by norm_num)
  have hcoord := ((EuclideanSpace.proj j).integral_comp_comm hi).symm
  have hcoord' :
      (∫ a, (categoricalCenteredIndicator q a) j ∂categoricalLaw q) =
        (∫ a, categoricalCenteredIndicator q a ∂categoricalLaw q) j := by
    simpa using hcoord.symm
  rw [hcoord', categoricalCenteredIndicator_mean]
  simp

private lemma categoricalCenteredIndicator_coordinate_mean_moment_le
    (q : CategoricalParameter d) (n : ℕ) (j : Fin d) :
    (∫ S, ((n : ℝ)⁻¹ * ∑ i : Fin n,
      (categoricalCenteredIndicator q (S i)) j / 2) ^ 4
      ∂iidLaw (categoricalLaw q) n) ≤ 3 * (n : ℝ)⁻¹ ^ 2 := by
  apply (iid_bounded_centered_mean_moments
    (P := categoricalLaw q)
    (fun a => (categoricalCenteredIndicator q a) j / 2)
    (measurable_of_countable _)
    ?_ (by
      calc
        (∫ a, (categoricalCenteredIndicator q a) j / 2 ∂categoricalLaw q) =
            (1 / 2 : ℝ) *
              ∫ a, (categoricalCenteredIndicator q a) j ∂categoricalLaw q := by
          simp only [div_eq_mul_inv]
          rw [integral_mul_const]
          ring
        _ = 0 := by
          rw [categoricalCenteredIndicator_coordinate_mean]
          simp) n).2
  intro a
  have hb := categoricalCenteredIndicator_coordinate_norm_le_two q a j
  calc
    ‖(categoricalCenteredIndicator q a) j / 2‖ =
        (1 / 2 : ℝ) * ‖(categoricalCenteredIndicator q a) j‖ := by
      rw [norm_div]
      norm_num
      ring
    _ ≤ 1 := by nlinarith

private lemma normalizedCategoricalCountVector_coordinate_fourth_moment_le
    (q : CategoricalParameter d) {n : ℕ} (hn : 0 < n) (j : Fin d) :
    (∫ S, (normalizedCategoricalCountVector q n S) j ^ 4
      ∂iidLaw (categoricalLaw q) n) ≤ 48 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hscale : (Real.sqrt (n : ℝ))⁻¹ =
      2 * Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ * (1 / 2 : ℝ) := by
    have hsqrt : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg n)
    field_simp [hnR]
    rw [hsqrt]
  have hcoord : ∀ S : Dataset (Option (Fin d)) n,
      (normalizedCategoricalCountVector q n S) j =
        2 * Real.sqrt (n : ℝ) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (categoricalCenteredIndicator q (S i)) j / 2) := by
    intro S
    rw [normalizedCategoricalCountVector, categoricalCountVector_centered_sum,
      hscale]
    simp [iidScore, categoricalIndicatorMomentScore]
    norm_num
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    ring
  have hscaled := categoricalCenteredIndicator_coordinate_mean_moment_le q n j
  calc
    (∫ S, (normalizedCategoricalCountVector q n S) j ^ 4
        ∂iidLaw (categoricalLaw q) n) =
      (2 * Real.sqrt (n : ℝ)) ^ 4 *
        (∫ S, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (categoricalCenteredIndicator q (S i)) j / 2) ^ 4
          ∂iidLaw (categoricalLaw q) n) := by
      simp_rw [hcoord, mul_pow]
      rw [integral_const_mul]
    _ ≤ (2 * Real.sqrt (n : ℝ)) ^ 4 * (3 * (n : ℝ)⁻¹ ^ 2) := by
      exact mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = 48 := by
      have hsqrt : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg n)
      field_simp [hnR]
      nlinarith

private lemma normalizedCategoricalCountVector_memLp_four
    (q : CategoricalParameter d) (n : ℕ) :
    MemLp (normalizedCategoricalCountVector q n) 4
      (iidLaw (categoricalLaw q) n) := by
  by_cases hn : n = 0
  · subst n
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 0
    exact Filter.Eventually.of_forall (by
      intro S
      simp [normalizedCategoricalCountVector])
  · have hbound : ∀ S : Dataset (Option (Fin d)) n,
        ‖normalizedCategoricalCountVector q n S‖ ≤
          ‖(Real.sqrt (n : ℝ))⁻¹‖ * (n : ℝ) * 2 := by
      intro S
      calc
        ‖normalizedCategoricalCountVector q n S‖ =
            ‖(Real.sqrt (n : ℝ))⁻¹‖ *
              ‖categoricalCountVector S - (n : ℝ) • q.val‖ := by
          rw [normalizedCategoricalCountVector, norm_smul]
        _ ≤ ‖(Real.sqrt (n : ℝ))⁻¹‖ *
            ∑ i : Fin n, ‖categoricalCenteredIndicator q (S i)‖ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [categoricalCountVector_centered_sum]
          exact norm_sum_le (Finset.univ : Finset (Fin n))
            (fun i : Fin n => categoricalCenteredIndicator q (S i))
        _ ≤ ‖(Real.sqrt (n : ℝ))⁻¹‖ * ∑ _i : Fin n, (2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact Finset.sum_le_sum
            (fun i _ => categoricalCenteredIndicator_norm_le_two q (S i))
        _ = ‖(Real.sqrt (n : ℝ))⁻¹‖ * (n : ℝ) * 2 := by
          simp [Finset.sum_const, Fintype.card_fin]
          ring
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
      (‖(Real.sqrt (n : ℝ))⁻¹‖ * (n : ℝ) * 2)
    exact Filter.Eventually.of_forall hbound

theorem normalizedCategoricalCountVector_fourth_moment_le
    (q : CategoricalParameter d) (n : ℕ) :
    (∫ S, ‖normalizedCategoricalCountVector q n S‖ ^ 4
      ∂iidLaw (categoricalLaw q) n) ≤ 48 * (d : ℝ) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp [normalizedCategoricalCountVector]
  · have hmem := normalizedCategoricalCountVector_memLp_four q n
    have hnorm4 := hmem.integrable_norm_pow'
    have hcoordmem (j : Fin d) :
        MemLp (fun S : Dataset (Option (Fin d)) n =>
          (normalizedCategoricalCountVector q n S) j) 4
          (iidLaw (categoricalLaw q) n) := by
      simpa only [EuclideanSpace.inner_basisFun_real] using
        hmem.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin d) ℝ j)
    have hcoordint (j : Fin d) : Integrable (fun S : Dataset (Option (Fin d)) n =>
        (normalizedCategoricalCountVector q n S) j ^ 4)
        (iidLaw (categoricalLaw q) n) :=
      integrable_pow_of_memLp_four (hcoordmem j) le_rfl
    have hsumint : Integrable (fun S : Dataset (Option (Fin d)) n =>
        ∑ j : Fin d, (normalizedCategoricalCountVector q n S) j ^ 4)
        (iidLaw (categoricalLaw q) n) :=
      integrable_finsetSum _ (fun j _ => hcoordint j)
    have hpoint := fun S : Dataset (Option (Fin d)) n =>
      euclidean_norm_fourth_le (p := d) (normalizedCategoricalCountVector q n S)
    have hbound := integral_mono hnorm4 (hsumint.const_mul (d : ℝ)) hpoint
    rw [integral_const_mul,
      integral_finsetSum _ (fun j _ => hcoordint j)] at hbound
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => normalizedCategoricalCountVector_coordinate_fourth_moment_le
        q (Nat.pos_of_ne_zero hn) j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d)
    nlinarith

theorem normalizedCategoricalCountVector_fourth_lintegral_le
    (q : CategoricalParameter d) (n : ℕ) :
    (∫⁻ S, ENNReal.ofReal (‖normalizedCategoricalCountVector q n S‖ ^ 4)
      ∂iidLaw (categoricalLaw q) n) ≤ ENNReal.ofReal (48 * (d : ℝ) ^ 2) := by
  have hmem := normalizedCategoricalCountVector_memLp_four q n
  have hint := hmem.integrable_norm_pow'
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun S => pow_nonneg (norm_nonneg _) 4))]
  exact ENNReal.ofReal_le_ofReal (normalizedCategoricalCountVector_fourth_moment_le q n)

theorem normalizedCategoricalCountLaw_fourth_lintegral_le
    (q : CategoricalParameter d) (n : ℕ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4)
      ∂(normalizedCategoricalCountLaw q n : Measure (E d))) ≤
      ENNReal.ofReal (48 * (d : ℝ) ^ 2) := by
  change (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂
      (iidLaw (categoricalLaw q) n).map (normalizedCategoricalCountVector q n)) ≤ _
  rw [lintegral_map (by fun_prop) (measurable_of_countable _)]
  exact normalizedCategoricalCountVector_fourth_lintegral_le q n

theorem normalizedCategoricalCountVectorVarying_fourth_moment_le
    (q : ℕ → CategoricalParameter d) (n : ℕ) :
    (∫ S, ‖normalizedCategoricalCountVectorVarying q n S‖ ^ 4
      ∂iidLaw (categoricalLaw (q n)) n) ≤ 48 * (d : ℝ) ^ 2 := by
  simpa [normalizedCategoricalCountVectorVarying,
    normalizedCategoricalCountVector] using
    normalizedCategoricalCountVector_fourth_moment_le (q n) n

theorem normalizedCategoricalCountVectorVarying_fourth_lintegral_le
    (q : ℕ → CategoricalParameter d) (n : ℕ) :
    (∫⁻ S, ENNReal.ofReal (‖normalizedCategoricalCountVectorVarying q n S‖ ^ 4)
      ∂iidLaw (categoricalLaw (q n)) n) ≤ ENNReal.ofReal (48 * (d : ℝ) ^ 2) := by
  simpa [normalizedCategoricalCountVectorVarying, normalizedCategoricalCountVector] using
    normalizedCategoricalCountVector_fourth_lintegral_le (q n) n

theorem normalizedCategoricalCountLawVarying_fourth_lintegral_le
    (q : ℕ → CategoricalParameter d) (n : ℕ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4)
      ∂(normalizedCategoricalCountLawVarying q n : Measure (E d))) ≤
      ENNReal.ofReal (48 * (d : ℝ) ^ 2) := by
  change (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂
      (iidLaw (categoricalLaw (q n)) n).map
        (normalizedCategoricalCountVectorVarying q n)) ≤ _
  rw [lintegral_map (by fun_prop) (measurable_of_countable _)]
  exact normalizedCategoricalCountVectorVarying_fourth_lintegral_le q n

/-! ## Coordinate identities for product releases -/

theorem lintegral_pi_sum_eval
    {d : ℕ} (μ : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (f : Fin d → ℝ → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) :
    (∫⁻ z : Fin d → ℝ, ∑ j : Fin d, f j (z j) ∂Measure.pi μ) =
      ∑ j : Fin d, ∫⁻ x : ℝ, f j x ∂μ j := by
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    exact (measurePreserving_eval μ j).lintegral_comp (hf j)
  · intro j hj
    exact (hf j).comp (measurable_pi_apply j)

theorem categoricalVector_norm_sq_sub
    {d n : ℕ} (q : CategoricalParameter d) (z : Fin d → ℝ) :
    ‖WithLp.toLp 2 z - (n : ℝ) • q.val‖ ^ 2 =
      ∑ j : Fin d, (z j - (n : ℝ) * q.val j) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]

theorem categoricalVector_ofReal_norm_sq_sub
    {d n : ℕ} (q : CategoricalParameter d) (z : Fin d → ℝ) :
    ENNReal.ofReal (‖WithLp.toLp 2 z - (n : ℝ) • q.val‖ ^ 2) =
      ∑ j : Fin d, ENNReal.ofReal ((z j - (n : ℝ) * q.val j) ^ 2) := by
  rw [categoricalVector_norm_sq_sub,
    ENNReal.ofReal_sum_of_nonneg (fun i hi => sq_nonneg _)]

end FormalDP
end
