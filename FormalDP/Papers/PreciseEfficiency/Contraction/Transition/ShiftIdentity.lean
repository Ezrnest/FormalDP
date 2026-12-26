import FormalDP.PrivateStatistics.ExperimentReduction
import FormalDP.Statistics.Scores.Moments.GaussianCovariance
import FormalDP.Statistics.Experiments.Counts
import FormalDP.Probability.Counts
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Papers / PreciseEfficiency / Contraction / Transition / ShiftIdentity

Transport under a one-count shift gives cross-moment identities with an explicit boundary residual.
-/

section

/-! Exact count-shift transport for integrable output estimators. All masses and likelihood
ratios are those of the actual iid count experiment and its private output channel. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace FormalDP
variable {d n : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- Cross moment computed under the actual finite count/output experiment, with D=0
on the baseline-zero boundary. -/
def Mechanism.countShiftCrossMoment
    (M : Mechanism (Option (Fin d)) Y n) (q : CategoricalParameter d)
    (a i : Fin d) (T : Y → ℝ) : ℝ :=
    (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val none},
      (iidCountLaw (categoricalLaw q) n {c.val}).toReal *
        ∫ y, (T y - (c.val.val (some i) : ℝ)) *
          (((categoricalWeight q.val (some a) * (c.val.val none : ℝ)) /
            (categoricalWeight q.val none * ((c.val.val (some a) : ℝ) + 1))) *
            ((M.countChannel (countShift c.val none (some a) (by simp) c.property)).rnDeriv
              (M.countChannel c.val) y).toReal - 1) ∂(M.countChannel c.val))

/-- Residual contribution of a zero-count boundary under the actual count/output law. -/
def Mechanism.countZeroResidual
    (M : Mechanism (Option (Fin d)) Y n) (q : CategoricalParameter d)
    (a : Option (Fin d)) (i : Fin d) (T : Y → ℝ) : ℝ :=
  ∑ c : {c : DatasetCountProfile (Option (Fin d)) n // c.val a = 0},
    (iidCountLaw (categoricalLaw q) n {c.val}).toReal *
      ∫ y, T y - (c.val.val (some i) : ℝ) ∂(M.countChannel c.val)

/-- Moving a baseline observation to category a increments coordinate i by its Kronecker delta. -/
theorem categoricalCountShift_coordinate (c : DatasetCountProfile (Option (Fin d)) n)
    (a i : Fin d) (hc : 0 < c.val none) :
    ((countShift c none (some a) (by simp) hc).val (some i) : ℝ) =
      (c.val (some i) : ℝ) + (if i = a then 1 else 0) := by
  simpa using countShift_real_coordinates c none (some a) (by simp) hc (some i)

/-- Transport of an output-minus-count residual across the positive-cell regions.
Only integrability of the output statistic is needed; no unbiasedness assumption is used. -/
theorem Mechanism.countShift_residual_transport
    (M : Mechanism (Option (Fin d)) Y n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (q : CategoricalParameter d) (a i : Fin d) (T : Y → ℝ)
    (hT : ∀ c : DatasetCountProfile (Option (Fin d)) n, Integrable T (M.countChannel c)) :
    (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val none},
      (iidCountLaw (categoricalLaw q) n {c.val}).toReal *
        ((categoricalWeight q.val (some a) * (c.val.val none : ℝ)) /
          (categoricalWeight q.val none * ((c.val.val (some a) : ℝ) + 1))) *
        ∫ y, ((M.countChannel (countShift c.val none (some a) (by simp) c.property)).rnDeriv
          (M.countChannel c.val) y).toReal * (T y - (c.val.val (some i) : ℝ))
          ∂(M.countChannel c.val)) =
      (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val (some a)},
        (iidCountLaw (categoricalLaw q) n {c.val}).toReal *
          ∫ y, T y - (c.val.val (some i) : ℝ) ∂(M.countChannel c.val)) +
      (if i = a then 1 else 0) *
        ∑ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val (some a)},
          (iidCountLaw (categoricalLaw q) n {c.val}).toReal := by
  have he := M.categoricalCountShift_integral hM q none (some a) (by simp)
    (fun c y => T y - (c.val (some i) : ℝ) + (if i = a then 1 else 0))
  have hs : ∀ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val none},
      ∀ y, T y - ((countShift c.val none (some a) (by simp) c.property).val (some i) : ℝ) +
        (if i = a then 1 else 0) = T y - (c.val.val (some i) : ℝ) := by
    intro c y
    rw [categoricalCountShift_coordinate]
    ring
  simp_rw [hs] at he
  rw [he]
  have hint (c : DatasetCountProfile (Option (Fin d)) n) :
      (∫ y, T y - (c.val (some i) : ℝ) + (if i = a then 1 else 0) ∂(M.countChannel c)) =
        (∫ y, T y - (c.val (some i) : ℝ) ∂(M.countChannel c)) + (if i = a then 1 else 0) := by
    have hR : Integrable (fun y => T y - (c.val (some i) : ℝ)) (M.countChannel c) :=
      (hT c).sub (integrable_const _)
    rw [integral_add hR (integrable_const (if i = a then (1 : ℝ) else 0))]
    simp
  simp_rw [hint, mul_add]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Positive and zero count regions partition the entire attainable lattice. -/
theorem count_positive_sum (a : Option (Fin d))
    (f : DatasetCountProfile (Option (Fin d)) n → ℝ) :
    (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val a}, f c.val) =
      (∑ c, f c) - ∑ c : {c : DatasetCountProfile (Option (Fin d)) n // c.val a = 0}, f c.val := by
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun c : DatasetCountProfile (Option (Fin d)) n => 0 < c.val a) f
  let e : {c : DatasetCountProfile (Option (Fin d)) n // ¬ 0 < c.val a} ≃
      {c : DatasetCountProfile (Option (Fin d)) n // c.val a = 0} :=
    Equiv.subtypeEquivRight (fun c => by omega)
  have he := Equiv.sum_comp e (fun c => f c.val)
  change (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // ¬ 0 < c.val a}, f c.val) =
    ∑ c : {c : DatasetCountProfile (Option (Fin d)) n // c.val a = 0}, f c.val at he
  rw [he] at h
  linarith

/-- The real count masses sum to one, including the zero-sample experiment. -/
theorem categoricalCount_mass_sum (q : CategoricalParameter d) :
    (∑ c : DatasetCountProfile (Option (Fin d)) n,
      (iidCountLaw (categoricalLaw q) n {c}).toReal) = 1 := by
  simpa only [← measureReal_def, sum_measureReal_singleton, Finset.coe_univ, probReal_univ] using
    (sum_measureReal_singleton (μ := iidCountLaw (categoricalLaw q) n)
      (Finset.univ : Finset (DatasetCountProfile (Option (Fin d)) n)))

/-- Integrating a likelihood-ratio difference against an integrable residual.
Both original and shifted integrability are explicit, so subtraction is legitimate. -/
theorem integral_likelihood_difference {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hνμ : ν ≪ μ) (f : Y → ℝ) (hf : Integrable f μ) (hf' : Integrable f ν) (r : ℝ) :
    (∫ y, f y * (r * (ν.rnDeriv μ y).toReal - 1) ∂μ) =
      r * (∫ y, (ν.rnDeriv μ y).toReal * f y ∂μ) - ∫ y, f y ∂μ := by
  have hg := (integrable_toReal_rnDeriv_mul_iff hνμ).mpr hf'
  have he : (fun y => f y * (r * (ν.rnDeriv μ y).toReal - 1)) =
      (fun y => r * ((ν.rnDeriv μ y).toReal * f y) - f y) := by
    funext y
    ring
  rw [he, integral_sub (hg.const_mul r) hf, integral_const_mul]

/-- Exact residual cross identity with both zero-cell boundary terms.
The left side excludes the baseline-zero region, exactly implementing D=0 there.
This holds for every output statistic integrable under every count-channel law. -/
theorem Mechanism.countShift_residual_exact
    (M : Mechanism (Option (Fin d)) Y n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (q : CategoricalParameter d) (a i : Fin d) (T : Y → ℝ)
    (hT : ∀ c : DatasetCountProfile (Option (Fin d)) n, Integrable T (M.countChannel c)) :
    (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val none},
      (iidCountLaw (categoricalLaw q) n {c.val}).toReal *
        ∫ y, (T y - (c.val.val (some i) : ℝ)) *
          (((categoricalWeight q.val (some a) * (c.val.val none : ℝ)) /
            (categoricalWeight q.val none * ((c.val.val (some a) : ℝ) + 1))) *
            ((M.countChannel (countShift c.val none (some a) (by simp) c.property)).rnDeriv
              (M.countChannel c.val) y).toReal - 1) ∂(M.countChannel c.val)) =
      (if i = a then 1 else 0) *
        (1 - ∑ c : {c : DatasetCountProfile (Option (Fin d)) n // c.val (some a) = 0},
          (iidCountLaw (categoricalLaw q) n {c.val}).toReal) +
      (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // c.val none = 0},
        (iidCountLaw (categoricalLaw q) n {c.val}).toReal *
          ∫ y, T y - (c.val.val (some i) : ℝ) ∂(M.countChannel c.val)) -
      (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // c.val (some a) = 0},
        (iidCountLaw (categoricalLaw q) n {c.val}).toReal *
          ∫ y, T y - (c.val.val (some i) : ℝ) ∂(M.countChannel c.val)) := by
  have hR (c c' : DatasetCountProfile (Option (Fin d)) n) :
      Integrable (fun y => T y - (c.val (some i) : ℝ)) (M.countChannel c') :=
    (hT c').sub (integrable_const _)
  have he (c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val none}) :=
    integral_likelihood_difference
      (M.countChannel_mutuallyAC hM c.val _
        (countShift_adjacent c.val none (some a) (by simp) c.property)).2
      (fun y => T y - (c.val.val (some i) : ℝ)) (hR c.val c.val)
      (hR c.val (countShift c.val none (some a) (by simp) c.property))
      ((categoricalWeight q.val (some a) * (c.val.val none : ℝ)) /
        (categoricalWeight q.val none * ((c.val.val (some a) : ℝ) + 1)))
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext c
    rw [mul_sub, ← mul_assoc]
  rw [Finset.sum_sub_distrib, M.countShift_residual_transport hM q a i T hT]
  rw [count_positive_sum (some a) (fun c => (iidCountLaw (categoricalLaw q) n {c}).toReal *
      ∫ y, T y - (c.val (some i) : ℝ) ∂(M.countChannel c)),
    count_positive_sum (some a) (fun c => (iidCountLaw (categoricalLaw q) n {c}).toReal),
    count_positive_sum none (fun c => (iidCountLaw (categoricalLaw q) n {c}).toReal *
      ∫ y, T y - (c.val (some i) : ℝ) ∂(M.countChannel c)), categoricalCount_mass_sum]
  ring

/-- The actual conditional count mean has a bounded output-space version, automatically
integrable under every count-channel law, including count cells with very small probability. -/
theorem Mechanism.exists_countConditionalMean
    (M : Mechanism (Option (Fin d)) Y n) (q : CategoricalParameter d) (i : Fin d) :
    ∃ T : Y → ℝ, StronglyMeasurable T ∧ (∀ y, 0 ≤ T y ∧ T y ≤ (n : ℝ)) ∧
      (∀ c : DatasetCountProfile (Option (Fin d)) n, Integrable T (M.countChannel c)) ∧
      (fun z : DatasetCountProfile (Option (Fin d)) n × Y => T z.2) =ᵐ[
        iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel]
        (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)[
          (fun z => (z.1.val (some i) : ℝ)) | (inferInstance : MeasurableSpace Y).comap Prod.snd] := by
  have hc (c : DatasetCountProfile (Option (Fin d)) n) : c.val (some i) ≤ n := by
    simpa only [countRepresentative_counts] using datasetCounts_le (countRepresentative c) (some i)
  let f := fun z : DatasetCountProfile (Option (Fin d)) n × Y => (z.1.val (some i) : ℝ)
  have hfmeas : StronglyMeasurable f :=
    ((measurable_of_countable (fun c : DatasetCountProfile (Option (Fin d)) n =>
      (c.val (some i) : ℝ))).comp measurable_fst).stronglyMeasurable
  have hl : ∀ z, 0 ≤ f z := fun _ => Nat.cast_nonneg _
  have hu : ∀ z, f z ≤ (n : ℝ) := fun z => by
    change (z.1.val (some i) : ℝ) ≤ (n : ℝ)
    exact_mod_cast hc z.1
  have hf : Integrable f (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel) :=
    Integrable.of_bound hfmeas.aestronglyMeasurable (n : ℝ)
      (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (hl z)] using hu z))
  obtain ⟨T, hT, hb, he⟩ := exists_bounded_conditionalMean Prod.snd measurable_snd f hf
    (Nat.cast_nonneg n) (Filter.Eventually.of_forall hl) (Filter.Eventually.of_forall hu)
  refine ⟨T, hT, hb, ?_, he⟩
  intro c
  exact Integrable.of_bound hT.aestronglyMeasurable (n : ℝ)
    (Filter.Eventually.of_forall (fun y => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hb y).1] using (hb y).2))

/-- A bounded output estimate has a geometrically small boundary residual contribution. -/
theorem Mechanism.countZeroResidual_le
    (M : Mechanism (Option (Fin d)) Y n) (q : CategoricalParameter d)
    (a : Option (Fin d)) (i : Fin d) (T : Y → ℝ)
    (hT : ∀ y, 0 ≤ T y ∧ T y ≤ (n : ℝ)) :
    |M.countZeroResidual q a i T| ≤ (n : ℝ) * (1 - categoricalWeight q.val a) ^ n := by
  have hc (c : DatasetCountProfile (Option (Fin d)) n) : (c.val (some i) : ℝ) ≤ (n : ℝ) := by
    have h := datasetCounts_le (countRepresentative c) (some i)
    rw [countRepresentative_counts] at h
    exact_mod_cast h
  have hi (c : DatasetCountProfile (Option (Fin d)) n) :
      |∫ y, T y - (c.val (some i) : ℝ) ∂(M.countChannel c)| ≤ (n : ℝ) := by
    have h := norm_integral_le_of_norm_le_const (μ := M.countChannel c)
      (f := fun y => T y - (c.val (some i) : ℝ)) (C := (n : ℝ))
      (Filter.Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by have := (hT y).1; linarith [hc c],
          by have := (hT y).2; have := Nat.cast_nonneg (α := ℝ) (c.val (some i)); linarith⟩))
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  unfold countZeroResidual
  calc
    _ ≤ ∑ c : {c : DatasetCountProfile (Option (Fin d)) n // c.val a = 0},
        |(iidCountLaw (categoricalLaw q) n {c.val}).toReal *
          ∫ y, T y - (c.val.val (some i) : ℝ) ∂(M.countChannel c.val)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : {c : DatasetCountProfile (Option (Fin d)) n // c.val a = 0},
        (iidCountLaw (categoricalLaw q) n {c.val}).toReal * (n : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hi c.val) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, categoricalCount_zero_mass]; ring

/-- The exact cross moment differs from its identity-matrix entry by a common geometric envelope.
The bound is independent of the mechanism, privacy budget and bounded output statistic. -/
theorem Mechanism.countShiftCrossMoment_error_le
    (M : Mechanism (Option (Fin d)) Y n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (q : CategoricalParameter d) (a i : Fin d) (T : Y → ℝ)
    (hTm : StronglyMeasurable T) (hT : ∀ y, 0 ≤ T y ∧ T y ≤ (n : ℝ))
    {η : ℝ} (hη : ∀ b, η ≤ categoricalWeight q.val b) :
    |M.countShiftCrossMoment q a i T - (if i = a then 1 else 0)| ≤
      (2 * (n : ℝ) + 1) * (1 - η) ^ n := by
  have hTi (c : DatasetCountProfile (Option (Fin d)) n) : Integrable T (M.countChannel c) :=
    Integrable.of_bound hTm.aestronglyMeasurable (n : ℝ)
      (Filter.Eventually.of_forall (fun y => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hT y).1] using (hT y).2))
  have he := M.countShift_residual_exact hM q a i T hTi
  change M.countShiftCrossMoment q a i T =
    (if i = a then 1 else 0) * (1 - ∑ c : {c : DatasetCountProfile (Option (Fin d)) n // c.val (some a) = 0},
      (iidCountLaw (categoricalLaw q) n {c.val}).toReal) +
      M.countZeroResidual q none i T - M.countZeroResidual q (some a) i T at he
  rw [categoricalCount_zero_mass] at he
  have hp (b : Option (Fin d)) : (1 - categoricalWeight q.val b) ^ n ≤ (1 - η) ^ n :=
    pow_le_pow_left₀ (sub_nonneg.mpr (categoricalWeight_le_one q b)) (by have := hη b; linarith) n
  have hp0 : 0 ≤ (1 - categoricalWeight q.val (some a)) ^ n :=
    pow_nonneg (sub_nonneg.mpr (categoricalWeight_le_one q (some a))) _
  have hd : |(if i = a then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have hz0 := M.countZeroResidual_le q none i T hT
  have hza := M.countZeroResidual_le q (some a) i T hT
  have herr : |M.countShiftCrossMoment q a i T - (if i = a then 1 else 0)| ≤
      (1 - categoricalWeight q.val (some a)) ^ n +
        |M.countZeroResidual q none i T| + |M.countZeroResidual q (some a) i T| := by
    rw [he]
    calc
      _ = |(-(if i = a then (1 : ℝ) else 0) * (1 - categoricalWeight q.val (some a)) ^ n +
        M.countZeroResidual q none i T) - M.countZeroResidual q (some a) i T| := by congr 1; ring
      _ ≤ |-(if i = a then (1 : ℝ) else 0) * (1 - categoricalWeight q.val (some a)) ^ n| +
          |M.countZeroResidual q none i T| + |M.countZeroResidual q (some a) i T| :=
        by
          have h := abs_sub_le (-(if i = a then (1 : ℝ) else 0) *
            (1 - categoricalWeight q.val (some a)) ^ n + M.countZeroResidual q none i T)
            0 (M.countZeroResidual q (some a) i T)
          simp only [sub_zero, zero_sub, abs_neg] at h
          exact h.trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [abs_mul, abs_neg, abs_of_nonneg hp0]
        gcongr
        simpa using mul_le_mul_of_nonneg_right hd hp0
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h0 := mul_le_mul_of_nonneg_left (hp none) hn
  have ha := mul_le_mul_of_nonneg_left (hp (some a)) hn
  nlinarith [hp (some a)]

/-- Cross moments converge to identity entries uniformly on compact interior parameter sets,
with a single sample threshold for every mechanism, privacy budget and bounded output version. -/
theorem countShiftCrossMoment_uniform_on_compact
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (M : Mechanism (Option (Fin d)) Y n) (ρ : ℝ), IsZCDP M ρ →
      ∀ q ∈ K, ∀ a i : Fin d, ∀ T : Y → ℝ,
        StronglyMeasurable T → (∀ y, 0 ≤ T y ∧ T y ≤ (n : ℝ)) →
        |M.countShiftCrossMoment q a i T - (if i = a then 1 else 0)| < ε := by
  obtain ⟨η, hη0, hη1, hη⟩ := categoricalCompact_margin K hK
  intro ε hε
  have he := (countBoundary_envelope_tendsto hη0 hη1).eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  refine ⟨N, ?_⟩
  intro n hn M ρ hM q hq a i T hTm hT
  exact (M.countShiftCrossMoment_error_le hM q a i T hTm hT (hη q hq)).trans_lt (hN n hn)

/-- The actual conditional count means satisfy the uniform cross-moment limit.
One output version per coordinate is chosen for all shift directions simultaneously. -/
theorem countShiftConditionalMean_uniform_on_compact
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (M : Mechanism (Option (Fin d)) Y n) (ρ : ℝ), IsZCDP M ρ →
      ∀ q ∈ K, ∀ i : Fin d, ∃ T : Y → ℝ,
        StronglyMeasurable T ∧ (∀ y, 0 ≤ T y ∧ T y ≤ (n : ℝ)) ∧
        ((fun z : DatasetCountProfile (Option (Fin d)) n × Y => T z.2) =ᵐ[
          iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel]
          (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)[
            (fun z => (z.1.val (some i) : ℝ)) | (inferInstance : MeasurableSpace Y).comap Prod.snd]) ∧
        ∀ a : Fin d, |M.countShiftCrossMoment q a i T - (if i = a then 1 else 0)| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := countShiftCrossMoment_uniform_on_compact (Y := Y) K hK ε hε
  refine ⟨N, ?_⟩
  intro n hn M ρ hM q hq i
  obtain ⟨T, hTm, hT, _, he⟩ := M.exists_countConditionalMean q i
  exact ⟨T, hTm, hT, he, fun a => hN n hn M ρ hM q hq a i T hTm hT⟩

end FormalDP
end

end

section

/-! Joint-law realization of the count difference and residual cross moments.
Manuscript: `lem:trans-count-shift-identity`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace FormalDP
variable {d n : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- The manuscript's lattice likelihood difference, with D=0 on the baseline-zero boundary. -/
def Mechanism.countDifference (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (a : Fin d)
    (z : DatasetCountProfile (Option (Fin d)) n × Y) : ℝ :=
  if hc : 0 < z.1.val none then
    ((categoricalWeight q.val (some a) * (z.1.val none : ℝ)) /
      (categoricalWeight q.val none * ((z.1.val (some a) : ℝ) + 1))) *
      ((M.countChannel (countShift z.1 none (some a) (by simp) hc)).rnDeriv
        (M.countChannel z.1) z.2).toReal - 1
  else 0

/-- The difference is a measurable random variable on the actual joint space. -/
theorem Mechanism.countDifference_measurable (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (a : Fin d) : Measurable (M.countDifference q a) := by
  apply measurable_from_prod_countable_right
  intro c
  by_cases hc : 0 < c.val none
  · simp only [countDifference, dite_eq_left hc]
    have hl := (Measure.measurable_rnDeriv
      (M.countChannel (countShift c none (some a) (by simp) hc)) (M.countChannel c)).ennreal_toReal
    fun_prop
  · simp only [countDifference, dite_eq_right hc]
    exact measurable_const

/-- Products of integrable output-minus-count residuals with the difference are integrable. -/
theorem Mechanism.countDifference_residual_integrable
    (M : Mechanism (Option (Fin d)) Y n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (q : CategoricalParameter d) (a i : Fin d) (T : Y → ℝ) (hTm : Measurable T)
    (hT : ∀ c : DatasetCountProfile (Option (Fin d)) n, Integrable T (M.countChannel c)) :
    Integrable (fun z => (T z.2 - (z.1.val (some i) : ℝ)) * M.countDifference q a z)
      (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel) := by
  apply finiteKernel_integrable
  · intro c
    have hl : Measurable (fun y => M.countDifference q a (c, y)) :=
      (M.countDifference_measurable q a).comp (measurable_const.prodMk measurable_id)
    exact (hTm.sub_const (c.val (some i) : ℝ)).mul hl
  · intro c
    by_cases hc : 0 < c.val none
    · let c' := countShift c none (some a) (by simp) hc
      let r := (categoricalWeight q.val (some a) * (c.val none : ℝ)) /
        (categoricalWeight q.val none * ((c.val (some a) : ℝ) + 1))
      have hR (b : DatasetCountProfile (Option (Fin d)) n) :
          Integrable (fun y => T y - (c.val (some i) : ℝ)) (M.countChannel b) :=
        (hT b).sub (integrable_const _)
      have hg := (integrable_toReal_rnDeriv_mul_iff
        (M.countChannel_mutuallyAC hM c c' (countShift_adjacent c none (some a) (by simp) hc)).2).mpr (hR c')
      convert (hg.const_mul r).sub (hR c) using 1
      funext y
      simp only [countDifference, dite_eq_left hc]
      dsimp [r, c']
      ring
    · simpa only [countDifference, dite_eq_right hc, mul_zero] using
        (integrable_const (0 : ℝ) : Integrable (fun _ : Y => (0 : ℝ)) (M.countChannel c))

/-- The finite-sum cross moment is exactly E[(T_i(Z)-M_i)D_a] under the actual joint law. -/
theorem Mechanism.countShiftCrossMoment_integral
    (M : Mechanism (Option (Fin d)) Y n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (q : CategoricalParameter d) (a i : Fin d) (T : Y → ℝ) (hTm : Measurable T)
    (hT : ∀ c : DatasetCountProfile (Option (Fin d)) n, Integrable T (M.countChannel c)) :
    (∫ z, (T z.2 - (z.1.val (some i) : ℝ)) * M.countDifference q a z
      ∂(iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)) = M.countShiftCrossMoment q a i T := by
  have hi := M.countDifference_residual_integrable hM q a i T hTm hT
  rw [Measure.integral_compProd hi]
  have hout : Integrable (fun c => ∫ y, (T y - (c.val (some i) : ℝ)) *
      M.countDifference q a (c, y) ∂(M.countChannel c)) (iidCountLaw (categoricalLaw q) n) :=
    ((SimpleFunc.ofFinite _).memLp_of_isFiniteMeasure 1 _).integrable le_rfl
  rw [integral_fintype hout]
  simp only [smul_eq_mul, measureReal_def]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun c : DatasetCountProfile (Option (Fin d)) n => 0 < c.val none)]
  have hz : (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // ¬ 0 < c.val none},
      (iidCountLaw (categoricalLaw q) n {c.val}).toReal *
        ∫ y, (T y - (c.val.val (some i) : ℝ)) * M.countDifference q a (c.val, y)
          ∂(M.countChannel c.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    simp [countDifference, c.property]
  rw [hz, add_zero]
  unfold countShiftCrossMoment
  apply Finset.sum_congr rfl
  intro c _
  simp only [countDifference, dite_eq_left c.property]

/-- One fixed vector-valued version of the conditional count mean, independent of shift direction. -/
def Mechanism.countMeanVector (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (y : Y) : E d :=
  WithLp.toLp 2 (fun i => (M.exists_countConditionalMean q i).choose y)

/-- Each coordinate of the chosen mean is strongly measurable. -/
theorem Mechanism.countMeanVector_coordinate_measurable (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (i : Fin d) : StronglyMeasurable (fun y => M.countMeanVector q y i) :=
  (M.exists_countConditionalMean q i).choose_spec.1

/-- The same chosen vector has every coordinate between zero and n. -/
theorem Mechanism.countMeanVector_bounds (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (i : Fin d) (y : Y) :
    0 ≤ M.countMeanVector q y i ∧ M.countMeanVector q y i ≤ (n : ℝ) :=
  (M.exists_countConditionalMean q i).choose_spec.2.1 y

/-- Every coordinate is integrable under every count-channel output law. -/
theorem Mechanism.countMeanVector_coordinate_integrable (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (i : Fin d) (c : DatasetCountProfile (Option (Fin d)) n) :
    Integrable (fun y => M.countMeanVector q y i) (M.countChannel c) :=
  (M.exists_countConditionalMean q i).choose_spec.2.2.1 c

/-- The fixed vector's coordinates are actual conditional count expectations on the joint law. -/
theorem Mechanism.countMeanVector_coordinate_conditional (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (i : Fin d) :
    (fun z : DatasetCountProfile (Option (Fin d)) n × Y => M.countMeanVector q z.2 i) =ᵐ[
      iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel]
      (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)[
        (fun z => (z.1.val (some i) : ℝ)) | (inferInstance : MeasurableSpace Y).comap Prod.snd] :=
  (M.exists_countConditionalMean q i).choose_spec.2.2.2

/-- The single vector residual R=T(Z)-M used by all entries of the cross-moment matrix. -/
def Mechanism.countResidualVector (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (z : DatasetCountProfile (Option (Fin d)) n × Y) : E d :=
  M.countMeanVector q z.2 - WithLp.toLp 2 (fun i => (z.1.val (some i) : ℝ))

/-- The actual residual is square integrable, using the proven bounded conditional means. -/
theorem Mechanism.countResidualVector_memLp (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) : MemLp (M.countResidualVector q) 2
      (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel) := by
  apply memLp_piLp_iff.mpr
  intro i
  have hm : Measurable (fun z : DatasetCountProfile (Option (Fin d)) n × Y =>
      M.countResidualVector q z i) := by
    change Measurable (fun z : DatasetCountProfile (Option (Fin d)) n × Y => M.countMeanVector q z.2 i - (z.1.val (some i) : ℝ))
    exact ((M.countMeanVector_coordinate_measurable q i).measurable.comp measurable_snd).sub
      ((measurable_of_finite (fun c : DatasetCountProfile (Option (Fin d)) n =>
        (c.val (some i) : ℝ))).comp measurable_fst)
  apply MemLp.of_bound hm.aestronglyMeasurable (n : ℝ)
  apply Filter.Eventually.of_forall
  intro z
  have hc : (z.1.val (some i) : ℝ) ≤ n := by
    exact_mod_cast (countRepresentative_counts z.1 ▸ datasetCounts_le (countRepresentative z.1) (some i))
  have ht := M.countMeanVector_bounds q i z.2
  change ‖M.countMeanVector q z.2 i - (z.1.val (some i) : ℝ)‖ ≤ n
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ (z.1.val (some i) : ℝ) by positivity]

/-- The actual joint-law cross-moment matrix C=E[RDᵀ]. -/
def Mechanism.countCrossMatrix (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i a => ∫ z, M.countResidualVector q z i * M.countDifference q a z
    ∂(iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)

/-- All entries of the joint cross matrix have integrable defining products. -/
theorem Mechanism.countCrossMatrix_integrable (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) (i a : Fin d) :
    Integrable (fun z => M.countResidualVector q z i * M.countDifference q a z)
      (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel) :=
  M.countDifference_residual_integrable hM q a i _
    (M.countMeanVector_coordinate_measurable q i).measurable
    (M.countMeanVector_coordinate_integrable q i)

/-- Entrywise identification with the previously proved finite-sum cross moment. -/
theorem Mechanism.countCrossMatrix_eq (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) (i a : Fin d) :
    M.countCrossMatrix q i a = M.countShiftCrossMoment q a i (fun y => M.countMeanVector q y i) :=
  M.countShiftCrossMoment_integral hM q a i _
    (M.countMeanVector_coordinate_measurable q i).measurable
    (M.countMeanVector_coordinate_integrable q i)

/-- The actual matrix E[RDᵀ] converges to identity uniformly over compact interior parameters
and all private mechanisms; the chosen vector residual does not depend on epsilon. -/
theorem countCrossMatrix_uniform_on_compact (K : Set (CategoricalParameter d)) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (M : Mechanism (Option (Fin d)) Y n) (ρ : ℝ), IsZCDP M ρ →
      ∀ q ∈ K, ∀ i a : Fin d, |M.countCrossMatrix q i a - (1 : Matrix (Fin d) (Fin d) ℝ) i a| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := countShiftCrossMoment_uniform_on_compact (Y := Y) K hK ε hε
  refine ⟨N, ?_⟩
  intro n hn M ρ hM q hq i a
  rw [M.countCrossMatrix_eq hM q i a]
  exact hN n hn M ρ hM q hq a i _ (M.countMeanVector_coordinate_measurable q i)
    (M.countMeanVector_bounds q i)

/-- Zero-cell residual terms are actual restricted joint integrals for the fixed vector version. -/
theorem Mechanism.countZeroResidual_integral (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (a : Option (Fin d)) (i : Fin d) :
    (∫ z in {z : DatasetCountProfile (Option (Fin d)) n × Y | z.1.val a = 0},
      M.countResidualVector q z i ∂(iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)) =
        M.countZeroResidual q a i (fun y => M.countMeanVector q y i) := by
  let f := fun z : DatasetCountProfile (Option (Fin d)) n × Y =>
    if z.1.val a = 0 then M.countResidualVector q z i else 0
  have hm (c : DatasetCountProfile (Option (Fin d)) n) : Measurable (fun y => f (c, y)) := by
    by_cases hc : c.val a = 0
    · simpa [f, hc, countResidualVector] using
        (M.countMeanVector_coordinate_measurable q i).measurable.sub_const (c.val (some i) : ℝ)
    · simpa only [f, ite_eq_right hc] using (measurable_const : Measurable (fun _ : Y => (0 : ℝ)))
  have hi (c : DatasetCountProfile (Option (Fin d)) n) : Integrable (fun y => f (c, y)) (M.countChannel c) := by
    by_cases hc : c.val a = 0
    · have hr : Integrable (fun y => M.countMeanVector q y i - (c.val (some i) : ℝ)) (M.countChannel c) :=
        (M.countMeanVector_coordinate_integrable q i c).sub (integrable_const (c.val (some i) : ℝ))
      simpa [f, hc, countResidualVector] using hr
    · simpa only [f, ite_eq_right hc] using (integrable_const (0 : ℝ) : Integrable (fun _ : Y => (0 : ℝ)) (M.countChannel c))
  have hs : MeasurableSet {z : DatasetCountProfile (Option (Fin d)) n × Y | z.1.val a = 0} :=
    (Set.to_countable {c : DatasetCountProfile (Option (Fin d)) n | c.val a = 0}).measurableSet.preimage measurable_fst
  rw [← integral_indicator hs]
  have hind : Set.indicator {z : DatasetCountProfile (Option (Fin d)) n × Y | z.1.val a = 0}
      (fun z => M.countResidualVector q z i) = f := by
    funext z
    simp [Set.indicator, f]
  rw [hind]
  rw [finiteKernel_integral _ _ f hm hi, ← Fintype.sum_subtype_add_sum_subtype
    (fun c : DatasetCountProfile (Option (Fin d)) n => c.val a = 0)]
  have hz : (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // ¬ c.val a = 0},
      (iidCountLaw (categoricalLaw q) n {c.val}).toReal * ∫ y, f (c.val, y) ∂(M.countChannel c.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    simp [f, c.property]
  rw [hz, add_zero]
  unfold countZeroResidual
  apply Finset.sum_congr rfl
  intro c _
  simp [f, c.property, countResidualVector]

/-- Exact joint-law residual identity, including the two genuine boundary integrals.
Together with `countCrossMatrix_uniform_on_compact`, this closes the count-shift lemma
for the actual private count experiment. -/
theorem Mechanism.countCrossMatrix_exact (M : Mechanism (Option (Fin d)) Y n)
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) (i a : Fin d) :
    M.countCrossMatrix q i a =
      (if i = a then 1 else 0) * (1 - (1 - categoricalWeight q.val (some a)) ^ n) +
      (∫ z in {z : DatasetCountProfile (Option (Fin d)) n × Y | z.1.val none = 0},
        M.countResidualVector q z i ∂(iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)) -
      (∫ z in {z : DatasetCountProfile (Option (Fin d)) n × Y | z.1.val (some a) = 0},
        M.countResidualVector q z i ∂(iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)) := by
  rw [M.countCrossMatrix_eq hM q i a, M.countZeroResidual_integral, M.countZeroResidual_integral]
  have he := M.countShift_residual_exact hM q a i (fun y => M.countMeanVector q y i)
    (M.countMeanVector_coordinate_integrable q i)
  rw [categoricalCount_zero_mass] at he
  exact he

/-- Matrix-norm form of the compact- and mechanism-uniform count-shift cross identity.
The matrix norm is the existing finite entrywise supremum norm; d=0 is included. -/
theorem countCrossMatrix_norm_uniform_on_compact (K : Set (CategoricalParameter d)) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (M : Mechanism (Option (Fin d)) Y n) (ρ : ℝ), IsZCDP M ρ →
      ∀ q ∈ K, ‖M.countCrossMatrix q - 1‖ < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := countCrossMatrix_uniform_on_compact (Y := Y) K hK ε hε
  refine ⟨N, ?_⟩
  intro n hn M ρ hM q hq
  rw [Matrix.norm_lt_iff hε]
  intro i a
  simpa only [Matrix.sub_apply, Real.norm_eq_abs] using hN n hn M ρ hM q hq i a

end FormalDP
end

end
