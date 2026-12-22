import FormalDP.Statistics.Models.Categorical.HistogramMoments
import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration
import FormalDP.PrivateStatistics.Risk.ProfileNoise
import FormalDP.Privacy.Profile
import FormalDP.Privacy.ProfileScaling

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramJoint

Finite-sample interfaces for a jointly weighted categorical histogram.  The
weight vector is kept explicit: this makes both the replacement sensitivity
and the sampling risk visible at the same time, which is the finite analogue
of the weighted histogram input used in the privacy-dominated construction.

These are exact finite-sample statements.  They do not construct a joint
profile kernel, choose a partition, or assert an asymptotic attainment result.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace FormalDP

variable {d n : ℕ}
variable {Z : Type*} [MeasurableSpace Z] {κ : ℝ}

/-! ## Weighted centered histogram -/

/-- A finite-dimensional weighted centered histogram count. -/
def CategoricalHistogram.Weighted.centeredCount
    (q : CategoricalParameter d) (w : Fin d → ℝ) :
    Dataset (Option (Fin d)) n → E d :=
  fun S => WithLp.toLp 2
    (fun j => w j * (categoricalCountCoordinate j S - (n : ℝ) * q.val j))

/-! The inverse-cell-probability form is the finite categorical realization of
the histogram input used in the privacy-dominated construction.  We keep the
probability weights explicit rather than hiding them in a choice of Euclidean
coordinates. -/

/-- The centered count vector with one inverse-probability weight per cell. -/
def CategoricalHistogram.InverseProbability.centeredCount
    (q : CategoricalParameter d) :
    Dataset (Option (Fin d)) n → E d :=
  CategoricalHistogram.Weighted.centeredCount q (fun j : Fin d => (q.val j)⁻¹)

theorem CategoricalHistogram.InverseProbability.measurable
    (q : CategoricalParameter d) :
    Measurable (CategoricalHistogram.InverseProbability.centeredCount (n := n) q) := by
  exact measurable_of_countable _

/-- The scaled inverse-probability histogram used by the ambient release. -/
def CategoricalHistogram.ScaledInverseProbability.centeredCount
    (q : CategoricalParameter d) (γ : ℝ) :
    Dataset (Option (Fin d)) n → E d :=
  fun S => γ • CategoricalHistogram.InverseProbability.centeredCount q S

theorem CategoricalHistogram.ScaledInverseProbability.measurable
    (q : CategoricalParameter d) (γ : ℝ) :
    Measurable (CategoricalHistogram.ScaledInverseProbability.centeredCount (n := n)
      q γ) := by
  exact (CategoricalHistogram.InverseProbability.measurable q).const_smul γ

theorem CategoricalHistogram.Weighted.measurable
    (q : CategoricalParameter d) (w : Fin d → ℝ) :
    Measurable (CategoricalHistogram.Weighted.centeredCount (n := n) q w) := by
  exact measurable_of_countable _

theorem CategoricalHistogram.Weighted.update_sub
    (q : CategoricalParameter d) (w : Fin d → ℝ)
    (S : Dataset (Option (Fin d)) n) (i : Fin n) (y : Option (Fin d)) :
    CategoricalHistogram.Weighted.centeredCount q w (Function.update S i y) -
        CategoricalHistogram.Weighted.centeredCount q w S =
      WithLp.toLp 2
        (fun j => w j *
          ((if y = some j then (1 : ℝ) else 0) -
            (if S i = some j then (1 : ℝ) else 0))) := by
  ext j
  change w j * (categoricalCountCoordinate j (Function.update S i y) -
      (n : ℝ) * q.val j) -
    w j * (categoricalCountCoordinate j S - (n : ℝ) * q.val j) =
    w j * ((if y = some j then (1 : ℝ) else 0) -
      (if S i = some j then (1 : ℝ) else 0))
  calc
    w j * (categoricalCountCoordinate j (Function.update S i y) -
        (n : ℝ) * q.val j) -
        w j * (categoricalCountCoordinate j S - (n : ℝ) * q.val j) =
      w j * (categoricalCountCoordinate j (Function.update S i y) -
        categoricalCountCoordinate j S) := by ring
    _ = w j * ((if y = some j then (1 : ℝ) else 0) -
        (if S i = some j then (1 : ℝ) else 0)) := by
      rw [categoricalCountCoordinate_update_sub]

/-- The squared replacement sensitivity of a weighted histogram is bounded by
the squared Euclidean weight norm.  This is a finite-sample statement about
every ordered dataset replacement and does not use a probability law. -/
theorem CategoricalHistogram.Weighted.update_norm_sq_le
    (q : CategoricalParameter d) (w : Fin d → ℝ)
    (S : Dataset (Option (Fin d)) n) (i : Fin n) (y : Option (Fin d)) :
    ‖CategoricalHistogram.Weighted.centeredCount q w (Function.update S i y) -
        CategoricalHistogram.Weighted.centeredCount q w S‖ ^ 2 ≤
      ∑ j : Fin d, w j ^ 2 := by
  rw [CategoricalHistogram.Weighted.update_sub,
    PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro j hj
  have hdiff :
      ((if y = some j then (1 : ℝ) else 0) -
        (if S i = some j then (1 : ℝ) else 0)) ^ 2 ≤ 1 := by
    by_cases hy : y = some j <;> by_cases hS : S i = some j <;>
      simp [hy, hS]
  calc
    ‖w j * ((if y = some j then (1 : ℝ) else 0) -
        (if S i = some j then (1 : ℝ) else 0))‖ ^ 2 =
        w j ^ 2 * ((if y = some j then (1 : ℝ) else 0) -
          (if S i = some j then (1 : ℝ) else 0)) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      ring
    _ ≤ w j ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hdiff (sq_nonneg (w j))

/-! ## Exact finite-sample joint risk -/

theorem CategoricalHistogram.Weighted.memLp
    (q : CategoricalParameter d) (w : Fin d → ℝ) :
    MemLp (CategoricalHistogram.Weighted.centeredCount q w) 2
      (iidLaw (categoricalLaw q) n) := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
  change Integrable
    (fun S : Dataset (Option (Fin d)) n =>
      ‖WithLp.toLp 2
        (fun j => w j *
          (categoricalCountCoordinate j S - (n : ℝ) * q.val j))‖ ^ 2)
    (iidLaw (categoricalLaw q) n)
  simp_rw [PiLp.norm_sq_eq_of_L2]
  refine integrable_finsetSum Finset.univ ?_
  intro j hj
  have hmem := categoricalCountVector_memLp q n
  have hcoordLp := hmem.continuousLinearMap_comp
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) j)
  have hcoordInt : Integrable
      (fun S : Dataset (Option (Fin d)) n =>
        (categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2)
      (iidLaw (categoricalLaw q) n) := by
    simpa [categoricalCountCoordinate, categoricalCountVector,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
      hcoordLp.integrable_sq
  have hmul := hcoordInt.const_mul (w j ^ 2)
  simpa [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] using hmul

/-- Exact quadratic risk of the weighted centered histogram under the iid
categorical law.  The right side is the weighted trace of the multinomial
covariance, with all finite-dimensional sums explicit. -/
theorem CategoricalHistogram.Weighted.iidRisk
    (q : CategoricalParameter d) (w : Fin d → ℝ) :
    (∫ S, ‖CategoricalHistogram.Weighted.centeredCount q w S‖ ^ 2
      ∂iidLaw (categoricalLaw q) n) =
      (n : ℝ) * ∑ j : Fin d,
        w j ^ 2 * q.val j * (1 - q.val j) := by
  change (∫ S, ‖WithLp.toLp 2
      (fun j => w j *
        (categoricalCountCoordinate j S - (n : ℝ) * q.val j))‖ ^ 2
      ∂iidLaw (categoricalLaw q) n) = _
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [integral_finsetSum]
  · calc
      (∑ j : Fin d, ∫ (S : Dataset (Option (Fin d)) n),
          ‖w j * (categoricalCountCoordinate j S -
            (n : ℝ) * q.val j)‖ ^ 2 ∂iidLaw (categoricalLaw q) n) =
          ∑ j : Fin d, (n : ℝ) *
            (w j ^ 2 * q.val j * (1 - q.val j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hcoord := categoricalCountCoordinate_centered_secondMoment q n j
        rw [show (fun S : Dataset (Option (Fin d)) n =>
            ‖w j * (categoricalCountCoordinate j S -
              (n : ℝ) * q.val j)‖ ^ 2) =
            (fun S => w j ^ 2 *
              (categoricalCountCoordinate j S -
                (n : ℝ) * q.val j) ^ 2) by
          funext S
          rw [Real.norm_eq_abs, sq_abs]
          ring]
        rw [integral_const_mul, hcoord]
        ring
      _ = (n : ℝ) * ∑ j : Fin d,
          w j ^ 2 * q.val j * (1 - q.val j) := by
        rw [Finset.mul_sum]
  · intro j hj
    have hmem := categoricalCountVector_memLp q n
    have hcoordLp := hmem.continuousLinearMap_comp
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) j)
    have hcoordInt : Integrable
        (fun S : Dataset (Option (Fin d)) n =>
          (categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2)
        (iidLaw (categoricalLaw q) n) := by
      simpa [categoricalCountCoordinate, categoricalCountVector,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
        hcoordLp.integrable_sq
    have hmul := hcoordInt.const_mul (w j ^ 2)
    simpa [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] using hmul

/-! ## Profile-side additive-noise risk -/

/- The weighted centered histogram query can be read through the generic
   profile-noise adapter.  The profile hypothesis is explicit and independent
   of the finite sampling identity below. -/
theorem CategoricalHistogram.Weighted.profileRisk_noise_additive
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (P : Measure (Dataset (Option (Fin d)) n)) [IsProbabilityMeasure P]
    (q : CategoricalParameter d) (w : Fin d → ℝ) (a : E d) :
    profileRisk (N.toProfileKernel κ hprofile)
        (P.map (CategoricalHistogram.Weighted.centeredCount (n := n) q w))
        (fun z : E d => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      (∫⁻ S, ENNReal.ofReal
        (‖a - CategoricalHistogram.Weighted.centeredCount q w S‖ ^ 2) ∂P) +
        ENNReal.ofReal N.secondMoment := by
  exact FiniteDimensionalCenteredNoise.profileRisk_noise_additive
    N κ hprofile P (CategoricalHistogram.Weighted.centeredCount q w)
    (CategoricalHistogram.Weighted.measurable q w) a

/- The iid specialization exposes the exact multinomial sampling energy in the
   profile-risk expression.  It is a finite identity and makes no claim about
   a joint asymptotic release or its optimality. -/
theorem CategoricalHistogram.Weighted.profileRisk_iidRisk
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (q : CategoricalParameter d) (w : Fin d → ℝ) :
    profileRisk (N.toProfileKernel κ hprofile)
        ((iidLaw (categoricalLaw q) n).map
          (CategoricalHistogram.Weighted.centeredCount (n := n) q w))
        (fun z : E d => ENNReal.ofReal (‖z‖ ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * ∑ j : Fin d,
        w j ^ 2 * q.val j * (1 - q.val j)) +
        ENNReal.ofReal N.secondMoment := by
  have hadd := CategoricalHistogram.Weighted.profileRisk_noise_additive
    (n := n) (κ := κ) N hprofile (iidLaw (categoricalLaw q) n) q w 0
  have hmem := CategoricalHistogram.Weighted.memLp (n := n) q w
  have hi : Integrable
      (fun S : Dataset (Option (Fin d)) n =>
        ‖CategoricalHistogram.Weighted.centeredCount q w S‖ ^ 2)
      (iidLaw (categoricalLaw q) n) := hmem.norm.integrable_sq
  have hlin :
      (∫⁻ S : Dataset (Option (Fin d)) n,
        ENNReal.ofReal
          (‖CategoricalHistogram.Weighted.centeredCount q w S‖ ^ 2)
        ∂iidLaw (categoricalLaw q) n) =
        ENNReal.ofReal ((n : ℝ) * ∑ j : Fin d,
          w j ^ 2 * q.val j * (1 - q.val j)) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun S => sq_nonneg _)),
      CategoricalHistogram.Weighted.iidRisk]
  have hadd' :
      profileRisk (N.toProfileKernel κ hprofile)
          ((iidLaw (categoricalLaw q) n).map
            (CategoricalHistogram.Weighted.centeredCount (n := n) q w))
          (fun z : E d => ENNReal.ofReal (‖z‖ ^ 2)) =
        (∫⁻ S, ENNReal.ofReal
          (‖CategoricalHistogram.Weighted.centeredCount q w S‖ ^ 2)
          ∂iidLaw (categoricalLaw q) n) +
          ENNReal.ofReal N.secondMoment := by
    simpa only [sub_zero, zero_sub, norm_neg] using hadd
  rw [hadd', hlin]

/- The ambient privacy construction uses a nonnegative scaling of the centered
   histogram before applying the profile kernel.  This specialization records
   the exact corresponding risk identity, with the scale kept visible. -/
theorem CategoricalHistogram.ScaledWeighted.profileRisk_iidRisk
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (q : CategoricalParameter d) (w : Fin d → ℝ) (r : ℝ) :
    profileRisk (N.toProfileKernel κ hprofile)
        ((iidLaw (categoricalLaw q) n).map
          (fun S => r • CategoricalHistogram.Weighted.centeredCount q w S))
        (fun z : E d => ENNReal.ofReal (‖z‖ ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * r ^ 2 * ∑ j : Fin d,
        w j ^ 2 * q.val j * (1 - q.val j)) +
        ENNReal.ofReal N.secondMoment := by
  let w' : Fin d → ℝ := fun j => r * w j
  have hquery : CategoricalHistogram.Weighted.centeredCount (n := n) q w' =
      (fun S : Dataset (Option (Fin d)) n =>
        r • CategoricalHistogram.Weighted.centeredCount q w S) := by
    funext S
    ext j
    simp [w', CategoricalHistogram.Weighted.centeredCount, PiLp.smul_apply]
    ring
  have h := CategoricalHistogram.Weighted.profileRisk_iidRisk
    (n := n) N κ hprofile q w'
  rw [hquery] at h
  have hsum : ∑ j : Fin d,
      w' j ^ 2 * q.val j * (1 - q.val j) =
      r ^ 2 * ∑ j : Fin d, w j ^ 2 * q.val j * (1 - q.val j) := by
    calc
      ∑ j : Fin d, w' j ^ 2 * q.val j * (1 - q.val j) =
          ∑ j : Fin d, r ^ 2 * (w j ^ 2 * q.val j * (1 - q.val j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [w']
        ring
      _ = r ^ 2 * ∑ j : Fin d, w j ^ 2 * q.val j * (1 - q.val j) := by
        rw [Finset.mul_sum]
  rw [hsum] at h
  convert h using 1 <;> ring

/- The inverse-probability coordinates used by the source histogram have a
   particularly simple sampling term: positivity of each categorical cell
   cancels one inverse factor in the weighted formula. -/
theorem CategoricalHistogram.ScaledInverseProbability.profileRisk_iidRisk
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (q : CategoricalParameter d) (γ : ℝ) :
    profileRisk (N.toProfileKernel κ hprofile)
        ((iidLaw (categoricalLaw q) n).map
          (CategoricalHistogram.ScaledInverseProbability.centeredCount (n := n) q γ))
        (fun z : E d => ENNReal.ofReal (‖z‖ ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * γ ^ 2 * ∑ j : Fin d,
        (q.val j)⁻¹ * (1 - q.val j)) +
        ENNReal.ofReal N.secondMoment := by
  have h := CategoricalHistogram.ScaledWeighted.profileRisk_iidRisk
    (n := n) N κ hprofile q (fun j : Fin d => (q.val j)⁻¹) γ
  have hsum : ∑ j : Fin d,
      (q.val j)⁻¹ ^ 2 * q.val j * (1 - q.val j) =
      ∑ j : Fin d, (q.val j)⁻¹ * (1 - q.val j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hq : q.val j ≠ 0 := (q.property.1 j).ne'
    field_simp [hq]
  have hquery :
      (fun S : Dataset (Option (Fin d)) n =>
        γ • CategoricalHistogram.Weighted.centeredCount q
          (fun j : Fin d => (q.val j)⁻¹) S) =
        CategoricalHistogram.ScaledInverseProbability.centeredCount (n := n) q γ := by
    rfl
  rw [hquery] at h
  rw [hsum] at h
  exact h

/-! A direct adjacent-dataset specialization is convenient at call sites. -/

theorem CategoricalHistogram.Weighted.adjacent_norm_sq_le
    (q : CategoricalParameter d) (w : Fin d → ℝ)
    {S T : Dataset (Option (Fin d)) n} (hST : Adjacent S T) :
    ‖CategoricalHistogram.Weighted.centeredCount q w S -
        CategoricalHistogram.Weighted.centeredCount q w T‖ ^ 2 ≤
      ∑ j : Fin d, w j ^ 2 := by
  obtain ⟨i, y, hy, rfl⟩ := (adjacent_iff_update S T).mp hST
  simpa [norm_sub_rev] using
    CategoricalHistogram.Weighted.update_norm_sq_le q w S i y

theorem CategoricalHistogram.Weighted.adjacent_norm_le
    (q : CategoricalParameter d) (w : Fin d → ℝ)
    {S T : Dataset (Option (Fin d)) n} (hST : Adjacent S T) :
    dist (CategoricalHistogram.Weighted.centeredCount q w S)
        (CategoricalHistogram.Weighted.centeredCount q w T) ≤
      Real.sqrt (∑ j : Fin d, w j ^ 2) := by
  rw [dist_eq_norm]
  have hsq := CategoricalHistogram.Weighted.adjacent_norm_sq_le q w hST
  have hsum : 0 ≤ ∑ j : Fin d, w j ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (w j))
  nlinarith [Real.sq_sqrt hsum, Real.sqrt_nonneg (∑ j : Fin d, w j ^ 2)]

/-! The inverse-probability specialization records the actual replacement
radius used by the source histogram coordinates. -/

theorem CategoricalHistogram.InverseProbability.adjacent_norm_le
    (q : CategoricalParameter d)
    {S T : Dataset (Option (Fin d)) n} (hST : Adjacent S T) :
    dist (CategoricalHistogram.InverseProbability.centeredCount q S)
        (CategoricalHistogram.InverseProbability.centeredCount q T) ≤
      Real.sqrt (∑ j : Fin d, (q.val j)⁻¹ ^ 2) := by
  simpa [CategoricalHistogram.InverseProbability.centeredCount] using
    (CategoricalHistogram.Weighted.adjacent_norm_le q
      (fun j : Fin d => (q.val j)⁻¹) hST)

theorem CategoricalHistogram.ScaledInverseProbability.adjacent_norm_le
    (q : CategoricalParameter d) (γ : ℝ) (hγ : 0 ≤ γ)
    {S T : Dataset (Option (Fin d)) n} (hST : Adjacent S T) :
    dist (CategoricalHistogram.ScaledInverseProbability.centeredCount q γ S)
        (CategoricalHistogram.ScaledInverseProbability.centeredCount q γ T) ≤
      γ * Real.sqrt (∑ j : Fin d, (q.val j)⁻¹ ^ 2) := by
  calc
    dist (CategoricalHistogram.ScaledInverseProbability.centeredCount q γ S)
        (CategoricalHistogram.ScaledInverseProbability.centeredCount q γ T) =
        γ * dist (CategoricalHistogram.InverseProbability.centeredCount q S)
          (CategoricalHistogram.InverseProbability.centeredCount q T) := by
      simp only [CategoricalHistogram.ScaledInverseProbability.centeredCount]
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hγ]
    _ ≤ γ * Real.sqrt (∑ j : Fin d, (q.val j)⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (CategoricalHistogram.InverseProbability.adjacent_norm_le q hST)
        hγ

/-! ## Calibrated scaling -/

/- The privacy-dominated histogram is a nonnegative scalar multiple of the
   centered count vector.  This wrapper exposes the exact scaled sensitivity
   consumed by the profile scaling theorem, while keeping the finite-sample
   weight geometry explicit. -/
theorem CategoricalHistogram.Weighted.scaled_adjacent_norm_le
    (q : CategoricalParameter d) (w : Fin d → ℝ) (r : ℝ)
    (hr : 0 ≤ r) {S T : Dataset (Option (Fin d)) n} (hST : Adjacent S T) :
    dist (r • CategoricalHistogram.Weighted.centeredCount q w S)
        (r • CategoricalHistogram.Weighted.centeredCount q w T) ≤
      r * Real.sqrt (∑ j : Fin d, w j ^ 2) := by
  calc
    dist (r • CategoricalHistogram.Weighted.centeredCount q w S)
        (r • CategoricalHistogram.Weighted.centeredCount q w T) =
        r * dist (CategoricalHistogram.Weighted.centeredCount q w S)
          (CategoricalHistogram.Weighted.centeredCount q w T) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hr]
    _ ≤ r * Real.sqrt (∑ j : Fin d, w j ^ 2) :=
      mul_le_mul_of_nonneg_left
        (CategoricalHistogram.Weighted.adjacent_norm_le q w hST) hr

/- A direct calibrated privacy certificate for the scaled weighted histogram.
   The conclusion is intentionally phrased as the mechanism obtained by
   scaling the query before applying `K`; this is the form used by the
   ambient histogram construction. -/
theorem CategoricalHistogram.ScaledWeighted.isApproxDP
    (K : ProfileKernel κ (E d) Z) (q : CategoricalParameter d)
    (w : Fin d → ℝ) (r : ℝ) {ε δ : ℝ}
    (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hfactor : profileFactor κ
        (r * Real.sqrt (∑ j : Fin d, w j ^ 2)) ≤ approxDPFactor ε)
    (hdefect : profileDefect κ
        (r * Real.sqrt (∑ j : Fin d, w j ^ 2)) ≤ approxDPDefect δ) :
    IsApproxDP
      (K.mechanism
        (r • CategoricalHistogram.Weighted.centeredCount (n := n) q w)
        (show Measurable
            (r • CategoricalHistogram.Weighted.centeredCount (n := n) q w) from
          (CategoricalHistogram.Weighted.measurable (n := n) q w).const_smul r))
      ε δ := by
  exact isApproxDP_of_nonneg_scaled_profileKernel K
    (CategoricalHistogram.Weighted.centeredCount q w)
    (CategoricalHistogram.Weighted.measurable q w)
    r (Real.sqrt (∑ j : Fin d, w j ^ 2)) ε δ hr hκ hκ1
    (fun S T hST =>
      CategoricalHistogram.Weighted.adjacent_norm_le q w hST)
    hfactor hdefect

/- The budget-level form is the one used by the finite-histogram calibration:
   the scaled replacement radius is compared directly with
   `dpCalibratedEta`, and the two profile inequalities are supplied by the
   common calibration lemma. -/
theorem CategoricalHistogram.ScaledWeighted.isApproxDP_of_calibration
    (K : ProfileKernel κ (E d) Z) (q : CategoricalParameter d)
    (w : Fin d → ℝ) (r : ℝ) {ε δ : ℝ}
    (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hη : r * Real.sqrt (∑ j : Fin d, w j ^ 2) ≤
      dpCalibratedEta κ ε δ) :
    IsApproxDP
      (K.mechanism
        (r • CategoricalHistogram.Weighted.centeredCount (n := n) q w)
        (show Measurable
            (r • CategoricalHistogram.Weighted.centeredCount (n := n) q w) from
          (CategoricalHistogram.Weighted.measurable (n := n) q w).const_smul r))
      ε δ := by
  apply CategoricalHistogram.ScaledWeighted.isApproxDP
    K q w r hr hκ hκ1
  · exact (profileFactor_mono_of_le hκ hη).trans
      (profileFactor_calibrated_le hκ hκ1 hε hδ)
  · exact (profileDefect_mono_of_le hκ hκ1
      (mul_nonneg hr (Real.sqrt_nonneg _)) hη).trans
      (profileDefect_calibrated_le hκ hκ1 hε hδ)

/-! The finite calibration and risk obligations can be consumed together at
   the histogram call site.  The two components remain separate in the proof:
   privacy uses only the replacement radius and profile calibration, whereas
   the risk identity uses the iid categorical law and the noise second moment. -/

/-- A calibrated scaled weighted histogram is private and has its exact iid
profile-risk decomposition under one explicitly profiled centered noise law. -/
theorem CategoricalHistogram.ScaledWeighted.isApproxDP_with_iidRisk_of_calibration
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (q : CategoricalParameter d) (w : Fin d → ℝ) (r : ℝ) {ε δ : ℝ}
    (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hη : r * Real.sqrt (∑ j : Fin d, w j ^ 2) ≤
      dpCalibratedEta κ ε δ) :
    IsApproxDP
      ((N.toProfileKernel κ hprofile).mechanism
        (r • CategoricalHistogram.Weighted.centeredCount (n := n) q w)
        ((CategoricalHistogram.Weighted.measurable (n := n) q w).const_smul r))
      ε δ ∧
    profileRisk (N.toProfileKernel κ hprofile)
        ((iidLaw (categoricalLaw q) n).map
          (fun S => r • CategoricalHistogram.Weighted.centeredCount q w S))
        (fun z : E d => ENNReal.ofReal (‖z‖ ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * r ^ 2 * ∑ j : Fin d,
        w j ^ 2 * q.val j * (1 - q.val j)) +
        ENNReal.ofReal N.secondMoment := by
  constructor
  · exact CategoricalHistogram.ScaledWeighted.isApproxDP_of_calibration
      (n := n) (κ := κ) (N.toProfileKernel κ hprofile) q w r hr hκ hκ1 hε hδ hη
  · exact CategoricalHistogram.ScaledWeighted.profileRisk_iidRisk
      (n := n) N κ hprofile q w r

/- The profile-risk statement above is often consumed through the actual
   dataset mechanism.  This companion keeps that presentation explicit: the
   privacy certificate and the exact iid risk identity refer to the same
   mechanism, so a caller need not insert a separate profile-to-mechanism
   conversion at a finite-histogram call site. -/
theorem CategoricalHistogram.ScaledWeighted.isApproxDP_with_iidMechanismRisk_of_calibration
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (q : CategoricalParameter d) (w : Fin d → ℝ) (r : ℝ) {ε δ : ℝ}
    (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hη : r * Real.sqrt (∑ j : Fin d, w j ^ 2) ≤
      dpCalibratedEta κ ε δ) :
    IsApproxDP
      ((N.toProfileKernel κ hprofile).mechanism
        (r • CategoricalHistogram.Weighted.centeredCount (n := n) q w)
        ((CategoricalHistogram.Weighted.measurable (n := n) q w).const_smul r))
      ε δ ∧
    mechanismRisk
      ((N.toProfileKernel κ hprofile).mechanism
        (r • CategoricalHistogram.Weighted.centeredCount (n := n) q w)
        ((CategoricalHistogram.Weighted.measurable (n := n) q w).const_smul r))
      (iidLaw (categoricalLaw q) n)
      (fun z : E d => ENNReal.ofReal (‖z‖ ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * r ^ 2 * ∑ j : Fin d,
        w j ^ 2 * q.val j * (1 - q.val j)) +
        ENNReal.ofReal N.secondMoment := by
  have hjoint :=
    CategoricalHistogram.ScaledWeighted.isApproxDP_with_iidRisk_of_calibration
      (n := n) N κ hprofile q w r hr hκ hκ1 hε hδ hη
  refine ⟨hjoint.1, ?_⟩
  calc
    mechanismRisk
        ((N.toProfileKernel κ hprofile).mechanism
          (r • CategoricalHistogram.Weighted.centeredCount (n := n) q w)
          ((CategoricalHistogram.Weighted.measurable (n := n) q w).const_smul r))
        (iidLaw (categoricalLaw q) n)
        (fun z : E d => ENNReal.ofReal (‖z‖ ^ 2)) =
      profileRisk (N.toProfileKernel κ hprofile)
        ((iidLaw (categoricalLaw q) n).map
          (fun S : Dataset (Option (Fin d)) n =>
            r • CategoricalHistogram.Weighted.centeredCount q w S))
        (fun z : E d => ENNReal.ofReal (‖z‖ ^ 2)) := by
      exact (N.toProfileKernel κ hprofile).mechanismRisk_eq_profileRisk_map
        (fun S : Dataset (Option (Fin d)) n =>
          r • CategoricalHistogram.Weighted.centeredCount q w S)
        ((CategoricalHistogram.Weighted.measurable (n := n) q w).const_smul r)
        (iidLaw (categoricalLaw q) n)
        (fun z : E d => ENNReal.ofReal (‖z‖ ^ 2)) (by fun_prop)
    _ = ENNReal.ofReal ((n : ℝ) * r ^ 2 * ∑ j : Fin d,
          w j ^ 2 * q.val j * (1 - q.val j)) +
        ENNReal.ofReal N.secondMoment := hjoint.2

/- The inverse-cell-probability specialization is the source-space form used
   by the ambient histogram.  Keeping it as a named entrypoint avoids making
   callers repeat the finite algebra which cancels one factor of `q.val j` in
   the multinomial covariance. -/
theorem CategoricalHistogram.ScaledInverseProbability.isApproxDP_with_iidMechanismRisk_of_calibration
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (q : CategoricalParameter d) (γ r : ℝ) {ε δ : ℝ}
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hη : r * γ * Real.sqrt (∑ j : Fin d, (q.val j)⁻¹ ^ 2) ≤
      dpCalibratedEta κ ε δ) :
    IsApproxDP
      ((N.toProfileKernel κ hprofile).mechanism
        ((r * γ) • CategoricalHistogram.InverseProbability.centeredCount (n := n) q)
        ((CategoricalHistogram.InverseProbability.measurable
          (n := n) q).const_smul (r * γ))) ε δ ∧
    mechanismRisk
      ((N.toProfileKernel κ hprofile).mechanism
        ((r * γ) • CategoricalHistogram.InverseProbability.centeredCount (n := n) q)
        ((CategoricalHistogram.InverseProbability.measurable
          (n := n) q).const_smul (r * γ)))
      (iidLaw (categoricalLaw q) n)
      (fun z : E d => ENNReal.ofReal (‖z‖ ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * (r * γ) ^ 2 * ∑ j : Fin d,
        (q.val j)⁻¹ * (1 - q.val j)) +
        ENNReal.ofReal N.secondMoment := by
  have hbase :=
    CategoricalHistogram.ScaledWeighted.isApproxDP_with_iidMechanismRisk_of_calibration
      (n := n) N κ hprofile q (fun j : Fin d => (q.val j)⁻¹) (r * γ)
      (mul_nonneg hr hγ) hκ hκ1 hε hδ (by simpa [mul_assoc] using hη)
  have hsum : ∑ j : Fin d,
      ((q.val j) ^ 2)⁻¹ * q.val j * (1 - q.val j) =
      ∑ j : Fin d, (q.val j)⁻¹ * (1 - q.val j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hq : q.val j ≠ 0 := (q.property.1 j).ne'
    field_simp [hq]
  simpa [CategoricalHistogram.InverseProbability.centeredCount,
    CategoricalHistogram.Weighted.centeredCount, hsum] using hbase

/- The source histogram has inverse cell-probability coordinates.  In the
   present Euclidean representation its replacement radius is therefore
   controlled by the displayed weighted norm.  The hypothesis keeps this
   geometric factor visible, rather than identifying it with the scalar
   calibration scale without proof. -/
include n
theorem CategoricalHistogram.ScaledInverseProbability.isApproxDP_of_calibration
    (K : ProfileKernel κ (E d) Z) (q : CategoricalParameter d)
    (γ r : ℝ) {ε δ : ℝ}
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hη : r * γ * Real.sqrt (∑ j : Fin d, (q.val j)⁻¹ ^ 2) ≤
      dpCalibratedEta κ ε δ) :
    IsApproxDP
      (K.mechanism
        ((r * γ) • CategoricalHistogram.InverseProbability.centeredCount (n := n) q)
        ((CategoricalHistogram.InverseProbability.measurable
          (n := n) q).const_smul (r * γ))) ε δ := by
  have hbase :=
    CategoricalHistogram.ScaledWeighted.isApproxDP_of_calibration
      (n := n) K q (fun j : Fin d => (q.val j)⁻¹) (r * γ)
      (mul_nonneg hr hγ) hκ hκ1 hε hδ (by
        simpa [mul_assoc] using hη)
  simpa [CategoricalHistogram.ScaledInverseProbability.centeredCount,
    CategoricalHistogram.InverseProbability.centeredCount, smul_smul] using hbase

/-! ## A profile privacy bridge -/

include n
/-- A profile kernel applied to the weighted centered histogram is private once
its profile factor and defect are bounded at the single finite-sample
sensitivity radius.  The theorem is a joint vector statement; the risk
identity above and the privacy certificate below remain logically separate. -/
theorem CategoricalHistogram.Weighted.isApproxDP
    (K : ProfileKernel κ (E d) Z) (q : CategoricalParameter d)
    (w : Fin d → ℝ) {ε δ γ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hfactor : profileFactor κ γ ≤ approxDPFactor ε)
    (hdefect : profileDefect κ γ ≤ approxDPDefect δ)
    (hγ : Real.sqrt (∑ j : Fin d, w j ^ 2) ≤ γ) :
    IsApproxDP
      (K.mechanism (CategoricalHistogram.Weighted.centeredCount (n := n) q w)
        (CategoricalHistogram.Weighted.measurable q w)) ε δ := by
  apply isApproxDP_of_profileKernel K
    (CategoricalHistogram.Weighted.centeredCount (n := n) q w)
    (CategoricalHistogram.Weighted.measurable q w)
  · intro S T hST
    exact (profileFactor_mono_of_le hκ
      ((CategoricalHistogram.Weighted.adjacent_norm_le q w hST).trans hγ)).trans
      hfactor
  · intro S T hST
    exact (profileDefect_mono_of_le hκ hκ1 dist_nonneg
      ((CategoricalHistogram.Weighted.adjacent_norm_le q w hST).trans hγ)).trans
      hdefect

end FormalDP
end
