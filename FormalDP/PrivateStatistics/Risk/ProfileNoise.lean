import FormalDP.Privacy.ProfileNoise
import FormalDP.Privacy.ProfileTruncatedLaplaceE1
import FormalDP.PrivateStatistics.ProfileRisk
import FormalDP.Statistics.Decision.Risk
import FormalDP.LinearAlgebra.Factorization
import FormalDP.Statistics.Scores.Moments.SecondMoment

/-!
# PrivateStatistics / Risk / ProfileNoise

Exact risk identities for finite-dimensional centred additive noise.  The
probability interface supplies centering and the second moment; privacy remains
an independent profile certificate.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {d n : ℕ}

namespace FiniteDimensionalCenteredNoise

/-- The actual additive release risk is the loss integral of the query law
bound to the noise kernel. No privacy or moment condition is used. -/
theorem mechanismRisk_eq_lintegral_bind (N : FiniteDimensionalCenteredNoise d)
    (P : Measure (Dataset X n)) (q : Dataset X n → E d) (hq : Measurable q)
    (loss : E d → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (N.mechanism q hq) P loss =
      ∫⁻ z, loss z ∂((P.map q).bind N.noiseKernel) := by
  rw [Measure.lintegral_bind N.noiseKernel.aemeasurable hloss.aemeasurable,
    lintegral_map hloss.lintegral_kernel hq]
  unfold mechanismRisk
  simp only [mechanism_apply]

/-! ## Weighted noise energy -/

/-- A PSD continuous linear weight has an integrable quadratic energy under a
finite-dimensional centered noise law.  The Gram factorization is used only
to expose this energy as a squared norm. -/
theorem weightedSecondMoment_integrable (N : FiniteDimensionalCenteredNoise d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    Integrable (fun z : E d => ⟪z, W z⟫) N.law := by
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hW
  rw [← hA]
  simpa only [gram_inner, real_inner_self_eq_norm_sq] using
    (N.memLp_two.continuousLinearMap_comp A).integrable_norm_pow'

theorem weightedSecondMoment_nonneg (N : FiniteDimensionalCenteredNoise d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    0 ≤ N.weightedSecondMoment W := by
  exact integral_nonneg (fun z => hW.2 z)

/-- For centered noise the weighted energy is the trace of its actual
covariance against W. -/
theorem weightedSecondMoment_eq_trace (N : FiniteDimensionalCenteredNoise d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    N.weightedSecondMoment W = Matrix.trace (operatorMatrix d W *
      operatorMatrix d (FormalDP.secondMoment (fun z : E d => z) N.memLp_two)) :=
  secondMoment_weighted_trace _ N.memLp_two W hW

/- The conditional quadratic-loss identity is stated at the translated-law
level so it can be reused by both mechanism and profile-risk consumers. -/
/-- A centered additive law splits PSD weighted squared error into the
deterministic displacement and the weighted second moment of the noise. -/
theorem translatedLaw_quadraticLoss (N : FiniteDimensionalCenteredNoise d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) (b a : E d) :
    (∫⁻ z : E d, quadraticLoss W a z ∂N.translatedLaw b) =
      ENNReal.ofReal (⟪a - b, W (a - b)⟫ + N.weightedSecondMoment W) := by
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hW
  let x : E d := a - b
  have hAlp : MemLp (fun z : E d => A z) 2 N.law :=
    N.memLp_two.continuousLinearMap_comp A
  have hAquad : Integrable (fun z : E d => ‖A z‖ ^ 2) N.law :=
    hAlp.integrable_norm_pow'
  have hAcross : Integrable (fun z : E d => ⟪A z, A x⟫) N.law := by
    exact (hAlp.inner_const (𝕜 := ℝ) (A x)).integrable (by norm_num)
  have hAconst : Integrable (fun _ : E d => ‖A x‖ ^ 2) N.law :=
    integrable_const _
  have hcomp : Integrable (fun z : E d => ‖A (b + z - a)‖ ^ 2) N.law := by
    have hsplit : (fun z : E d => ‖A (b + z - a)‖ ^ 2) =
        (fun z => ‖A z‖ ^ 2 - 2 * ⟪A z, A x⟫ + ‖A x‖ ^ 2) := by
      funext z
      have he : b + z - a = z - x := by dsimp [x]; abel
      rw [he, map_sub, norm_sub_sq_real]
    rw [hsplit]
    exact (hAquad.sub (hAcross.const_mul 2)).add hAconst
  have hi : Integrable (fun z : E d => ⟪z - a, W (z - a)⟫)
      (N.translatedLaw b) := by
    change Integrable (fun z : E d => ⟪z - a, W (z - a)⟫)
      (N.law.map (fun z => b + z))
    apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
    have hrewrite : (fun z : E d => ⟪b + z - a, W (b + z - a)⟫) =
        (fun z : E d => ‖A (b + z - a)‖ ^ 2) := by
      funext z
      rw [← hA, gram_inner, real_inner_self_eq_norm_sq]
    change Integrable (fun z : E d => ⟪b + z - a, W (b + z - a)⟫) N.law
    rw [hrewrite]
    exact hcomp
  change (∫⁻ z : E d, ENNReal.ofReal (⟪z - a, W (z - a)⟫)
      ∂N.translatedLaw b) = _
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun z => hW.2 (z - a)))]
  change ENNReal.ofReal (∫ z : E d, ⟪z - a, W (z - a)⟫
      ∂N.law.map (fun z => b + z)) = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hcross : (∫ z : E d, 2 * ⟪A z, A x⟫ ∂N.law) = 0 := by
    rw [integral_const_mul]
    have hzero : (∫ z : E d, ⟪A z, A x⟫ ∂N.law) = 0 := by
      calc
        (∫ z : E d, ⟪A z, A x⟫ ∂N.law) =
            ∫ z : E d, ⟪A x, A z⟫ ∂N.law := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall (fun z => real_inner_comm _ _)
        _ = ⟪A x, ∫ z : E d, A z ∂N.law⟫ :=
          integral_inner (A.integrable_comp N.integrable_id) (A x)
        _ = 0 := by
          rw [A.integral_comp_comm N.integrable_id, N.integral_id, map_zero]
          simp
    rw [hzero, mul_zero]
  have hsplit : (fun z : E d => ⟪b + z - a, W (b + z - a)⟫) =
      (fun z => ‖A z‖ ^ 2 - 2 * ⟪A z, A x⟫ + ‖A x‖ ^ 2) := by
    funext z
    have he : b + z - a = z - x := by dsimp [x]; abel
    rw [he, ← hA]
    calc
      ⟪z - x, (gram A) (z - x)⟫ = ‖A (z - x)‖ ^ 2 := by
        rw [gram_inner, real_inner_self_eq_norm_sq]
      _ = ‖A z‖ ^ 2 - 2 * ⟪A z, A x⟫ + ‖A x‖ ^ 2 := by
        rw [map_sub, norm_sub_sq_real]
  rw [hsplit]
  have hcalc :
      (∫ z : E d, ‖A z‖ ^ 2 - 2 * ⟪A z, A x⟫ + ‖A x‖ ^ 2 ∂N.law) =
        ‖A x‖ ^ 2 + N.weightedSecondMoment W := by
    calc
      _ = (∫ z : E d, ‖A z‖ ^ 2 - 2 * ⟪A z, A x⟫ ∂N.law) +
          ∫ z : E d, ‖A x‖ ^ 2 ∂N.law := by
        simpa only [Pi.sub_apply] using
          (integral_add (μ := N.law)
            (f := fun z : E d => ‖A z‖ ^ 2 - 2 * ⟪A z, A x⟫)
            (g := fun _ : E d => ‖A x‖ ^ 2)
            (hAquad.sub (hAcross.const_mul 2)) hAconst)
      _ = ((∫ z : E d, ‖A z‖ ^ 2 ∂N.law) -
          ∫ z : E d, 2 * ⟪A z, A x⟫ ∂N.law) +
          ∫ z : E d, ‖A x‖ ^ 2 ∂N.law := by
        congr 1
        simpa only [Pi.sub_apply] using
          (integral_sub (μ := N.law) hAquad (hAcross.const_mul 2))
      _ = ‖A x‖ ^ 2 + N.weightedSecondMoment W := by
        have henergy : (∫ z : E d, ‖A z‖ ^ 2 ∂N.law) =
            N.weightedSecondMoment W := by
          unfold weightedSecondMoment
          change (∫ z : E d, ‖A z‖ ^ 2 ∂N.law) =
            ∫ z : E d, ⟪z, W z⟫ ∂N.law
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z => by
            rw [← hA]
            change ‖A z‖ ^ 2 = ⟪z, (gram A) z⟫
            rw [gram_inner, real_inner_self_eq_norm_sq])
        rw [hcross, sub_zero, integral_const, henergy]
        simp
        ring
  rw [hcalc]
  rw [← hA, gram_inner, real_inner_self_eq_norm_sq]

/-! ## Conditional vector risk -/

/-- The translated squared error around an arbitrary target splits into its
deterministic displacement and the centred noise second moment. -/
theorem translatedLaw_squaredError (N : FiniteDimensionalCenteredNoise d)
    (b a : E d) :
    (∫⁻ z : E d, ENNReal.ofReal (‖z - a‖ ^ 2) ∂N.translatedLaw b) =
      ENNReal.ofReal (‖a - b‖ ^ 2 + N.secondMoment) := by
  have hinner : Integrable (fun z : E d => ⟪z, a - b⟫) N.law := by
    exact (N.memLp_two.inner_const (𝕜 := ℝ) (a - b)).integrable (by norm_num)
  have hconst : Integrable (fun _ : E d => ‖a - b‖ ^ 2) N.law :=
    integrable_const _
  have hquad : Integrable (fun z : E d => ‖z‖ ^ 2) N.law :=
    N.secondMoment_integrable
  have hcomp : Integrable (fun z : E d => ‖b + z - a‖ ^ 2) N.law := by
    have hsplit : (fun z : E d => ‖b + z - a‖ ^ 2) =
        (fun z => ‖z‖ ^ 2 - 2 * ⟪z, a - b⟫ + ‖a - b‖ ^ 2) := by
      funext z
      rw [show b + z - a = z - (a - b) by abel, norm_sub_sq_real]
    rw [hsplit]
    exact (hquad.sub (hinner.const_mul 2)).add hconst
  have hi : Integrable (fun z : E d => ‖z - a‖ ^ 2)
      (N.translatedLaw b) := by
    change Integrable (fun z : E d => ‖z - a‖ ^ 2)
      (N.law.map (fun z => b + z))
    apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
    simpa [Function.comp_def] using hcomp
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun z => sq_nonneg ‖z - a‖))]
  change ENNReal.ofReal (∫ z : E d, ‖z - a‖ ^ 2 ∂N.law.map
      (fun z => b + z)) = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hsplit : (fun z : E d => ‖b + z - a‖ ^ 2) =
      (fun z => ‖z‖ ^ 2 - 2 * ⟪z, a - b⟫ + ‖a - b‖ ^ 2) := by
    funext z
    rw [show b + z - a = z - (a - b) by abel, norm_sub_sq_real]
  rw [hsplit]
  have hcross : (∫ z : E d, 2 * ⟪z, a - b⟫ ∂N.law) = 0 := by
    rw [integral_const_mul]
    have hzero : (∫ z : E d, ⟪z, a - b⟫ ∂N.law) = 0 := by
      calc
        (∫ z : E d, ⟪z, a - b⟫ ∂N.law) =
            ∫ z : E d, ⟪a - b, z⟫ ∂N.law := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall (fun z => real_inner_comm _ _)
        _ = ⟪a - b, ∫ z : E d, z ∂N.law⟫ :=
          integral_inner N.integrable_id (a - b)
        _ = 0 := by rw [N.integral_id]; simp
    rw [hzero, mul_zero]
  apply congrArg ENNReal.ofReal
  calc
    (∫ z : E d, ‖z‖ ^ 2 - 2 * ⟪z, a - b⟫ +
        ‖a - b‖ ^ 2 ∂N.law) =
        (∫ z : E d, ‖z‖ ^ 2 - 2 * ⟪z, a - b⟫ ∂N.law) +
          ∫ z : E d, ‖a - b‖ ^ 2 ∂N.law := by
      simpa only [Pi.sub_apply] using
        (integral_add (μ := N.law)
          (f := fun z : E d => ‖z‖ ^ 2 - 2 * ⟪z, a - b⟫)
          (g := fun _ : E d => ‖a - b‖ ^ 2)
          (hquad.sub (hinner.const_mul 2)) hconst)
    _ = ((∫ z : E d, ‖z‖ ^ 2 ∂N.law) -
          ∫ z : E d, 2 * ⟪z, a - b⟫ ∂N.law) +
          ∫ z : E d, ‖a - b‖ ^ 2 ∂N.law := by
      congr 1
      simpa only [Pi.sub_apply] using
        (integral_sub (μ := N.law) hquad (hinner.const_mul 2))
    _ = ‖a - b‖ ^ 2 + N.secondMoment := by
      rw [hcross, sub_zero, integral_const, N.secondMoment_eq_integral]
      simp
      ring

/-- A centred additive noise law has exactly its total second moment as the
conditional Euclidean squared error around its input. -/
theorem noiseKernel_squaredError (N : FiniteDimensionalCenteredNoise d)
    (a : E d) :
    (∫⁻ z : E d, ENNReal.ofReal (‖z - a‖ ^ 2) ∂N.noiseKernel a) =
      ENNReal.ofReal N.secondMoment := by
  simpa [N.noiseKernel_apply] using N.translatedLaw_squaredError a a

/-- A finite-dimensional centred additive-noise release has additive Euclidean
squared risk: query error and independent noise energy are separated exactly. -/
theorem mechanismRisk_noise_additive (N : FiniteDimensionalCenteredNoise d)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E d) (hq : Measurable q) (a : E d) :
    mechanismRisk (N.mechanism q hq) P
        (fun z : E d => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
        ENNReal.ofReal N.secondMoment := by
  unfold mechanismRisk
  simp_rw [FiniteDimensionalCenteredNoise.mechanism_apply,
    N.noiseKernel_apply, N.translatedLaw_squaredError]
  have hqerr : Measurable
      (fun S : Dataset X n => ENNReal.ofReal (‖a - q S‖ ^ 2)) := by
    fun_prop
  have hsplit : (fun S : Dataset X n =>
      ENNReal.ofReal (‖a - q S‖ ^ 2 + N.secondMoment)) =
      (fun S => ENNReal.ofReal (‖a - q S‖ ^ 2) +
        ENNReal.ofReal N.secondMoment) := by
    funext S
    rw [ENNReal.ofReal_add]
    · positivity
    · exact N.secondMoment_nonneg
  rw [hsplit, lintegral_add_left hqerr]
  simp

/- The same finite-dimensional additive release identity for the PSD
   quadratic losses used by the manuscript.  Keeping the weight explicit is
   useful when a profile noise is subsequently compared with a singular
   information matrix. -/
theorem mechanismRisk_noise_quadratic
    (N : FiniteDimensionalCenteredNoise d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E d) (hq : Measurable q) (a : E d) :
    mechanismRisk (N.mechanism q hq) P (quadraticLoss W a) =
      (∫⁻ S, ENNReal.ofReal
        ⟪a - q S, W (a - q S)⟫ ∂P) +
        ENNReal.ofReal (N.weightedSecondMoment W) := by
  unfold mechanismRisk
  simp_rw [FiniteDimensionalCenteredNoise.mechanism_apply,
    N.noiseKernel_apply,
    N.translatedLaw_quadraticLoss W hW]
  have hqerr : Measurable
      (fun S : Dataset X n => ENNReal.ofReal
        ⟪a - q S, W (a - q S)⟫) := by
    fun_prop
  have hsplit : (fun S : Dataset X n => ENNReal.ofReal
      (⟪a - q S, W (a - q S)⟫ + N.weightedSecondMoment W)) =
      (fun S => ENNReal.ofReal ⟪a - q S, W (a - q S)⟫ +
        ENNReal.ofReal (N.weightedSecondMoment W)) := by
    funext S
    rw [ENNReal.ofReal_add (hW.2 _) (N.weightedSecondMoment_nonneg W hW)]
  rw [hsplit, lintegral_add_left hqerr]
  simp

/-- An actual square-integrable query plus independently scaled centered noise
has exactly three risk terms: sampling covariance, noise energy, and bias.
The supplied mean is an equality of actual integrals, not a risk certificate. -/
theorem mechanismRisk_scaled_noise_quadratic_of_mean
    (N : FiniteDimensionalCenteredNoise d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E d) (hq : Measurable q) (hq2 : MemLp q 2 P)
    (b : E d) (hmean : ∫ S, q S ∂P = b) (c r : ℝ) (a : E d) :
    mechanismRisk ((N.scaledNoise r).mechanism (fun S => c • q S) (hq.const_smul c))
        P (quadraticLoss W a) =
      ENNReal.ofReal (c ^ 2 * Matrix.trace (operatorMatrix d W *
          operatorMatrix d (FormalDP.secondMoment (fun S => q S - b) (hq2.sub (memLp_const b)))) +
        r ^ 2 * N.weightedSecondMoment W + ⟪a - c • b, W (a - c • b)⟫) := by
  have hcenter : (∫ S, q S - b ∂P) = 0 := by
    rw [integral_sub (hq2.integrable (by norm_num)) (integrable_const _), hmean]
    simp
  have herr := memLp_two_integrable_quadratic (fun S => a - c • q S)
    ((memLp_const a).sub (hq2.const_smul c)) W hW
  have hi := integral_quadratic_centered_affine (fun S => q S - b)
    (hq2.sub (memLp_const b)) hcenter W hW (-c) (a - c • b)
  have he (S : Dataset X n) : (-c) • (q S - b) + (a - c • b) = a - c • q S := by
    simp only [neg_smul, smul_sub]
    abel
  simp only [he, neg_sq] at hi
  rw [mechanismRisk_noise_quadratic _ W hW,
    ← ofReal_integral_eq_lintegral_ofReal herr (Filter.Eventually.of_forall (fun S => hW.2 _)),
    ← ENNReal.ofReal_add (integral_nonneg (fun S => hW.2 _))
      ((N.scaledNoise r).weightedSecondMoment_nonneg W hW),
    hi, weightedSecondMoment_scaledLaw]
  congr 1
  ring

/-- Affine restoration of the same actual additive release preserves its
three-term risk identity. Both scaling parameters may vanish. -/
theorem mechanismRisk_affine_noise_quadratic_of_mean
    (N : FiniteDimensionalCenteredNoise d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E d) (hq : Measurable q) (hq2 : MemLp q 2 P)
    (b : E d) (hmean : ∫ S, q S ∂P = b) (η c : ℝ) (center a : E d) :
    mechanismRisk (N.mechanism (fun S => η • q S) (hq.const_smul η)) P
        (fun z => quadraticLoss W a (center + c • z)) =
      ENNReal.ofReal ((c * η) ^ 2 * Matrix.trace (operatorMatrix d W *
          operatorMatrix d (FormalDP.secondMoment (fun S => q S - b) (hq2.sub (memLp_const b)))) +
        c ^ 2 * N.weightedSecondMoment W +
        ⟪a - center - (c * η) • b, W (a - center - (c * η) • b)⟫) := by
  have he : (fun z => quadraticLoss W a (center + c • z)) =
      fun z => quadraticLoss W (a - center) (c • z) := by
    funext z
    have hz : center + c • z - a = c • z - (a - center) := by abel
    simp only [quadraticLoss, hz]
  have hp := mechanismRisk_postprocess
    (N.mechanism (fun S => η • q S) (hq.const_smul η)) (fun z => c • z)
    (measurable_id.const_smul c) P _ (measurable_quadraticLoss W (a - center))
  simp only [Function.comp_def] at hp
  rw [he, ← hp,
    ← N.scaledNoise_mechanism_eq_postprocess c (fun S => η • q S) (hq.const_smul η)]
  simpa only [smul_smul] using
    N.mechanismRisk_scaled_noise_quadratic_of_mean W hW P q hq hq2 b hmean
      (c * η) c (a - center)

/-- A constant vector query followed by centred additive noise has exactly the
noise second moment as its mechanism risk, for every probability sample law. -/
theorem mechanismRisk_noise_constant (N : FiniteDimensionalCenteredNoise d)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P] (a : E d) :
    mechanismRisk (N.mechanism (fun _ : Dataset X n => a) measurable_const)
        P (fun z : E d => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      ENNReal.ofReal N.secondMoment := by
  unfold mechanismRisk
  simp_rw [FiniteDimensionalCenteredNoise.mechanism_apply,
    N.noiseKernel_squaredError]
  simp

/-! ## Profile-risk form -/

/- The same additive identity can be read directly on the profile side.  The
   profile hypothesis is carried only by the adapter; the equality itself is
   the exact finite-sample noise-risk identity above. -/
theorem profileRisk_noise_additive
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E d) (hq : Measurable q) (a : E d) :
    profileRisk (N.toProfileKernel κ hprofile) (P.map q)
        (fun z : E d => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
        ENNReal.ofReal N.secondMoment := by
  calc
    profileRisk (N.toProfileKernel κ hprofile) (P.map q)
        (fun z : E d => ENNReal.ofReal (‖z - a‖ ^ 2)) =
        mechanismRisk
          ((N.toProfileKernel κ hprofile).mechanism q hq) P
          (fun z : E d => ENNReal.ofReal (‖z - a‖ ^ 2)) := by
      exact (ProfileKernel.mechanismRisk_eq_profileRisk_map
        (N.toProfileKernel κ hprofile) q hq P
        (fun z : E d => ENNReal.ofReal (‖z - a‖ ^ 2)) (by fun_prop)).symm
    _ = mechanismRisk (N.mechanism q hq) P
          (fun z : E d => ENNReal.ofReal (‖z - a‖ ^ 2)) := by
      rw [N.toProfileKernel_mechanism_eq_mechanism κ hprofile q hq]
    _ = (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
          ENNReal.ofReal N.secondMoment :=
      N.mechanismRisk_noise_additive P q hq a

/- The weighted form is the profile-side consumer of the preceding identity.
   The profile certificate is kept as an argument, while the equality itself
   is purely a centred-noise calculation. -/
theorem profileRisk_noise_quadratic
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (q : Dataset X n → E d) (hq : Measurable q) (a : E d) :
    profileRisk (N.toProfileKernel κ hprofile) (P.map q)
        (quadraticLoss W a) =
      (∫⁻ S, ENNReal.ofReal
        ⟪a - q S, W (a - q S)⟫ ∂P) +
        ENNReal.ofReal (N.weightedSecondMoment W) := by
  calc
    profileRisk (N.toProfileKernel κ hprofile) (P.map q)
        (quadraticLoss W a) =
        mechanismRisk ((N.toProfileKernel κ hprofile).mechanism q hq) P
          (quadraticLoss W a) := by
      exact (ProfileKernel.mechanismRisk_eq_profileRisk_map
        (N.toProfileKernel κ hprofile) q hq P (quadraticLoss W a)
        (measurable_quadraticLoss W a)).symm
    _ = mechanismRisk (N.mechanism q hq) P (quadraticLoss W a) := by
      rw [N.toProfileKernel_mechanism_eq_mechanism κ hprofile q hq]
    _ = (∫⁻ S, ENNReal.ofReal
        ⟪a - q S, W (a - q S)⟫ ∂P) +
        ENNReal.ofReal (N.weightedSecondMoment W) :=
      N.mechanismRisk_noise_quadratic W hW P q hq a

theorem profileRisk_scaled_noise_quadratic
    (N : FiniteDimensionalCenteredNoise d) (c κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      (N.scaledNoise c).noiseKernel x A ≤
        profileFactor κ (dist x y) * (N.scaledNoise c).noiseKernel y A +
          profileDefect κ (dist x y))
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (q : Dataset X n → E d) (hq : Measurable q) (a : E d) :
    profileRisk ((N.scaledNoise c).toProfileKernel κ hprofile) (P.map q)
        (quadraticLoss W a) =
      (∫⁻ S, ENNReal.ofReal
        ⟪a - q S, W (a - q S)⟫ ∂P) +
        ENNReal.ofReal (c ^ 2 * N.weightedSecondMoment W) := by
  calc
    profileRisk ((N.scaledNoise c).toProfileKernel κ hprofile) (P.map q)
        (quadraticLoss W a) =
      (∫⁻ S, ENNReal.ofReal
        ⟪a - q S, W (a - q S)⟫ ∂P) +
        ENNReal.ofReal ((N.scaledNoise c).weightedSecondMoment W) := by
      exact (N.scaledNoise c).profileRisk_noise_quadratic κ hprofile P
        W hW q hq a
    _ = (∫⁻ S, ENNReal.ofReal
        ⟪a - q S, W (a - q S)⟫ ∂P) +
        ENNReal.ofReal (c ^ 2 * N.weightedSecondMoment W) := by
      rw [N.weightedSecondMoment_scaledLaw]

/-! ## Linear images and pulled-back weights -/

/-- The weighted noise energy of a linear image is the original energy for the
pulled-back weight.  This identity keeps rank-deficient linear maps and
singular PSD weights in the finite-dimensional profile interface. -/
theorem mapLinearNoise_weightedSecondMoment
    {e : ℕ} (N : FiniteDimensionalCenteredNoise d)
    (L : E d →L[ℝ] E e) (W : E e →L[ℝ] E e) :
    (N.mapLinearNoise L).weightedSecondMoment W =
      N.weightedSecondMoment (pullbackWeight L W) := by
  unfold FiniteDimensionalCenteredNoise.weightedSecondMoment
    FiniteDimensionalCenteredNoise.mapLinearNoise
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with z
  exact (pullbackWeight_quadratic L W z).symm

/-- A linearly transformed centred profile-noise release has the exact PSD
quadratic risk decomposition, with the noise term expressed in the source
coordinates through the pulled-back weight. -/
theorem mechanismRisk_mapLinearNoise_quadratic
    {e : ℕ} (N : FiniteDimensionalCenteredNoise d)
    (L : E d →L[ℝ] E e) (W : E e →L[ℝ] E e)
    (hW : PositiveSemidefinite W)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E e) (hq : Measurable q) (a : E e) :
    mechanismRisk ((N.mapLinearNoise L).mechanism q hq) P
        (quadraticLoss W a) =
      (∫⁻ S, ENNReal.ofReal
        ⟪a - q S, W (a - q S)⟫ ∂P) +
        ENNReal.ofReal (N.weightedSecondMoment (pullbackWeight L W)) := by
  have h := (N.mapLinearNoise L).mechanismRisk_noise_quadratic
    W hW P q hq a
  rw [mapLinearNoise_weightedSecondMoment] at h
  exact h

/-- The profile-risk form of the transformed and scaled release. -/
theorem profileRisk_mapLinearScaledNoise_quadratic
    {e : ℕ} (N : FiniteDimensionalCenteredNoise d)
    (L : E d →L[ℝ] E e) (c κ : ℝ)
    (hprofile : ∀ x y : E e, ∀ A : Set (E e), MeasurableSet A →
      ((N.mapLinearNoise L).scaledNoise c).noiseKernel x A ≤
        profileFactor κ (dist x y) *
            ((N.mapLinearNoise L).scaledNoise c).noiseKernel y A +
          profileDefect κ (dist x y))
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (W : E e →L[ℝ] E e) (hW : PositiveSemidefinite W)
    (q : Dataset X n → E e) (hq : Measurable q) (a : E e) :
    profileRisk
        (((N.mapLinearNoise L).scaledNoise c).toProfileKernel κ hprofile)
        (P.map q) (quadraticLoss W a) =
      (∫⁻ S, ENNReal.ofReal
        ⟪a - q S, W (a - q S)⟫ ∂P) +
        ENNReal.ofReal
          (c ^ 2 * N.weightedSecondMoment (pullbackWeight L W)) := by
  have h := ((N.mapLinearNoise L).profileRisk_scaled_noise_quadratic
    c κ hprofile P W hW q hq a)
  rw [mapLinearNoise_weightedSecondMoment] at h
  exact h

/- A rank-deficient linear image can be used together with an affine query and
   target.  This form exposes the source-coordinate loss explicitly, which is
   the interface needed when a finite-dimensional release is followed by a
   linear target map. -/
theorem profileRisk_mapLinearNoise_affine_quadratic
    {p e : ℕ} (N : FiniteDimensionalCenteredNoise p)
    (L : E p →L[ℝ] E e) (c : E e) (κ : ℝ)
    (hprofile : ∀ x y : E e, ∀ A : Set (E e), MeasurableSet A →
      (N.mapLinearNoise L).noiseKernel x A ≤
        profileFactor κ (dist x y) *
            (N.mapLinearNoise L).noiseKernel y A +
          profileDefect κ (dist x y))
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (W : E e →L[ℝ] E e) (hW : PositiveSemidefinite W)
    (q : Dataset X n → E p) (hq : Measurable q) (a : E p) :
    profileRisk ((N.mapLinearNoise L).toProfileKernel κ hprofile)
        (P.map (fun S => c + L (q S)))
        (quadraticLoss W (c + L a)) =
      (∫⁻ S, ENNReal.ofReal
        ⟪a - q S, pullbackWeight L W (a - q S)⟫ ∂P) +
        ENNReal.ofReal (N.weightedSecondMoment (pullbackWeight L W)) := by
  have hq' : Measurable (fun S : Dataset X n => c + L (q S)) := by
    fun_prop
  have h := (N.mapLinearNoise L).profileRisk_noise_quadratic
    κ hprofile P W hW (fun S : Dataset X n => c + L (q S)) hq'
    (c + L a)
  have hquad :
      (fun S : Dataset X n => ENNReal.ofReal
        ⟪c + L a - (c + L (q S)), W (c + L a - (c + L (q S)))⟫) =
      (fun S : Dataset X n => ENNReal.ofReal
        ⟪a - q S, pullbackWeight L W (a - q S)⟫) := by
    funext S
    have hdiff : c + L a - (c + L (q S)) = L (a - q S) := by
      rw [map_sub]
      abel
    rw [hdiff, pullbackWeight_quadratic]
  rw [hquad, mapLinearNoise_weightedSecondMoment] at h
  exact h

/- The same consumer in the scaled-noise coordinates used by finite-sample
   releases.  The privacy certificate is still an explicit hypothesis for the
   scaled law; the risk identity itself follows from centering and the finite
   second moment. -/
theorem profileRisk_scaled_noise_additive
    (N : FiniteDimensionalCenteredNoise d) (c κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      (N.scaledNoise c).noiseKernel x A ≤
        profileFactor κ (dist x y) * (N.scaledNoise c).noiseKernel y A +
          profileDefect κ (dist x y))
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E d) (hq : Measurable q) (a : E d) :
    profileRisk ((N.scaledNoise c).toProfileKernel κ hprofile) (P.map q)
        (fun z : E d => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
        ENNReal.ofReal (c ^ 2 * N.secondMoment) := by
  calc
    profileRisk ((N.scaledNoise c).toProfileKernel κ hprofile) (P.map q)
        (fun z : E d => ENNReal.ofReal (‖z - a‖ ^ 2)) =
        (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
          ENNReal.ofReal (N.scaledNoise c).secondMoment := by
      exact (N.scaledNoise c).profileRisk_noise_additive κ hprofile P q hq a
    _ = (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
        ENNReal.ofReal (c ^ 2 * N.secondMoment) := by
      rw [N.scaledNoise_secondMoment]

/-! ## Canonical scalar profile noise on `E 1` -/

/-- The canonical interior truncated-Laplace profile kernel transported to
`E 1` has the exact additive-noise risk decomposition.  The privacy wrapper
and the probability noise representation are identified by the kernel
equality in `ProfileTruncatedLaplaceE1`; no optimality claim is hidden here. -/
theorem truncatedLaplaceProfileKernelE1_profileRisk_additive
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E 1) (hq : Measurable q) (a : E 1) :
    profileRisk (truncatedLaplaceProfileKernelE1 hκ hκlt) (P.map q)
        (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
        ENNReal.ofReal
          (truncatedLaplaceProfileNoise κ
            (truncatedLaplaceProfileRadius κ) hκ
            (truncatedLaplaceProfileRadius_pos hκ hκlt)).secondMoment := by
  let N := truncatedLaplaceProfileNoise κ
    (truncatedLaplaceProfileRadius κ) hκ
    (truncatedLaplaceProfileRadius_pos hκ hκlt)
  have hK : (truncatedLaplaceProfileKernelE1 hκ hκlt).kernel = N.noiseKernel := by
    simpa [N] using truncatedLaplaceProfileKernelE1_kernel_eq_noise hκ hκlt
  calc
    profileRisk (truncatedLaplaceProfileKernelE1 hκ hκlt) (P.map q)
        (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) =
        mechanismRisk
          ((truncatedLaplaceProfileKernelE1 hκ hκlt).mechanism q hq) P
          (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) := by
      exact (ProfileKernel.mechanismRisk_eq_profileRisk_map
        (truncatedLaplaceProfileKernelE1 hκ hκlt) q hq P
        (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) (by fun_prop)).symm
    _ = mechanismRisk (N.mechanism q hq) P
          (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) := by
      unfold mechanismRisk
      apply lintegral_congr
      intro S
      rw [ProfileKernel.mechanism_apply,
        FiniteDimensionalCenteredNoise.mechanism_apply]
      rw [hK]
    _ = (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
          ENNReal.ofReal N.secondMoment :=
      N.mechanismRisk_noise_additive P q hq a

/- The same additive risk identity holds for the smaller interior-radius
   transport.  This is the candidate whose noise moment is exactly the
   scalar profile constant, rather than the larger calibration radius. -/
theorem truncatedLaplaceInteriorProfileKernelE1_profileRisk_additive
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E 1) (hq : Measurable q) (a : E 1) :
    profileRisk (truncatedLaplaceInteriorProfileKernelE1 hκ hκlt) (P.map q)
        (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
        ENNReal.ofReal
          (truncatedLaplaceProfileNoise κ
            (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ
            (by
              have hden : 0 < 2 * (1 - κ) := by linarith
              have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
              have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
                Real.log_pos (by linarith)
              exact div_pos hlog hκ)).secondMoment := by
  let L : ℝ := Real.log (1 + κ / (2 * (1 - κ))) / κ
  have hL : 0 < L := by
    dsimp [L]
    have hden : 0 < 2 * (1 - κ) := by linarith
    have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
    have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
      Real.log_pos (by linarith)
    exact div_pos hlog hκ
  let N := truncatedLaplaceProfileNoise κ L hκ hL
  have hK : (truncatedLaplaceInteriorProfileKernelE1 hκ hκlt).kernel =
      N.noiseKernel := by
    simpa [N, L] using
      truncatedLaplaceInteriorProfileKernelE1_kernel_eq_noise hκ hκlt
  calc
    profileRisk (truncatedLaplaceInteriorProfileKernelE1 hκ hκlt) (P.map q)
        (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) =
        mechanismRisk
          ((truncatedLaplaceInteriorProfileKernelE1 hκ hκlt).mechanism q hq) P
          (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) := by
      exact (ProfileKernel.mechanismRisk_eq_profileRisk_map
        (truncatedLaplaceInteriorProfileKernelE1 hκ hκlt) q hq P
        (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) (by fun_prop)).symm
    _ = mechanismRisk (N.mechanism q hq) P
          (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) := by
      unfold mechanismRisk
      apply lintegral_congr
      intro S
      rw [ProfileKernel.mechanism_apply,
        FiniteDimensionalCenteredNoise.mechanism_apply]
      rw [hK]
    _ = (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
          ENNReal.ofReal N.secondMoment :=
      N.mechanismRisk_noise_additive P q hq a
    _ = (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
        ENNReal.ofReal
          (truncatedLaplaceProfileNoise κ
            (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ
            (by
              have hden : 0 < 2 * (1 - κ) := by linarith
              have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
              have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
                Real.log_pos (by linarith)
              exact div_pos hlog hκ)).secondMoment := by
      rfl

/-- Any centered additive noise has an exact empirical-mean risk, with the
population covariance trace divided by the actual sample size. -/
theorem empiricalMean_noise_squaredRisk
    (N : FiniteDimensionalCenteredNoise d) (c : ℝ)
    (P : Measure X) [IsProbabilityMeasure P]
    (Φ : UnitDiameterStatistic X (E d)) {n : ℕ} (hn : 0 < n) :
    mechanismRisk ((N.scaledNoise c).mechanism (empiricalMean Φ n)
      (empiricalMean_measurable Φ n)) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 2)) =
      ENNReal.ofReal (Matrix.trace (statisticCovarianceMatrix Φ P) / n +
        c ^ 2 * N.secondMoment) := by
  rw [FiniteDimensionalCenteredNoise.mechanismRisk_noise_additive]
  have hsample : (∫ S, ‖empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P‖ ^ 2 ∂iidLaw P n) =
      Matrix.trace (statisticCovarianceMatrix Φ P) / n := by
    rw [← secondMoment_trace _ (empiricalNoise_memLp Φ n 2), empiricalNoise_secondMoment_eq Φ hn]
    simp [map_smul, Matrix.trace_smul, statisticCovarianceMatrix, div_eq_mul_inv, mul_comm]
  have hi : Integrable (fun S => ‖empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P‖ ^ 2)
      (iidLaw P n) := (empiricalNoise_memLp Φ n 2).integrable_norm_pow'
  have he : (∫⁻ S, ENNReal.ofReal (‖(∫ x, Φ.toFun x ∂P) - empiricalMean Φ n S‖ ^ 2)
      ∂iidLaw P n) = ENNReal.ofReal (Matrix.trace (statisticCovarianceMatrix Φ P) / n) := by
    simp_rw [norm_sub_rev (∫ x, Φ.toFun x ∂P)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), hsample]
  rw [he, FiniteDimensionalCenteredNoise.scaledNoise_secondMoment, ← ENNReal.ofReal_add]
  · rw [← hsample]
    exact integral_nonneg (fun _ => sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) N.secondMoment_nonneg

/-- Exact bias, sampling variance and noise energy for an affine readout of
an actual empirical mean with independent centered noise. -/
theorem empiricalMean_affine_noise_squaredRisk
    (N : FiniteDimensionalCenteredNoise d) (r c : ℝ)
    (P : Measure X) [IsProbabilityMeasure P]
    (Φ : UnitDiameterStatistic X (E d)) {n : ℕ} (hn : 0 < n)
    (center a : E d) :
    mechanismRisk ((N.scaledNoise r).mechanism (empiricalMean Φ n)
      (empiricalMean_measurable Φ n)) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖center + c • z - a‖ ^ 2)) =
      ENNReal.ofReal (c ^ 2 * Matrix.trace (statisticCovarianceMatrix Φ P) / n +
        (c * r) ^ 2 * N.secondMoment +
        ‖a - center - c • (∫ x, Φ.toFun x ∂P)‖ ^ 2) := by
  let b := ∫ x, Φ.toFun x ∂P
  have hq2 : MemLp (empiricalMean Φ n) 2 (iidLaw P n) := by
    have h := (empiricalNoise_memLp (P := P) Φ n 2).add (memLp_const b)
    simpa only [Pi.add_def, b, sub_add_cancel] using h
  have hmean : (∫ S, empiricalMean Φ n S ∂iidLaw P n) = b := by
    have h := empiricalNoise_integral (P := P) Φ hn
    rw [integral_sub (hq2.integrable (by norm_num)) (integrable_const _)] at h
    simpa only [integral_const, probReal_univ, one_smul, sub_eq_zero] using h
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E d)) := by
    refine ⟨by simp, ?_⟩
    intro x
    exact real_inner_self_nonneg
  have hid : operatorMatrix d (ContinuousLinearMap.id ℝ (E d)) = 1 := by
    change LinearMap.toMatrix _ _ LinearMap.id = _
    exact LinearMap.toMatrix_id _
  have hnoise : (N.scaledNoise r).weightedSecondMoment (ContinuousLinearMap.id ℝ (E d)) =
      r ^ 2 * N.secondMoment := by
    rw [weightedSecondMoment_scaledLaw]
    congr 1
    simp [weightedSecondMoment, secondMoment]
  have h := (N.scaledNoise r).mechanismRisk_affine_noise_quadratic_of_mean
    (ContinuousLinearMap.id ℝ (E d)) hW (iidLaw P n) (empiricalMean Φ n)
      (empiricalMean_measurable Φ n) hq2 b hmean 1 c center a
  simp only [one_smul, mul_one, hid, Matrix.one_mul, hnoise,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, quadraticLoss] at h
  rw [empiricalNoise_secondMoment_eq Φ hn] at h
  simpa only [map_smul, Matrix.trace_smul, statisticCovarianceMatrix,
    b, smul_eq_mul, div_eq_mul_inv, mul_pow, mul_assoc, mul_left_comm, mul_comm] using h

/-- The fourth error moment of an actual noisy empirical mean is uniform in
its population law. The noise fourth moment remains extended-valued. -/
theorem empiricalMean_noise_fourthRisk_le
    (N : FiniteDimensionalCenteredNoise d) (c : ℝ)
    (P : Measure X) [IsProbabilityMeasure P]
    (Φ : UnitDiameterStatistic X (E d)) {n : ℕ} (hn : 0 < n) :
    mechanismRisk ((N.scaledNoise c).mechanism (empiricalMean Φ n)
      (empiricalMean_measurable Φ n)) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 4)) ≤
      8 * (ENNReal.ofReal (3 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹ ^ 2) +
        ENNReal.ofReal (c ^ 4) * N.fourthMoment) := by
  rw [mechanismRisk_eq_lintegral_bind _ _ _ _ _ (by fun_prop)]
  let Q : ProbabilityMeasure (E d) := ⟨(iidLaw P n).map (empiricalMean Φ n),
    (Measure.isProbabilityMeasure_map_iff (empiricalMean_measurable Φ n).aemeasurable).mpr inferInstance⟩
  have hsample : (∫⁻ z, ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 4)
      ∂(Q : Measure (E d))) ≤
      ENNReal.ofReal (3 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹ ^ 2) := by
    change (∫⁻ z, ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 4)
      ∂(iidLaw P n).map (empiricalMean Φ n)) ≤ _
    rw [lintegral_map (by fun_prop) (empiricalMean_measurable Φ n)]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (empiricalNoise_memLp (P := P) Φ n 4).integrable_norm_pow'
      (Filter.Eventually.of_forall (fun _ => by positivity))]
    exact ENNReal.ofReal_le_ofReal (empiricalNoise_second_fourth_moments Φ hn).2
  have h := (N.scaledNoise c).bind_noiseKernel_sub_fourthMoment_le Q
    (∫ x, Φ.toFun x ∂P) _ hsample
  have he : (N.scaledNoise c).fourthMoment =
      ENNReal.ofReal (c ^ 4) * N.fourthMoment := N.scaledLaw_lintegral_norm_four c
  rw [he] at h
  exact h

end FiniteDimensionalCenteredNoise

end FormalDP
