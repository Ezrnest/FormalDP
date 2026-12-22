import FormalDP.Statistics.Models.StratifiedBinary
import FormalDP.PrivateStatistics.Risk.CoordinateProfile
import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits

/-!
# The original joint stratified binary release

`eq:stratified-binary-release`: fixed-design signed counts, independent
canonical scalar noise, and coordinatewise projection. Privacy covers the
entire record, including its stratum. The canonical law is chosen before the
unknown parameter, sample size, privacy budget, and loss weights.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
namespace FormalDP

def dpStratifiedScalarProfile (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ScalarSymmetricAtomlessAdditiveProfile κ :=
  (exists_scalarProfileMoment_attaining_additive_eq_optimalLaw hκ hκ1).choose

theorem dpStratifiedScalarProfile_law (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (dpStratifiedScalarProfile κ hκ hκ1).noise = scalarProfileOptimalLaw κ :=
  (exists_scalarProfileMoment_attaining_additive_eq_optimalLaw hκ hκ1).choose_spec.1

theorem dpStratifiedScalarProfile_moment (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (dpStratifiedScalarProfile κ hκ hκ1).noiseSecondMoment =
      ENNReal.ofReal (scalarProfileMoment κ) :=
  (exists_scalarProfileMoment_attaining_additive_eq_optimalLaw hκ hκ1).choose_spec.2

def dpStratifiedProfile (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (m : ℕ) :
    CenteredAdditiveProfile κ (CoordinateL1 m) :=
  scalarCoordinateProductProfile (dpStratifiedScalarProfile κ hκ hκ1)
    (by rw [dpStratifiedScalarProfile_moment]; exact ENNReal.ofReal_ne_top) hκ hκ1 m

theorem dpStratifiedProfile_law (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (m : ℕ) :
    ((dpStratifiedProfile κ hκ hκ1 m).noise : Measure (CoordinateL1 m)) =
      (Measure.pi (fun _ : Fin m => scalarProfileOptimalLaw κ)).map (WithLp.toLp 1) := by
  simp [dpStratifiedProfile, dpStratifiedScalarProfile_law]

private theorem canonicalScalar_affine_secondMoment (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (a c : ℝ) :
    (∫⁻ z, ENNReal.ofReal ((a + c*z)^2) ∂scalarProfileOptimalLaw κ) =
      ENNReal.ofReal (a^2 + c^2 * scalarProfileMoment κ) := by
  let A := dpStratifiedScalarProfile κ hκ hκ1
  have hm : A.noiseSecondMoment = ENNReal.ofReal (scalarProfileMoment κ) :=
    dpStratifiedScalarProfile_moment κ hκ hκ1
  have h2 := A.noise_memLp_two (by rw [hm]; exact ENNReal.ofReal_ne_top)
  have hsq : Integrable (fun z : ℝ => z^2) A.noise := by
    simpa only [Real.norm_eq_abs, sq_abs] using h2.integrable_norm_pow'
  have h1 := h2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hreal : (∫ z, z^2 ∂A.noise) = scalarProfileMoment κ := by
    unfold ScalarSymmetricAtomlessAdditiveProfile.noiseSecondMoment at hm
    rw [← ofReal_integral_eq_lintegral_ofReal hsq
      (Filter.Eventually.of_forall (fun z => sq_nonneg z))] at hm
    have ht := congrArg ENNReal.toReal hm
    simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun z => sq_nonneg z)),
      ENNReal.toReal_ofReal (scalarProfileMoment_nonneg hκ hκ1)] using ht
  have haff : Integrable (fun z : ℝ => (a+c*z)^2) A.noise := by
    have ht : MemLp (fun z : ℝ => a+c*z) 2 A.noise := (memLp_const a).add (h2.const_mul c)
    simpa only [Real.norm_eq_abs, sq_abs] using ht.integrable_norm_pow'
  rw [← dpStratifiedScalarProfile_law κ hκ hκ1]
  change (∫⁻ z, ENNReal.ofReal ((a+c*z)^2) ∂A.noise) = _
  rw [← ofReal_integral_eq_lintegral_ofReal haff
    (Filter.Eventually.of_forall (fun z => sq_nonneg (a+c*z)))]
  congr 1
  have he : (fun z : ℝ => (a+c*z)^2) = fun z => a^2 + (2*a*c)*z + c^2*z^2 := by
    funext z
    ring
  rw [he, integral_add (f := fun z => a^2+(2*a*c)*z) (g := fun z => c^2*z^2)
      ((integrable_const (μ := A.noise) (a^2)).add (h1.const_mul (2*a*c))) (hsq.const_mul (c^2)),
    integral_add (f := fun _ => a^2) (g := fun z => (2*a*c)*z)
      (integrable_const _) (h1.const_mul (2*a*c)), integral_const_mul,
    integral_const_mul, A.noise_centered, hreal]
  simp

private theorem canonicalProduct_coordinate_secondMoment (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {m : ℕ} (i : Fin m) (a c : ℝ) :
    (∫⁻ z : Fin m → ℝ, ENNReal.ofReal ((a+c*z i)^2)
      ∂Measure.pi (fun _ : Fin m => scalarProfileOptimalLaw κ)) =
        ENNReal.ofReal (a^2+c^2*scalarProfileMoment κ) := by
  letI : IsProbabilityMeasure (scalarProfileOptimalLaw κ) := by
    rw [← dpStratifiedScalarProfile_law κ hκ hκ1]
    exact (dpStratifiedScalarProfile κ hκ hκ1).probability
  have he := lintegral_map
    (μ := Measure.pi (fun _ : Fin m => scalarProfileOptimalLaw κ))
    (g := fun z : Fin m → ℝ => z i) (f := fun z : ℝ => ENNReal.ofReal ((a+c*z)^2))
    (by fun_prop) (by fun_prop)
  rw [(measurePreserving_eval (fun _ : Fin m => scalarProfileOptimalLaw κ) i).map_eq] at he
  exact he.symm.trans (canonicalScalar_affine_secondMoment κ hκ hκ1 a c)

private theorem canonicalProduct_coordinate_mean (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {m : ℕ} (i : Fin m) (a c : ℝ) :
    (∫ z : Fin m → ℝ, a+c*z i ∂Measure.pi (fun _ : Fin m => scalarProfileOptimalLaw κ)) = a := by
  let A := dpStratifiedScalarProfile κ hκ hκ1
  have hm : A.noiseSecondMoment = ENNReal.ofReal (scalarProfileMoment κ) :=
    dpStratifiedScalarProfile_moment κ hκ hκ1
  have h2 := A.noise_memLp_two (by rw [hm]; exact ENNReal.ofReal_ne_top)
  rw [← dpStratifiedScalarProfile_law κ hκ hκ1]
  change (∫ z : Fin m → ℝ, a+c*z i ∂Measure.pi (fun _ : Fin m => A.noise)) = a
  have hi := (h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => A.noise) i)).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  change Integrable (fun z : Fin m → ℝ => z i) _ at hi
  have hz : (∫ z : Fin m → ℝ, z i ∂Measure.pi (fun _ : Fin m => A.noise)) = 0 := by
    have he := integral_map (μ := Measure.pi (fun _ : Fin m => A.noise))
      (φ := fun z : Fin m → ℝ => z i) (f := fun z : ℝ => z)
      (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Fin m => A.noise) i).map_eq] at he
    exact he.symm.trans A.noise_centered
  rw [integral_add (f := fun _ : Fin m → ℝ => a) (g := fun z : Fin m → ℝ => c*z i)
    (integrable_const a) (hi.const_mul c), integral_const_mul, hz]
  simp

namespace StratifiedBinaryDesign
variable {m : ℕ} (D : StratifiedBinaryDesign m)

def rawReadout (n : ℕ) (η : ℝ) (z : CoordinateL1 m) : E m :=
  WithLp.toLp 2 (fun _ => (1/2 : ℝ)) +
    ((n : ℝ) * η)⁻¹ • (weightedL1CoordinateEquiv D.weight D.positive).symm z

theorem rawReadout_measurable (n : ℕ) (η : ℝ) : Measurable (D.rawReadout n η) := by
  unfold rawReadout
  fun_prop

theorem rawReadout_query_add {n : ℕ} {η : ℝ} (hn : n ≠ 0) (hη : η ≠ 0)
    (S : Dataset (StratifiedBinaryRecord m) n) (z : CoordinateL1 m) (i : Fin m) :
    D.rawReadout n η (D.profileQuery η n S + z) i =
      1/2 + D.signedMean n S i + z i / ((n : ℝ) * η * D.weight i) := by
  have he := congrArg (fun v : E m => v i) (D.signedMean_profileQuery η n S hn hη)
  simp only [PiLp.smul_apply, smul_eq_mul, weightedL1CoordinateEquiv_symm_apply] at he
  change 1/2 + ((n : ℝ) * η)⁻¹ * ((D.profileQuery η n S i + z i) / D.weight i) = _
  rw [add_div, mul_add, he]
  ring

/-- Projection onto the full closed parameter cube. -/
def project (z : E m) : E m := WithLp.toLp 2 (fun i => max 0 (min 1 (z i)))

theorem project_measurable : Measurable (project (m := m)) := by
  unfold project
  fun_prop

theorem project_mem (z : E m) (i : Fin m) : project z i ∈ Set.Icc (0 : ℝ) 1 := by
  change max 0 (min 1 (z i)) ∈ Set.Icc (0 : ℝ) 1
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- At a zero calibration or empty sample, the fixed half-vector is released. -/
def rawMechanism (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (ε δ : ℝ) (n : ℕ) :
    Mechanism (StratifiedBinaryRecord m) (E m) n :=
  if n = 0 ∨ dpCalibratedEta κ ε δ = 0 then
    Mechanism.deterministic (fun _ => WithLp.toLp 2 (fun _ => (1/2 : ℝ))) measurable_const
  else
    ((dpStratifiedProfile κ hκ hκ1 m).kernel.mechanism
      (D.profileQuery (dpCalibratedEta κ ε δ) n) (D.profileQuery_measurable _ n)).postprocess
        (D.rawReadout n (dpCalibratedEta κ ε δ)) (D.rawReadout_measurable _ _)

def mechanism (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (ε δ : ℝ) (n : ℕ) :
    Mechanism (StratifiedBinaryRecord m) (E m) n :=
  (D.rawMechanism κ hκ hκ1 ε δ n).postprocess project project_measurable

theorem rawMechanism_isApproxDP (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (n : ℕ) :
    IsApproxDP (D.rawMechanism κ hκ hκ1 ε δ n) ε δ := by
  unfold rawMechanism
  split_ifs
  · exact isApproxDP_constant _ ε δ hε hδ
  · apply IsApproxDP.postprocess
    exact isApproxDP_of_profileKernel_of_calibration _ _ _ hκ hκ1 hε hδ
      (fun S T hST => D.profileQuery_adjacent_dist_le
        (dpCalibratedEta_nonneg hκ hε hδ hκ1) S T hST)

theorem mechanism_isApproxDP (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (n : ℕ) :
    IsApproxDP (D.mechanism κ hκ hκ1 ε δ n) ε δ :=
  IsApproxDP.postprocess _ (D.rawMechanism_isApproxDP κ hκ hκ1 hε hδ n) _ _

/-- Equality of the whole output law with the specified independent-noise release. -/
theorem rawMechanism_law (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (ε δ : ℝ)
    {n : ℕ} (hn : n ≠ 0) (hη : dpCalibratedEta κ ε δ ≠ 0)
    (S : Dataset (StratifiedBinaryRecord m) n) :
    (D.rawMechanism κ hκ hκ1 ε δ n).kernel S =
      (Measure.pi (fun _ : Fin m => scalarProfileOptimalLaw κ)).map
        (fun z => WithLp.toLp 2 (fun i => 1/2 + D.signedMean n S i +
          z i / ((n : ℝ) * dpCalibratedEta κ ε δ * D.weight i))) := by
  simp only [rawMechanism, hn, hη, or_self, ↓reduceIte, Mechanism.postprocess_apply,
    ProfileKernel.mechanism_apply, CenteredAdditiveProfile.additive, dpStratifiedProfile_law]
  rw [Measure.map_map (D.rawReadout_measurable _ _) (by fun_prop),
    Measure.map_map ((D.rawReadout_measurable _ _).comp (by fun_prop)) (by fun_prop)]
  congr 1
  funext z
  ext i
  exact D.rawReadout_query_add hn hη S (WithLp.toLp 1 z) i

theorem mechanism_law (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (ε δ : ℝ)
    {n : ℕ} (hn : n ≠ 0) (hη : dpCalibratedEta κ ε δ ≠ 0)
    (S : Dataset (StratifiedBinaryRecord m) n) :
    (D.mechanism κ hκ hκ1 ε δ n).kernel S =
      (Measure.pi (fun _ : Fin m => scalarProfileOptimalLaw κ)).map
        (fun z => project (WithLp.toLp 2 (fun i => 1/2 + D.signedMean n S i +
          z i / ((n : ℝ) * dpCalibratedEta κ ε δ * D.weight i)))) := by
  rw [mechanism, Mechanism.postprocess_apply, D.rawMechanism_law κ hκ hκ1 ε δ hn hη,
    Measure.map_map project_measurable (by fun_prop)]
  rfl

/-- Unbiasedness is for the original unprojected estimator under its actual sample/noise law. -/
theorem rawMechanism_mean (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (ε δ : ℝ)
    {n : ℕ} (hn : 0 < n) (hη : dpCalibratedEta κ ε δ ≠ 0)
    (θ : StratifiedBinaryParameter m) (i : Fin m) :
    (∫ S, ∫ z, z i ∂(D.rawMechanism κ hκ hκ1 ε δ n).kernel S ∂iidLaw (D.law θ) n) =
      (θ i).val := by
  have hi (S : Dataset (StratifiedBinaryRecord m) n) :
      (∫ z, z i ∂(D.rawMechanism κ hκ hκ1 ε δ n).kernel S) =
        1/2 + D.signedMean n S i := by
    have hread : Measurable (fun z : Fin m → ℝ => WithLp.toLp 2 (fun j =>
        1/2 + D.signedMean n S j + z j / ((n : ℝ) * dpCalibratedEta κ ε δ * D.weight j))) := by
      fun_prop
    rw [D.rawMechanism_law κ hκ hκ1 ε δ (Nat.ne_of_gt hn) hη,
      integral_map hread.aemeasurable
        (show Measurable (fun z : E m => z i) by fun_prop).aestronglyMeasurable]
    change (∫ z : Fin m → ℝ, 1/2 + D.signedMean n S i +
      z i / ((n : ℝ) * dpCalibratedEta κ ε δ * D.weight i)
      ∂Measure.pi (fun _ : Fin m => scalarProfileOptimalLaw κ)) = _
    simpa only [div_eq_mul_inv, mul_comm] using canonicalProduct_coordinate_mean κ hκ hκ1 i
      (1/2 + D.signedMean n S i) (((n : ℝ) * dpCalibratedEta κ ε δ * D.weight i)⁻¹)
  simp_rw [hi]
  rw [integral_add (integrable_const _) ((D.sample_memLp θ n _ 1).integrable le_rfl),
    D.signedMean_mean θ hn i]
  simp

theorem rawMechanism_coordinate_squaredRisk (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (ε δ : ℝ) {n : ℕ} (hn : 0 < n) (hη : dpCalibratedEta κ ε δ ≠ 0)
    (θ : StratifiedBinaryParameter m) (i : Fin m) :
    mechanismRisk (D.rawMechanism κ hκ hκ1 ε δ n) (iidLaw (D.law θ) n)
        (fun z => ENNReal.ofReal ((z i - (θ i).val)^2)) =
      ENNReal.ofReal ((1 / (4 * D.weight i) - ((θ i).val - 1/2)^2) / n +
        scalarProfileMoment κ / ((n : ℝ)^2 * (dpCalibratedEta κ ε δ)^2 * (D.weight i)^2)) := by
  unfold mechanismRisk
  simp_rw [D.rawMechanism_law κ hκ hκ1 ε δ (Nat.ne_of_gt hn) hη]
  have hi (S : Dataset (StratifiedBinaryRecord m) n) :
      (∫⁻ z, ENNReal.ofReal ((z i - (θ i).val)^2)
        ∂(Measure.pi (fun _ : Fin m => scalarProfileOptimalLaw κ)).map
          (fun z => WithLp.toLp 2 (fun j => 1/2 + D.signedMean n S j +
            z j / ((n : ℝ) * dpCalibratedEta κ ε δ * D.weight j)))) =
      ENNReal.ofReal ((D.signedMean n S i - ((θ i).val - 1/2))^2 +
        scalarProfileMoment κ / ((n : ℝ)^2 * (dpCalibratedEta κ ε δ)^2 * (D.weight i)^2)) := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    have he (z : Fin m → ℝ) :
        (1/2 + D.signedMean n S i + z i / ((n : ℝ) * dpCalibratedEta κ ε δ * D.weight i) -
          (θ i).val)^2 =
        ((D.signedMean n S i - ((θ i).val-1/2)) +
          ((n : ℝ) * dpCalibratedEta κ ε δ * D.weight i)⁻¹*z i)^2 := by ring
    change (∫⁻ z : Fin m → ℝ, ENNReal.ofReal
      ((1/2 + D.signedMean n S i + z i / ((n : ℝ) * dpCalibratedEta κ ε δ * D.weight i) -
        (θ i).val)^2) ∂Measure.pi (fun _ : Fin m => scalarProfileOptimalLaw κ)) = _
    simp_rw [he]
    rw [canonicalProduct_coordinate_secondMoment κ hκ hκ1]
    congr 1
    ring
  simp_rw [hi]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((D.sample_memLp θ n _ 1).integrable le_rfl)
    (Filter.Eventually.of_forall (fun S => add_nonneg (sq_nonneg _)
      (div_nonneg (scalarProfileMoment_nonneg hκ hκ1) (by positivity))))]
  rw [integral_add ((D.sample_memLp θ n _ 1).integrable le_rfl) (integrable_const _),
    D.signedMean_squaredError θ hn i]
  simp

/-- Diagonal weighted error in the original event-rate coordinates. -/
def loss (w : Fin m → ℝ) (θ : StratifiedBinaryParameter m) (z : E m) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ i, w i * (z i - (θ i).val)^2)

theorem loss_measurable (w : Fin m → ℝ) (θ : StratifiedBinaryParameter m) :
    Measurable (loss w θ) := by
  unfold loss
  fun_prop

theorem loss_eq_sum (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (θ : StratifiedBinaryParameter m) (z : E m) :
    loss w θ z = ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal ((z i - (θ i).val)^2) := by
  unfold loss
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))]
  exact Finset.sum_congr rfl (fun i _ => ENNReal.ofReal_mul (hw i))

private theorem loss_risk_eq_sum {n : ℕ}
    (M : Mechanism (StratifiedBinaryRecord m) (E m) n)
    (P : Measure (Dataset (StratifiedBinaryRecord m) n))
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (θ : StratifiedBinaryParameter m) :
    mechanismRisk M P (loss w θ) = ∑ i, ENNReal.ofReal (w i) *
      mechanismRisk M P (fun z => ENNReal.ofReal ((z i - (θ i).val)^2)) := by
  unfold mechanismRisk
  simp_rw [loss_eq_sum w hw θ]
  have hi (S : Dataset (StratifiedBinaryRecord m) n) :
      (∫⁻ z, ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal ((z i - (θ i).val)^2) ∂M.kernel S) =
        ∑ i, ∫⁻ z, ENNReal.ofReal (w i) * ENNReal.ofReal ((z i - (θ i).val)^2) ∂M.kernel S :=
    lintegral_finsetSum _ (fun _ _ => by fun_prop)
  simp_rw [hi]
  rw [lintegral_finsetSum _ (fun i _ =>
    (by fun_prop : Measurable (fun z : E m =>
      ENNReal.ofReal (w i) * ENNReal.ofReal ((z i - (θ i).val)^2))).lintegral_kernel)]
  apply Finset.sum_congr rfl
  intro i _
  exact mechanismRisk_const_mul M P _ (by fun_prop) _

/-- Exact finite-sample risk of the same unprojected release, on the full cube. -/
theorem rawMechanism_risk (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (ε δ : ℝ) {n : ℕ} (hn : 0 < n) (hη : dpCalibratedEta κ ε δ ≠ 0)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (θ : StratifiedBinaryParameter m) :
    mechanismRisk (D.rawMechanism κ hκ hκ1 ε δ n) (iidLaw (D.law θ) n) (loss w θ) =
      ENNReal.ofReal ((∑ i, w i * (1 / (4 * D.weight i) - ((θ i).val - 1/2)^2)) / n +
        scalarProfileMoment κ / ((n : ℝ)^2 * (dpCalibratedEta κ ε δ)^2) *
          ∑ i, w i / (D.weight i)^2) := by
  rw [loss_risk_eq_sum _ _ w hw θ]
  simp_rw [D.rawMechanism_coordinate_squaredRisk κ hκ hκ1 ε δ hn hη θ]
  have hv (i : Fin m) : 0 ≤ 1 / (4 * D.weight i) - ((θ i).val-1/2)^2 := by
    rw [← D.signedRecord_variance θ i]
    exact variance_nonneg _ _
  simp_rw [← ENNReal.ofReal_mul (hw _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i)
    (add_nonneg (div_nonneg (hv i) (by positivity))
      (div_nonneg (scalarProfileMoment_nonneg hκ hκ1) (by positivity))))]
  congr 1
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem project_loss_le (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (θ : StratifiedBinaryParameter m) (z : E m) : loss w θ (project z) ≤ loss w θ z := by
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hmin : |min 1 (z i) - (θ i).val| ≤ |z i - (θ i).val| := by
    simpa [min_eq_right (θ i).property.2] using
      abs_min_sub_min_le_max (1 : ℝ) (z i) 1 (θ i).val
  have hmax : |max 0 (min 1 (z i)) - (θ i).val| ≤ |min 1 (z i) - (θ i).val| := by
    simpa [max_eq_right (θ i).property.1] using
      abs_max_sub_max_le_max (0 : ℝ) (min 1 (z i)) 0 (θ i).val
  exact (sq_le_sq).mpr (hmax.trans hmin)

theorem mechanism_risk_le_raw (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (ε δ : ℝ) (n : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (θ : StratifiedBinaryParameter m) :
    mechanismRisk (D.mechanism κ hκ hκ1 ε δ n) (iidLaw (D.law θ) n) (loss w θ) ≤
      mechanismRisk (D.rawMechanism κ hκ hκ1 ε δ n) (iidLaw (D.law θ) n) (loss w θ) := by
  rw [mechanism, mechanismRisk_postprocess _ _ _ _ _ (loss_measurable w θ)]
  unfold mechanismRisk
  exact lintegral_mono (fun S => lintegral_mono (fun z => project_loss_le w hw θ z))

theorem rawMechanism_risk_le (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (ε δ : ℝ) {n : ℕ} (hn : 0 < n) (hη : dpCalibratedEta κ ε δ ≠ 0)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (θ : StratifiedBinaryParameter m) :
    mechanismRisk (D.rawMechanism κ hκ hκ1 ε δ n) (iidLaw (D.law θ) n) (loss w θ) ≤
      ENNReal.ofReal ((∑ i, w i / (4 * D.weight i)) / n +
        scalarProfileMoment κ / ((n : ℝ)^2 * (dpCalibratedEta κ ε δ)^2) *
          ∑ i, w i / (D.weight i)^2) := by
  rw [D.rawMechanism_risk κ hκ hκ1 ε δ hn hη w hw θ]
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  have hi := mul_le_mul_of_nonneg_left (sub_le_self
    (1 / (4 * D.weight i)) (sq_nonneg ((θ i).val-1/2))) (hw i)
  simpa only [mul_one_div] using hi

theorem mechanism_risk_le (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (ε δ : ℝ) {n : ℕ} (hn : 0 < n) (hη : dpCalibratedEta κ ε δ ≠ 0)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (θ : StratifiedBinaryParameter m) :
    mechanismRisk (D.mechanism κ hκ hκ1 ε δ n) (iidLaw (D.law θ) n) (loss w θ) ≤
      ENNReal.ofReal ((∑ i, w i / (4 * D.weight i)) / n +
        scalarProfileMoment κ / ((n : ℝ)^2 * (dpCalibratedEta κ ε δ)^2) *
          ∑ i, w i / (D.weight i)^2) :=
  (D.mechanism_risk_le_raw κ hκ hκ1 ε δ n w hw θ).trans
    (D.rawMechanism_risk_le κ hκ hκ1 ε δ hn hη w hw θ)

/-- The finite-sample maximum is attained at the same balanced parameter for every budget. -/
theorem rawMechanism_maxRisk (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (ε δ : ℝ) {n : ℕ} (hn : 0 < n) (hη : dpCalibratedEta κ ε δ ≠ 0)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (⨆ θ : StratifiedBinaryParameter m,
      mechanismRisk (D.rawMechanism κ hκ hκ1 ε δ n) (iidLaw (D.law θ) n) (loss w θ)) =
      ENNReal.ofReal ((∑ i, w i / (4 * D.weight i)) / n +
        scalarProfileMoment κ / ((n : ℝ)^2 * (dpCalibratedEta κ ε δ)^2) *
          ∑ i, w i / (D.weight i)^2) := by
  apply le_antisymm
  · exact iSup_le (fun θ => D.rawMechanism_risk_le κ hκ hκ1 ε δ hn hη w hw θ)
  · have he := D.rawMechanism_risk κ hκ hκ1 ε δ hn hη w hw (stratifiedBinaryCenter m)
    simp only [stratifiedBinaryCenter, sub_self, zero_pow (by decide : 2 ≠ 0),
      sub_zero, mul_one_div] at he
    rw [← he]
    exact le_iSup (fun θ : StratifiedBinaryParameter m =>
      mechanismRisk (D.rawMechanism κ hκ hκ1 ε δ n) (iidLaw (D.law θ) n) (loss w θ))
      (stratifiedBinaryCenter m)

/-- The two coefficients have different rare-stratum dependence. -/
def samplingConstant (w : Fin m → ℝ) : ℝ := ∑ i, w i / (4 * D.weight i)

def noiseCoefficient (w : Fin m → ℝ) : ℝ := ∑ i, w i / (D.weight i)^2

/-- The original all-regime constant, including the true infinite endpoint. -/
def efficiencyConstant (κ : ℝ) (lam : ℝ≥0∞) (w : Fin m → ℝ) : ℝ :=
  dpLimitSamplingShare lam * D.samplingConstant w +
    (1 - dpLimitSamplingShare lam) * (scalarProfileMoment κ * D.noiseCoefficient w)

theorem efficiencyConstant_finite (κ lam : ℝ) (hlam : 0 ≤ lam) (w : Fin m → ℝ) :
    D.efficiencyConstant κ (ENNReal.ofReal lam) w =
      (lam * D.samplingConstant w + scalarProfileMoment κ * D.noiseCoefficient w) / (1+lam) := by
  simp only [efficiencyConstant, dpLimitSamplingShare, ENNReal.ofReal_ne_top, ↓reduceIte,
    ENNReal.toReal_ofReal hlam]
  field_simp
  ring

theorem efficiencyConstant_infinite (κ : ℝ) (w : Fin m → ℝ) :
    D.efficiencyConstant κ ∞ w = D.samplingConstant w := by
  simp [efficiencyConstant, dpLimitSamplingShare]

theorem efficiencyConstant_zero (κ : ℝ) (w : Fin m → ℝ) :
    D.efficiencyConstant κ 0 w = scalarProfileMoment κ * D.noiseCoefficient w := by
  simp [efficiencyConstant, dpLimitSamplingShare]

theorem rawMechanism_normalizedMaxRisk (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (ε δ : ℝ) {n : ℕ} (hn : 0 < n) (hη : dpCalibratedEta κ ε δ ≠ 0)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹) *
      (⨆ θ : StratifiedBinaryParameter m,
        mechanismRisk (D.rawMechanism κ hκ hκ1 ε δ n) (iidLaw (D.law θ) n) (loss w θ)) =
      ENNReal.ofReal (dpSamplingShare n ε δ * D.samplingConstant w +
        (((n : ℝ) * dpCalibratedEta κ ε δ * Real.sqrt (dpSigmaSq n ε δ))⁻¹)^2 *
          (scalarProfileMoment κ * D.noiseCoefficient w)) := by
  have hs : 0 ≤ dpSigmaSq n ε δ := by unfold dpSigmaSq; positivity
  rw [D.rawMechanism_maxRisk κ hκ hκ1 ε δ hn hη w hw,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hs)]
  congr 1
  simp only [samplingConstant, noiseCoefficient, dpSamplingShare, mul_inv_rev, mul_pow,
    inv_pow, Real.sq_sqrt hs]
  ring

/-- A single original release attains the all-regime raw worst-case risk limit;
the supremum remains inside every sample-size risk. -/
theorem rawMechanism_normalizedMaxRisk_tendsto
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ε δ : ℕ → ℝ) (lam : ℝ≥0∞) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ θ : StratifiedBinaryParameter m, mechanismRisk
        (D.rawMechanism κ hκ hκ1 (ε n) (δ n) n) (iidLaw (D.law θ) n) (loss w θ)))
      atTop (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ lam w))) := by
  obtain ⟨hu, hv⟩ := dpCalibratedRiskWeights_tendsto ε δ lam hκ hκ1 hε hδ hγ0 hτ hshare hlam
  have ht := (hu.mul_const (D.samplingConstant w)).add
    (hv.mul_const (scalarProfileMoment κ * D.noiseCoefficient w))
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    dpCalibratedScale_eventually_pos ε δ hκ hκ1 hε hδ hγ0 hτ hshare] with n hn hs
  have hη : dpCalibratedEta κ (ε n) (δ n) ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hs.ne').1).2
  exact (D.rawMechanism_normalizedMaxRisk κ hκ hκ1 (ε n) (δ n) hn hη w hw).symm

/-- The same projected mechanism has the required global upper bound for
every finite regime and the sampling endpoint, with finite zero-budget prefixes. -/
theorem mechanism_normalizedMaxRisk_limsup_le
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ε δ : ℕ → ℝ) (lam : ℝ≥0∞) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ θ : StratifiedBinaryParameter m, mechanismRisk
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (iidLaw (D.law θ) n) (loss w θ))) atTop ≤
      ENNReal.ofReal (D.efficiencyConstant κ lam w) := by
  rw [← (D.rawMechanism_normalizedMaxRisk_tendsto κ hκ hκ1 w hw ε δ lam
    hε hδ hγ0 hτ hshare hlam).limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  exact Filter.Eventually.of_forall fun n => mul_le_mul_right
    (iSup_mono fun θ => D.mechanism_risk_le_raw κ hκ hκ1 (ε n) (δ n) n w hw θ) _

end StratifiedBinaryDesign
end FormalDP
