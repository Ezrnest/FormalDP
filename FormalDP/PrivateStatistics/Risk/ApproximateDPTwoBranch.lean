import FormalDP.PrivateStatistics.Risk.ApproximateDPLaplace
import FormalDP.PrivateStatistics.Risk.ApproximateDPUniform

/-!
# PrivateStatistics / Risk / ApproximateDPTwoBranch

Choose the Laplace branch when the multiplicative budget is at least the
additive budget, and choose centred uniform noise otherwise. The same release
has an event-wise privacy guarantee and a finite additive risk contribution.
The choice depends only on the two public privacy budgets and leaves
the query unchanged.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- The public-budget choice of centred noise. The uniform branch uses full
width `Δ / δ`, so its half-width is `Δ / (2 * δ)`. -/
def twoBranchApproxDPNoiseLaw (Δ ε δ : ℝ) : Measure ℝ :=
  if δ ≤ ε then laplaceLocationLaw 0 (Δ / ε)
  else uniformLocationLaw 0 (Δ / δ)

instance twoBranchApproxDPNoiseLaw_isProbability (Δ ε δ : ℝ) :
    IsProbabilityMeasure (twoBranchApproxDPNoiseLaw Δ ε δ) := by
  unfold twoBranchApproxDPNoiseLaw
  split <;> infer_instance

/-- The query followed by the noise chosen from the two privacy budgets. -/
def twoBranchApproxDPRelease
    (q : Dataset X n → ℝ) (hq : Measurable q) (Δ ε δ : ℝ) : Mechanism X ℝ n :=
  if δ ≤ ε then laplaceRelease q hq (Δ / ε)
  else uniformRelease q hq (Δ / δ)

/-- Every kernel fibre adds the same data-independent noise law to the query. -/
theorem twoBranchApproxDPRelease_apply
    (q : Dataset X n → ℝ) (hq : Measurable q) (Δ ε δ : ℝ) (S : Dataset X n) :
    (twoBranchApproxDPRelease q hq Δ ε δ).kernel S =
      (twoBranchApproxDPNoiseLaw Δ ε δ).map (fun z : ℝ => q S + z) := by
  unfold twoBranchApproxDPRelease twoBranchApproxDPNoiseLaw
  split_ifs
  · simp only [laplaceRelease_apply, laplaceLocationLaw]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  · simp only [uniformRelease_apply, uniformLocationLaw]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]

/-- At zero sensitivity the common noise law is a point mass. -/
@[simp] theorem twoBranchApproxDPNoiseLaw_zero (ε δ : ℝ) :
    twoBranchApproxDPNoiseLaw 0 ε δ = Measure.dirac 0 := by
  unfold twoBranchApproxDPNoiseLaw
  split
  · simp [laplaceLocationLaw, Measure.map_const]
  · simp

/-- At zero sensitivity the release equals the query almost surely on each dataset. -/
@[simp] theorem twoBranchApproxDPRelease_zero_apply
    (q : Dataset X n → ℝ) (hq : Measurable q) (ε δ : ℝ) (S : Dataset X n) :
    (twoBranchApproxDPRelease q hq 0 ε δ).kernel S = Measure.dirac (q S) := by
  rw [twoBranchApproxDPRelease_apply, twoBranchApproxDPNoiseLaw_zero,
    Measure.map_dirac' (by fun_prop)]
  simp

/-- The selected scalar release satisfies replace-one approximate DP
for every pair of nonnegative budgets
with positive sum. -/
theorem isApproxDP_twoBranchApproxDPRelease
    (q : Dataset X n → ℝ) (hq : Measurable q) {Δ ε δ : ℝ}
    (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hbudget : 0 < ε + δ)
    (hsens : ∀ S T : Dataset X n, Adjacent S T → |q S - q T| ≤ Δ) :
    IsApproxDP (twoBranchApproxDPRelease q hq Δ ε δ) ε δ := by
  rcases hΔ.eq_or_lt with hzero | hpos
  · subst Δ
    apply isApproxDP_of_kernel_eq _ ε δ hε hδ
    intro S T hST
    have hqeq : q S = q T := sub_eq_zero.mp (abs_nonpos_iff.mp (hsens S T hST))
    rw [twoBranchApproxDPRelease_zero_apply, twoBranchApproxDPRelease_zero_apply, hqeq]
  · unfold twoBranchApproxDPRelease
    split <;> rename_i hbranch
    · have hεpos : 0 < ε := by linarith
      exact isApproxDP_mono _ (isApproxDP_laplaceRelease_of_sensitivity q hq hεpos hpos hsens)
        le_rfl hδ
    · have hδpos : 0 < δ := hε.trans_lt (lt_of_not_ge hbranch)
      have hδDP : IsApproxDP (uniformRelease q hq (Δ / δ)) 0 δ := by
        apply isApproxDP_uniformRelease_of_sensitivity q hq (div_pos hpos hδpos) hδ
        intro S T hST
        refine (div_le_iff₀ (div_pos hpos hδpos)).2 ((hsens S T hST).trans_eq ?_)
        field_simp
      exact isApproxDP_mono _ hδDP hε le_rfl

/-- Exact variance of the noise in the selected branch. -/
def twoBranchApproxDPNoiseVariance (Δ ε δ : ℝ) : ℝ :=
  if δ ≤ ε then 2 * (Δ / ε) ^ 2 else (Δ / δ) ^ 2 / 12

theorem twoBranchApproxDPNoiseLaw_integral_id (Δ ε δ : ℝ) :
    (∫ z : ℝ, z ∂twoBranchApproxDPNoiseLaw Δ ε δ) = 0 := by
  unfold twoBranchApproxDPNoiseLaw
  split
  · simpa using laplaceLocationLaw_centered_integral 0 (Δ / ε)
  · simpa using uniformLocationLaw_centered_integral 0 (Δ / δ)

theorem twoBranchApproxDPNoiseLaw_secondMoment (Δ ε δ : ℝ) :
    (∫ z : ℝ, z ^ 2 ∂twoBranchApproxDPNoiseLaw Δ ε δ) =
      twoBranchApproxDPNoiseVariance Δ ε δ := by
  unfold twoBranchApproxDPNoiseLaw twoBranchApproxDPNoiseVariance
  split_ifs
  · simpa using laplaceLocationLaw_centered_secondMoment 0 (Δ / ε)
  · simpa using uniformLocationLaw_centered_secondMoment 0 (Δ / δ)

private theorem squaredScale_le (Δ : ℝ) {β η : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hle : η ≤ 2 * β) :
    (Δ / β) ^ 2 ≤ 4 * Δ ^ 2 / η ^ 2 := by
  have hsq : η ^ 2 ≤ (2 * β) ^ 2 := (sq_le_sq₀ hη.le (by positivity)).2 hle
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    Δ ^ 2 * η ^ 2 ≤ Δ ^ 2 * (2 * β) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (4 * Δ ^ 2) * β ^ 2 := by ring

/-- The squared-noise bound has universal constant eight. -/
theorem twoBranchApproxDPNoiseLaw_secondMoment_le {Δ ε δ : ℝ}
    (hε : 0 ≤ ε) (_hδ : 0 ≤ δ) (hbudget : 0 < ε + δ) :
    (∫ z : ℝ, z ^ 2 ∂twoBranchApproxDPNoiseLaw Δ ε δ) ≤ 8 * Δ ^ 2 / (ε + δ) ^ 2 := by
  rw [twoBranchApproxDPNoiseLaw_secondMoment]
  unfold twoBranchApproxDPNoiseVariance
  split <;> rename_i hbranch
  · have hscale := squaredScale_le Δ (show 0 < ε by linarith) hbudget (by linarith)
    calc
      2 * (Δ / ε) ^ 2 ≤ 2 * (4 * Δ ^ 2 / (ε + δ) ^ 2) := by gcongr
      _ = 8 * Δ ^ 2 / (ε + δ) ^ 2 := by ring
  · have hlt : ε < δ := lt_of_not_ge hbranch
    have hscale := squaredScale_le Δ (hε.trans_lt hlt) hbudget (by linarith)
    calc
      (Δ / δ) ^ 2 / 12 ≤ (Δ / δ) ^ 2 := div_le_self (sq_nonneg _) (by norm_num)
      _ ≤ 4 * Δ ^ 2 / (ε + δ) ^ 2 := hscale
      _ ≤ 8 * Δ ^ 2 / (ε + δ) ^ 2 := by
        gcongr
        norm_num

/-- The selected mechanism adds exactly the branch's noise variance to the
extended squared-error risk of the underlying query. -/
theorem mechanismRisk_twoBranchApproxDPRelease_additive
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → ℝ) (hq : Measurable q) (θ Δ ε δ : ℝ) :
    mechanismRisk (twoBranchApproxDPRelease q hq Δ ε δ) P
        (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) =
      (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) +
        ENNReal.ofReal (twoBranchApproxDPNoiseVariance Δ ε δ) := by
  unfold twoBranchApproxDPRelease twoBranchApproxDPNoiseVariance
  split_ifs
  · exact mechanismRisk_laplaceRelease_additive P q hq θ (Δ / ε)
  · exact mechanismRisk_uniformRelease_additive P q hq θ (Δ / δ)

/-- The privacy noise contributes at most `8 * Δ² / (ε + δ)²` to the query risk. -/
theorem mechanismRisk_twoBranchApproxDPRelease_le
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → ℝ) (hq : Measurable q) (θ : ℝ) {Δ ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hbudget : 0 < ε + δ) :
    mechanismRisk (twoBranchApproxDPRelease q hq Δ ε δ) P
        (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) ≤
      (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) +
        ENNReal.ofReal (8 * Δ ^ 2 / (ε + δ) ^ 2) := by
  rw [mechanismRisk_twoBranchApproxDPRelease_additive]
  have hmoment := twoBranchApproxDPNoiseLaw_secondMoment_le (Δ := Δ) hε hδ hbudget
  rw [twoBranchApproxDPNoiseLaw_secondMoment] at hmoment
  exact add_le_add_right (ENNReal.ofReal_le_ofReal hmoment) _

end FormalDP
