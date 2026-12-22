import FormalDP.Statistics.Models.SubgaussianCurve
import FormalDP.Papers.FederatedVanTrees.Functional.WeakSobolevRates
import FormalDP.Papers.FederatedVanTrees.Functional.ScalarRecords

/-!
# Propositions IV.9 and IV.10 with centered pointwise sub-Gaussian fluctuations

The two experiments use the same class and protect a whole observed curve.
Only the coefficient scale changes. Independent sampling uses exponent 2α
and a public grid uses exponent zero. No pathwise spatial bound is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate Resolution TrigonometricSystem Sobolev RandomCurve CurveRates
open CurveExperiments WeakSobolevRates

namespace SubgaussianCurves
variable {α R B c C : ℝ} {p k : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {ρ : ι → ℝ}

def independentRisk (α R B : ℝ) (Q : ι → Measure (Box 1)) (k n : ι → ℕ) (ρ : ι → ℝ) :=
  risk (Y := fun i => Dataset (Box 1 × E 1) (k i)) n ρ
    (psiClass (weakBall 1 α R) B) (fun P i => P.independent (Q i) (k i)) RandomCurve.mean

def commonRisk (α R B : ℝ) (t : Fin k → Box 1) (n : ι → ℕ) (ρ : ι → ℝ) :=
  risk (Y := fun _ => Dataset (E 1) k) n ρ
    (psiClass (weakBall 1 α R) B) (fun P _ => P.common t) RandomCurve.mean

section
variable {n : ι → ℕ} (hρ : ∀ i, 0 ≤ ρ i)
include hρ

/-- IV.9 uses the entire private location-response vector as one record. -/
theorem independentRisk_eq_real (α R B : ℝ) (Q : ι → Measure (Box 1)) [∀ i, IsProbabilityMeasure (Q i)]
    (k : ι → ℕ) :
    independentRisk α R B Q k n ρ =
      publicMinimaxRisk (D := fun i (_ : Fin (n i)) => Dataset (Box 1 × ℝ) (k i)) ρ
        (psiClass (weakBall 1 α R) B) (fun P i => iidLaw (ScalarObservation.independent P (Q i) (k i)) (n i))
        (fun P => P.mean.toLp) :=
  federatedMinimaxRisk_encode_product (X := fun i => Dataset (Box 1 × E 1) (k i))
    (D := fun i (_ : Fin (n i)) => Dataset (Box 1 × ℝ) (k i)) (psiClass (weakBall 1 α R) B)
    (fun P => P.mean.toLp) hρ (fun P i _ => P.independent (Q i) (k i))
    (fun P i _ => ScalarObservation.independent P (Q i) (k i))
    (fun i _ => ScalarObservation.curve (Box 1) (k i)) (fun _ _ _ _ => inferInstance)
    (fun P _ i _ => ScalarObservation.independent_map P (Q i) (k i))

/-- IV.10 gives the same value with or without the fixed locations.
A decoder that discards locations is defined even away from the grid. -/
theorem commonRisk_eq_real (α R B : ℝ) (t : Fin k → Box 1) :
    commonRisk α R B t n ρ =
      publicMinimaxRisk (D := fun i (_ : Fin (n i)) => Dataset (Box 1 × ℝ) k) ρ
        (psiClass (weakBall 1 α R) B) (fun P i => iidLaw (ScalarObservation.common P t) (n i))
        (fun P => P.mean.toLp) :=
  federatedMinimaxRisk_encode_product (X := fun _ => Dataset (E 1) k)
    (D := fun i (_ : Fin (n i)) => Dataset (Box 1 × ℝ) k) (psiClass (weakBall 1 α R) B)
    (fun P => P.mean.toLp) hρ (fun P _ _ => P.common t) (fun P _ _ => ScalarObservation.common P t)
    (fun _ _ => ScalarObservation.grid t) (fun _ _ _ _ => inferInstance)
    (fun P _ _ _ => ScalarObservation.common_map P t)

end

private theorem submodel (hα : 0 ≤ α) (hB : 0 < B) (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s)
    (j : Fin p ↪ (Fin 1 → ℕ)) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2*p^(1/((1:ℕ):ℝ)))
    (θ : E p) (hθ : ‖θ‖^2 ≤ 1 / cost α R / (p:ℝ)^(2*α)) :
    perturbed (features j) (radius_pos hp s (sq_pos_of_pos (show 0 < B/4 by positivity))) θ ∈
      psiClass (weakBall 1 α R) B := by
  apply perturbed_mem_psi j _ hB (noise_bound hp (by positivity : 0 < B/4) hs)
  apply weak_features Nat.one_pos hp hα j hj
  rw [cost, one_div, inv_div] at hθ
  simpa using hθ

variable (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B)

section
variable (hc : 0 ≤ c) {Q : ι → Measure (Box 1)} [∀ i, IsProbabilityMeasure (Q i)]
    (hQ : ∀ i, Q i ≤ ENNReal.ofReal c • uniform 1)

include hα hR hB hc hQ

theorem independent_at (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (hC : ∀ i, ρ i ≤ C) (hp : 0 < p) :
    ENNReal.ofReal (((p:ℝ)^(2*α) + ∑ i, independentPrecision (2*α) p (k i) (n i) (ρ i))⁻¹ /
      independentFactor α R (B/4) c C) ≤ independentRisk α R B Q k n ρ := by
  have ha : 0 < α := by linarith
  obtain ⟨j,hj⟩ := frequencies Nat.one_pos hp
  exact independent_at_of_submodel (cost_pos ha hR) (by positivity : 0 < B/4) hc hQ
    k n hρ hC hp (features j) (submodel ha.le hB hp (by positivity) j hj)

/-- IV.9, equation (33). -/
theorem independent_general (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal (((p:ℝ)^(2*α) +
      ∑ i, independentPrecision (2*α) p (k i) (n i) (ρ i))⁻¹ /
      independentFactor α R (B/4) c C)) ≤ independentRisk α R B Q k n ρ :=
  iSup₂_le fun _ hp => independent_at hα hR hB hc hQ k n hρ hC hp

/-- IV.9, equation (34). All four terms of the homogeneous lower bound, including the cap. -/
theorem independent_homogeneous (k N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ +
      (ENNReal.ofReal (m * k * N)) ^ (-(2 * α / (2 * α + 1))) +
      (ENNReal.ofReal (ε * m * k * (N : ℝ)^2)) ^ (-(α / (α + 1))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2))⁻¹) ≤
      ENNReal.ofReal (independentMultiplier α (independentFactor α R (B/4) c C)) *
        independentRisk α R B Q (fun _ => k) (fun _ => N) (fun _ => ε) := by
  have ha : 0 < α := by linarith
  have hK := Resolution.constant_pos (cost_pos ha hR)
    (add_nonneg hc (variation_pos (by positivity : 0 < B/4)).le) C
  intro m
  refine independent_combine (Nat.cast_nonneg _) hε (by linarith) hK fun p hp => ?_
  simpa [independentFactor] using independent_at hα hR hB hc hQ
    (fun _ => k) (fun _ => N) (fun _ => hε) (fun _ => hC) hp

end

include hα hR hB

/-- A deterministic pair in the kernel of grid evaluation gives the discretization term. -/
theorem grid (hk : 0 < k) (t : Fin k → Box 1) (n : ι → ℕ) (ρ : ι → ℝ) :
    ENNReal.ofReal ((k : ℝ)^(-(2 * α))) ≤ ENNReal.ofReal (cost α R * (2 : ℝ)^(2 * α)) *
      commonRisk α R B t n ρ := by
  have ha : 0 ≤ α := by linarith
  have hL := cost_pos (show 0 < α by linarith) hR
  have hS : HasSpectralBlocks (weakBall 1 α R) (2 * α) (1 / cost α R) := weak_interval ha R
  have exact_grid : ENNReal.ofReal (1 / cost α R / ((k+1 : ℕ) : ℝ)^(2 * α)) ≤
      commonRisk α R B t n ρ := by
    obtain ⟨V,hV⟩ := hS (k+1) (Nat.succ_pos _)
    obtain ⟨θ,hθ,he⟩ := grid_kernel V t
      (show 0 ≤ 1 / cost α R / ((k+1 : ℕ) : ℝ)^(2 * α) by positivity)
    have hpos := deterministic_mem_psi hB (hV θ hθ.le)
    have hneg := deterministic_mem_psi hB (hV (-θ) (by rw [norm_neg]; exact hθ.le))
    have hd : ‖(V.regression θ).toLp - (V.regression (-θ)).toLp‖^2 / 4 = ‖θ‖^2 := by
      rw [V.toLp_regression, V.toLp_regression, map_neg, sub_neg_eq_add, ← two_smul ℝ,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), V.norm_synthesis]
      ring
    rw [← hθ, ← hd]
    unfold commonRisk risk
    apply federatedMinimaxRisk_two_point (fun P : RandomCurve (uniform 1) => P.mean.toLp) hpos hneg
    funext i
    exact congrArg (fun m => iidLaw m (n i)) (common_eq he)
  refine rescale (by positivity) ((ENNReal.ofReal_le_ofReal ?_).trans exact_grid)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hi : ((k+1 : ℕ) : ℝ)^(2 * α) ≤ (2 : ℝ)^(2 * α) * k^(2 * α) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by positivity)
  rw [Real.rpow_neg (by positivity)]
  calc
    _ = 1 / cost α R / ((2 : ℝ)^(2 * α) * k^(2 * α)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hi

theorem common_at (t : Fin k → Box 1) (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (hC : ∀ i, ρ i ≤ C) (hp : 0 < p) :
    ENNReal.ofReal (((p : ℝ)^(2 * α) + ∑ i, commonPrecision p (n i) (ρ i))⁻¹ /
      commonFactor α R (B/4) C) ≤ commonRisk α R B t n ρ := by
  have he (i : ι) := common_precision (show (0 : ℝ) < p by positivity) (n i) (ρ i)
  simp_rw [← he]
  obtain ⟨j,hj⟩ := frequencies Nat.one_pos hp
  have hb : 0 < B/4 := by positivity
  have ha := radius_pos hp 0 (sq_pos_of_pos hb)
  simpa only [div_one, commonFactor, commonRisk] using Resolution.lower (s := 2 * α)
    (Y := fun _ => Dataset (E 1) k) (ν := fun P _ => P.common t) (target := RandomCurve.mean)
    n hp zero_lt_one zero_lt_one (cost_pos (by linarith : 0 < α) hR) (variation_pos hb).le
    hρ hC (fun _ => p) (fun _ => Nat.cast_nonneg _) (features j) (perturbed (features j) ha)
    (submodel (by linarith) hB hp (le_refl 0) j hj) (perturbed_mean (features j) ha)
    (fun i => by
      rw [div_one]
      exact publicLocation (features j) ha _ t (by rw [noise_information hp hb, Real.rpow_zero, one_mul]))

/-- IV.10, equation (36), for every positive grid size and arbitrary cutoff. -/
theorem common_general (hk : 0 < k) (γ : ℝ) (t : Fin k → Box 1) (n : ι → ℕ)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    ENNReal.ofReal ((k : ℝ)^(-(2 * α))) +
      (⨆ p : ℕ, ⨆ _ : 0 < p, ⨆ _ : (p : ℝ) ≤ γ * k,
        ENNReal.ofReal (((p : ℝ)^(2 * α) + ∑ i, commonPrecision p (n i) (ρ i))⁻¹)) ≤
      ENNReal.ofReal (cost α R * (2 : ℝ) ^ (2 * α) + commonFactor α R (B/4) C) * commonRisk α R B t n ρ := by
  have hL := cost_pos (by linarith : 0 < α) hR
  have hK : 0 < commonFactor α R (B/4) C :=
    Resolution.constant_pos hL (variation_pos (by positivity : 0 < B/4)).le C
  rw [ENNReal.ofReal_add (show 0 < cost α R * (2 : ℝ)^(2 * α) by positivity).le hK.le, add_mul]
  exact add_le_add (grid hα hR hB hk t n ρ)
    (iSup₂_le fun _ hp => iSup_le fun _ =>
      rescale hK (common_at hα hR hB t n hρ hC hp))

/-- IV.10, equation (37), including the cap and zero privacy budget. -/
theorem common_homogeneous (hk : 0 < k) (t : Fin k → Box 1) (N : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ + ENNReal.ofReal ((k : ℝ)^(-(2 * α))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (-(2 * α / (2 * α + 1)))) ≤
      ENNReal.ofReal (commonMultiplierOn α (cost α R) (commonFactor α R (B/4) C)) *
        commonRisk α R B t (fun _ : ι => N) (fun _ => ε) := by
  have hL := cost_pos (by linarith : 0 < α) hR
  intro m
  let K := commonFactor α R (B/4) C
  have hK : 0 < K := Resolution.constant_pos hL (variation_pos (by positivity : 0 < B/4)).le C
  have hs : 0 < 2 * α := by linarith
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let D := fun p : ℕ => m * commonPrecision p N ε
  have hd (p : ℕ) (hp : 0 < p) : 0 ≤ D p := mul_nonneg hm
    (commonPrecision_nonneg (by positivity) (Nat.cast_nonneg _) hε)
  let r := commonRisk α R B t (fun _ : ι => N) (fun _ => ε)
  have he (p : ℕ) (hp : 0 < p) :
      ENNReal.ofReal (((p : ℝ)^(2 * α) + D p)⁻¹ / K) ≤ r := by
    simpa [D, m] using common_at hα hR hB t (fun _ : ι => N) (fun _ => hε) (fun _ => hC) hp
  have he₁ : ENNReal.ofReal ((1 + D 1)⁻¹ / K) ≤ r := by simpa using he 1 Nat.one_pos
  have hN : D 1 ≤ m * N := mul_le_mul_of_nonneg_left (min_le_left _ _) hm
  have hεN (p : ℕ) (_ : 0 < p) : D p ≤ ε * m * (N : ℝ)^2 / (p : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, mul_comm ε, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hm
  have hr := rounding_pos (2 * α)
  have hg := show 0 < cost α R * (2 : ℝ)^(2 * α) by positivity
  have h₁ := combine (by positivity) hg.le
    (Resolution.first (hd 1 Nat.one_pos) hN hK he₁)
    ((min_le_right 1 _).trans (grid hα hR hB hk t
      (fun _ : ι => N) (fun _ => ε)))
  exact combine (by positivity) (by positivity) h₁
    (balance_unit hs zero_le_one (by positivity) hK hd hεN he)

end SubgaussianCurves
end FormalDP
end
