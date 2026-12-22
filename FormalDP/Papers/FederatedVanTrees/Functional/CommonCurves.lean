import FormalDP.Papers.FederatedVanTrees.Functional.GridObstruction

/-!
# Spatial L² comparison model and rate calculations — public common design

The coefficient experiment controls every positive resolution. Thus it
covers the restricted supremum and allows integer optimization without
an extra assumption on the spacing of the fixed grid.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate Resolution TrigonometricSystem

open RandomCurve CurveExperiments

namespace CurveRates
variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ι → ℕ} {ρ : ι → ℝ}
variable {k q : ℕ} {B R α C c s : ℝ}

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set (RegressionFunction μ)} {L : ℝ} (hS : HasSpectralBlocks S (2 * α) (1 / L))
    (hL : 0 < L) (hα : 1/2 < α) (hB : 0 < B)

def commonMultiplierOn (α L K : ℝ) :=
  2 * K + L * (2 : ℝ) ^ (2 * α) + rounding (2 * α) * K

include hS hL hB in
theorem common_at_of_blocks (t : Fin k → X) (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (hC : ∀ i, ρ i ≤ C) (hp : 0 < p) :
    ENNReal.ofReal (((p : ℝ)^(2 * α) + ∑ i, commonPrecision p (n i) (ρ i))⁻¹ /
      Resolution.constant L (variation B) C) ≤ commonRiskOn S B t n ρ := by
  have he (i : ι) := common_precision (show (0 : ℝ) < p by positivity) (n i) (ρ i)
  simp_rw [← he]
  exact resolution_of_blocks hp hS hL hB (le_refl 0) (variation_pos hB).le n hρ hC
    (Y := fun _ => Dataset (E 1) k) (fun P _ => P.common t) (fun _ => p)
    (fun _ => Nat.cast_nonneg _) (fun V _ U => publicLocation V _ U t (by
      rw [noise_information hp hB, Real.rpow_zero, one_mul]))

include hS hL hα hB in
theorem common_general_of_blocks (hk : 0 < k) (γ : ℝ) (t : Fin k → X) (n : ι → ℕ)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    ENNReal.ofReal ((k : ℝ)^(-(2 * α))) +
      (⨆ p : ℕ, ⨆ _ : 0 < p, ⨆ _ : (p : ℝ) ≤ γ * k,
        ENNReal.ofReal (((p : ℝ)^(2 * α) + ∑ i, commonPrecision p (n i) (ρ i))⁻¹)) ≤
      ENNReal.ofReal (L * (2 : ℝ) ^ (2 * α) + Resolution.constant L (variation B) C) * commonRiskOn S B t n ρ := by
  have hK := Resolution.constant_pos hL (variation_pos hB).le C
  rw [ENNReal.ofReal_add (show 0 < L * (2 : ℝ)^(2 * α) by positivity).le hK.le, add_mul]
  exact add_le_add (grid_of_blocks hS hL (by linarith) hB.le hk t n ρ)
    (iSup₂_le fun _ hp => iSup_le fun _ =>
      rescale hK (common_at_of_blocks hS hL hB t n hρ hC hp))

include hS hL hα hB in
theorem common_homogeneous_of_blocks (hk : 0 < k) (t : Fin k → X) (N : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ + ENNReal.ofReal ((k : ℝ)^(-(2 * α))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (-(2 * α / (2 * α + 1)))) ≤
      ENNReal.ofReal (commonMultiplierOn α L (Resolution.constant L (variation B) C)) *
        commonRiskOn S B t (fun _ : ι => N) (fun _ => ε) := by
  intro m
  let K := Resolution.constant L (variation B) C
  have hK : 0 < K := Resolution.constant_pos hL (variation_pos hB).le C
  have hs : 0 < 2 * α := by linarith
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let D := fun p : ℕ => m * commonPrecision p N ε
  have hd (p : ℕ) (hp : 0 < p) : 0 ≤ D p := mul_nonneg hm
    (commonPrecision_nonneg (by positivity) (Nat.cast_nonneg _) hε)
  let r := commonRiskOn S B t (fun _ : ι => N) (fun _ => ε)
  have he (p : ℕ) (hp : 0 < p) :
      ENNReal.ofReal (((p : ℝ)^(2 * α) + D p)⁻¹ / K) ≤ r := by
    simpa [D, m] using common_at_of_blocks hS hL hB t (fun _ : ι => N) (fun _ => hε) (fun _ => hC) hp
  have he₁ : ENNReal.ofReal ((1 + D 1)⁻¹ / K) ≤ r := by simpa using he 1 Nat.one_pos
  have hN : D 1 ≤ m * N := mul_le_mul_of_nonneg_left (min_le_left _ _) hm
  have hεN (p : ℕ) (_ : 0 < p) : D p ≤ ε * m * (N : ℝ)^2 / (p : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, mul_comm ε, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hm
  have hr := rounding_pos (2 * α)
  have hg := show 0 < L * (2 : ℝ)^(2 * α) by positivity
  have h₁ := combine (by positivity) hg.le
    (Resolution.first (hd 1 Nat.one_pos) hN hK he₁)
    ((min_le_right 1 _).trans (grid_of_blocks hS hL (by linarith : 0 ≤ α) hB.le hk t
      (fun _ : ι => N) (fun _ => ε)))
  exact combine (by positivity) (by positivity) h₁
    (balance_unit hs zero_le_one (by positivity) hK hd hεN he)

end

variable (hq : 0 < q) (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B)

def commonConstant (α R B C : ℝ) :=
  Resolution.constant (penalty α R) (variation B) C

include hR hB in
theorem commonConstant_pos (α C : ℝ) : 0 < commonConstant α R B C :=
  Resolution.constant_pos (penalty_pos α hR) (variation_pos hB).le C

include hq hα hR hB in
theorem common_at (t : Fin k → Box 1) (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (hC : ∀ i, ρ i ≤ C) (hp : 0 < p) :
    ENNReal.ofReal (((p : ℝ)^(2 * α) + ∑ i, commonPrecision p (n i) (ρ i))⁻¹ /
      commonConstant α R B C) ≤ commonRisk q α R B t n ρ :=
  common_at_of_blocks (interval_penalty hq (by linarith : 0 ≤ α) R) (penalty_pos α hR)
    hB t n hρ hC hp

include hq hα hR hB in
/-- `prop:app-functional-common`, with the paper's grid cutoff. The bound
holds for every real cutoff and every positive grid size. -/
theorem common_general (hk : 0 < k) (γ : ℝ) (t : Fin k → Box 1) (n : ι → ℕ)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    ENNReal.ofReal ((k : ℝ)^(-(2 * α))) +
      (⨆ p : ℕ, ⨆ _ : 0 < p, ⨆ _ : (p : ℝ) ≤ γ * k,
        ENNReal.ofReal (((p : ℝ)^(2 * α) + ∑ i, commonPrecision p (n i) (ρ i))⁻¹)) ≤
      ENNReal.ofReal (gridFactor α R + commonConstant α R B C) * commonRisk q α R B t n ρ :=
  common_general_of_blocks (interval_penalty hq (by linarith : 0 ≤ α) R) (penalty_pos α hR)
    hα hB hk γ t n hρ hC

def commonMultiplier (α R K : ℝ) := 2 * K + gridFactor α R + rounding (2 * α) * K

include hq hα hR hB in
/-- `prop:app-functional-common`, homogeneous rate. -/
theorem common_homogeneous (hk : 0 < k) (t : Fin k → Box 1) (N : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ + ENNReal.ofReal ((k : ℝ)^(-(2 * α))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (-(2 * α / (2 * α + 1)))) ≤
      ENNReal.ofReal (commonMultiplier α R (commonConstant α R B C)) *
        commonRisk q α R B t (fun _ : ι => N) (fun _ => ε) :=
  common_homogeneous_of_blocks (interval_penalty hq (by linarith : 0 ≤ α) R) (penalty_pos α hR)
    hα hB hk t N hε hC

end CurveRates
end FormalDP
end
