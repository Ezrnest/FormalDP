import FormalDP.Papers.FederatedVanTrees.Functional.CurveResolution
import FormalDP.Papers.FederatedVanTrees.Regression.Balance

/-!
# Spatial L² comparison model and rate calculations — private independent design

One observation is the entire curve record, including its locations.
The two low-frequency terms come from the same first coordinate. The
other two terms use separately optimized integer resolutions.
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

def independentMultiplier (α K : ℝ) :=
  2 * K + rounding (2 * α) * K + rounding (2 * α) * K + 2 * K

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set (RegressionFunction μ)} {L : ℝ} (hS : HasSpectralBlocks S (2 * α) (1 / L))
    (hL : 0 < L) (hα : 1/2 < α) (hB : 0 < B) (hc : 0 ≤ c)
    {Q : ι → Measure X} [∀ i, IsProbabilityMeasure (Q i)]
    (hQ : ∀ i, Q i ≤ ENNReal.ofReal c • μ)

def independentRiskOn (S : Set (RegressionFunction μ)) (B : ℝ) (Q : ι → Measure X)
    (k n : ι → ℕ) (ρ : ι → ℝ) :=
  risk (Y := fun i => Dataset (X × E 1) (k i)) n ρ
    (admissible S B) (fun P i => P.independent (Q i) (k i)) RandomCurve.mean

include hL hB hc hQ in
/-- Use a specified orthogonal family and retain any additional
path constraints satisfied by this actual perturbed submodel. -/
theorem independent_at_of_submodel {U : Set (RandomCurve μ)}
    (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) (hp : 0 < p)
    (V : OrthonormalFeatures μ p)
    (he : ∀ θ : E p, ‖θ‖^2 ≤ 1 / L / (p:ℝ)^(2*α) →
      perturbed V (radius_pos hp (2*α) (sq_pos_of_pos hB)) θ ∈ U) :
    ENNReal.ofReal (((p : ℝ)^(2*α) + ∑ i, independentPrecision (2*α) p (k i) (n i) (ρ i))⁻¹ /
      Resolution.constant L (c + variation B) C) ≤
      risk (Y := fun i => Dataset (X × E 1) (k i)) n ρ U
        (fun P i => P.independent (Q i) (k i)) RandomCurve.mean := by
  let ha := radius_pos hp (2*α) (sq_pos_of_pos hB)
  have hv := variation_pos hB
  have hh (i : ι) := independent_precision (show (0 : ℝ) < p by positivity)
    (Nat.cast_nonneg (k i)) (Nat.cast_nonneg (n i)) (hρ i) (2 * α)
  simp_rw [← hh]
  simpa only [div_one] using Resolution.lower (s := 2*α)
    (Y := fun i => Dataset (X × E 1) (k i)) (ν := fun P i => P.independent (Q i) (k i))
    (target := RandomCurve.mean) n hp zero_lt_one zero_lt_one hL
    (by positivity : 0 ≤ c + variation B) hρ hC
    (fun i => min (k i : ℝ) ((p : ℝ) ^ (2*α) * p)) (fun i => by positivity) V
    (perturbed V ha) he (perturbed_mean V ha) (fun i => by
      rw [div_one]
      exact independentLift V ha _ (Q i) hc (hQ i) (k i) (independent_info hp hB hc (k i) _))

include hS hL hα hB hc hQ in
theorem independent_at_of_blocks (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) (hp : 0 < p) :
    ENNReal.ofReal (((p : ℝ)^(2 * α) +
      ∑ i, independentPrecision (2 * α) p (k i) (n i) (ρ i))⁻¹ /
      Resolution.constant L (c + variation B) C) ≤ independentRiskOn S B Q k n ρ := by
  obtain ⟨V,hV⟩ := hS p hp
  exact independent_at_of_submodel hL hB hc hQ k n hρ hC hp V
    (fun θ hθ => perturbed_mem V _ hB.le (noise_bound hp hB (by linarith)) (hV θ hθ))

include hS hL hα hB hc hQ in
theorem independent_general_of_blocks (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal (((p : ℝ)^(2 * α) +
      ∑ i, independentPrecision (2 * α) p (k i) (n i) (ρ i))⁻¹ /
      Resolution.constant L (c + variation B) C)) ≤ independentRiskOn S B Q k n ρ :=
  iSup₂_le fun _ hp => independent_at_of_blocks hS hL hα hB hc hQ k n hρ hC hp

/-- Optimize the four precision constraints for any experiment with the
dimension-specific lower bound. This also applies when paths satisfy a
stronger regularity constraint than that in IV.9. -/
theorem independent_combine {m ε K : ℝ} {k N : ℕ} {r : ℝ≥0∞}
    (hm : 0 ≤ m) (hε : 0 ≤ ε) (hs : 0 < 2 * α) (hK : 0 < K)
    (he : ∀ p : ℕ, 0 < p → ENNReal.ofReal (((p : ℝ)^(2 * α) +
      m * independentPrecision (2 * α) p k N ε)⁻¹ / K) ≤ r) :
    min 1 ((ENNReal.ofReal (m * N))⁻¹ +
      (ENNReal.ofReal (m * k * N)) ^ (-(2 * α / (2 * α + 1))) +
      (ENNReal.ofReal (ε * m * k * (N : ℝ)^2)) ^ (-(α / (α + 1))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2))⁻¹) ≤
      ENNReal.ofReal (independentMultiplier α K) * r := by
  let D := fun p : ℕ => m * independentPrecision (2 * α) p k N ε
  have hd (p : ℕ) (hp : 0 < p) : 0 ≤ D p := mul_nonneg hm
    (independentPrecision_nonneg (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hε _)
  have he₁ : ENNReal.ofReal ((1 + D 1)⁻¹ / K) ≤ r := by simpa [D] using he 1 Nat.one_pos
  have hN : D 1 ≤ m * N := by
    apply mul_le_mul_of_nonneg_left _ hm
    exact (min_le_right _ _).trans ((min_le_left _ _).trans_eq (by simp))
  have hεN : D 1 ≤ ε * m * (N : ℝ)^2 := by
    rw [mul_comm ε, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hm
    exact (min_le_right _ _).trans ((min_le_right _ _).trans_eq (by simp))
  have hk (p : ℕ) (_ : 0 < p) : D p ≤ m * k * N / (p : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hm
  have hεk (p : ℕ) (_ : 0 < p) : D p ≤ ε * m * k * (N : ℝ)^2 / (p : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two, mul_comm ε, mul_assoc m ε, mul_assoc m, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hm
  have hh := balance_unit hs (by norm_num) (by positivity) hK hd hεk he
  rw [show 2 * α / (2 * α + 2) = α / (α + 1) by
        have h : 0 < α := by linarith
        field_simp] at hh
  have hr := rounding_pos (2 * α)
  have h₁ := combine (by positivity) (by positivity)
    (Resolution.first (hd 1 Nat.one_pos) hN hK he₁)
    (balance_unit hs zero_le_one (by positivity) hK hd hk he)
  have h₂ := combine (by positivity) (by positivity) h₁ hh
  exact combine (by positivity) (by positivity) h₂
    (Resolution.first (hd 1 Nat.one_pos) hεN hK he₁)

include hS hL hα hB hc hQ in
theorem independent_homogeneous_of_blocks (k N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ +
      (ENNReal.ofReal (m * k * N)) ^ (-(2 * α / (2 * α + 1))) +
      (ENNReal.ofReal (ε * m * k * (N : ℝ)^2)) ^ (-(α / (α + 1))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2))⁻¹) ≤
      ENNReal.ofReal (independentMultiplier α (Resolution.constant L (c + variation B) C)) *
        independentRiskOn S B Q (fun _ => k) (fun _ => N) (fun _ => ε) := by
  intro m
  let K := Resolution.constant L (c + variation B) C
  have hK : 0 < K := Resolution.constant_pos hL (add_nonneg hc (variation_pos hB).le) C
  refine independent_combine (Nat.cast_nonneg _) hε (by linarith) hK (fun p hp => ?_)
  simpa [K] using independent_at_of_blocks hS hL hα hB hc hQ
    (fun _ => k) (fun _ => N) (fun _ => hε) (fun _ => hC) hp

end

variable {Q : ι → Measure (Box 1)} [∀ i, IsProbabilityMeasure (Q i)]
    (hq : 0 < q) (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B)
    (hc : 0 ≤ c) (hQ : ∀ i, Q i ≤ ENNReal.ofReal c • uniform 1)

def independentRisk (q : ℕ) (α R B : ℝ) (Q : ι → Measure (Box 1))
    (k n : ι → ℕ) (ρ : ι → ℝ) :=
  independentRiskOn (Sobolev.ball 1 q α R) B Q k n ρ

def independentConstant (α R B c C : ℝ) :=
  Resolution.constant (penalty α R) (c + variation B) C

include hR hB hc in
theorem independentConstant_pos (α C : ℝ) : 0 < independentConstant α R B c C :=
  Resolution.constant_pos (penalty_pos α hR) (add_nonneg hc (variation_pos hB).le) C

include hq hα hR hB hc hQ in
theorem independent_at (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) (hp : 0 < p) :
    ENNReal.ofReal (((p : ℝ)^(2 * α) +
      ∑ i, independentPrecision (2 * α) p (k i) (n i) (ρ i))⁻¹ /
      independentConstant α R B c C) ≤ independentRisk q α R B Q k n ρ :=
  independent_at_of_blocks (interval_penalty hq (by linarith : 0 ≤ α) R) (penalty_pos α hR)
    hα hB hc hQ k n hρ hC hp

include hq hα hR hB hc hQ in
/-- `prop:app-functional-independent`, general rate. -/
theorem independent_general (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal (((p : ℝ)^(2 * α) +
      ∑ i, independentPrecision (2 * α) p (k i) (n i) (ρ i))⁻¹ /
      independentConstant α R B c C)) ≤ independentRisk q α R B Q k n ρ :=
  independent_general_of_blocks (interval_penalty hq (by linarith : 0 ≤ α) R) (penalty_pos α hR)
    hα hB hc hQ k n hρ hC

include hq hα hR hB hc hQ in
/-- `prop:app-functional-independent`, homogeneous rate. -/
theorem independent_homogeneous (k N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ +
      (ENNReal.ofReal (m * k * N)) ^ (-(2 * α / (2 * α + 1))) +
      (ENNReal.ofReal (ε * m * k * (N : ℝ)^2)) ^ (-(α / (α + 1))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2))⁻¹) ≤
      ENNReal.ofReal (independentMultiplier α (independentConstant α R B c C)) *
        independentRisk q α R B Q (fun _ => k) (fun _ => N) (fun _ => ε) :=
  independent_homogeneous_of_blocks (interval_penalty hq (by linarith : 0 ≤ α) R) (penalty_pos α hR)
    hα hB hc hQ k N hε hC

end CurveRates
end FormalDP
end
