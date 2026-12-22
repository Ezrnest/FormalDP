import FormalDP.Papers.FederatedVanTrees.Functional.CurveExperiments

/-!
# Resolution bounds for discretely observed curves

The two designs use the same coefficient ball for the mean. Perturbations
may decay faster for the independent design. No differentiability of a
mixture law or of a transcript kernel is assumed.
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

def penalty (α R : ℝ) := Sobolev.constant 1 α / R^2

def variation (B : ℝ) := Real.pi^2 / B^2

theorem penalty_pos (α : ℝ) (hR : 0 < R) : 0 < penalty α R :=
  div_pos (Sobolev.constant_pos _ _) (by positivity)

theorem variation_pos (hB : 0 < B) : 0 < variation B := by unfold variation; positivity

theorem noise_bound (hp : 0 < p) (hB : 0 < B) (hs : 0 ≤ s) :
    p * (radius p s (B^2))^2 ≤ B^2 := by
  rw [radius_sq hp s (sq_pos_of_pos hB)]
  exact div_le_self (sq_nonneg _) (Real.one_le_rpow (by exact_mod_cast hp) hs)

theorem noise_information (hp : 0 < p) (hB : 0 < B) (s : ℝ) :
    information (radius p s (B^2)) = variation B * ((p : ℝ)^s * p) := by
  rw [information, radius, Real.sq_sqrt (by positivity), variation]
  field_simp

theorem independent_info (hp : 0 < p) (hB : 0 < B) (hc : 0 ≤ c) (k : ℕ) (s : ℝ) :
    min (k * c) (information (radius p s (B^2))) ≤
      (c + variation B) * min (k : ℝ) ((p : ℝ)^s * p) := by
  have hv := variation_pos hB
  rw [noise_information hp hB, mul_min_of_nonneg _ _ (by positivity : 0 ≤ c + variation B)]
  exact min_le_min (by rw [mul_comm]; gcongr; exact le_add_of_nonneg_right hv.le)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (by positivity))

def independentPrecision (s p k n ρ : ℝ) :=
  min (min (k * n / p) (ρ * k * n^2 / p^2))
    (min (p^s * n) (p^(s - 1) * ρ * n^2))

theorem independent_precision {d m N ε : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (hN : 0 ≤ N) (hε : 0 ≤ ε) (s : ℝ) :
    min m (d^s * d) * precision d N ε = independentPrecision s d m N ε := by
  rw [min_mul_of_nonneg _ _ (precision_nonneg hd hN hε), precision, independentPrecision,
    mul_min_of_nonneg _ _ hm, mul_min_of_nonneg _ _ (by positivity : 0 ≤ d^s * d),
    Real.rpow_sub hd, Real.rpow_one]
  congr 2 <;> field_simp

def commonPrecision (p n ρ : ℝ) := min n (ρ * n^2 / p)

theorem common_precision {d : ℝ} (hd : 0 < d) (N ε : ℝ) :
    d * precision d N ε = commonPrecision d N ε := by
  rw [precision, commonPrecision, mul_min_of_nonneg _ _ hd.le]
  congr 1 <;> field_simp

theorem independentPrecision_nonneg {d m N ε : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (hN : 0 ≤ N) (hε : 0 ≤ ε) (s : ℝ) : 0 ≤ independentPrecision s d m N ε := by
  unfold independentPrecision
  positivity

theorem commonPrecision_nonneg {d N ε : ℝ} (hd : 0 < d) (hN : 0 ≤ N) (hε : 0 ≤ ε) :
    0 ≤ commonPrecision d N ε := by unfold commonPrecision; positivity


variable {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]

theorem interval_penalty (hq : 0 < q) (hα : 0 ≤ α) (R : ℝ) :
    HasSpectralBlocks (Sobolev.ball 1 q α R) (2 * α) (1 / penalty α R) := by
  rw [penalty, one_div, inv_div]
  exact Sobolev.interval_blocks hq hα R

/-- Use a separate perturbation scale exponent `s` for the curve noise.
The prior's exponent is always `2 * α`. -/
theorem resolution_of_blocks {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set (RegressionFunction μ)} {K : ℝ} (hp : 0 < p)
    (hS : HasSpectralBlocks S (2 * α) (1 / K)) (hK : 0 < K)
    (hB : 0 < B) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
    (ν : RandomCurve μ → (i : ι) → Measure (Y i))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L : ∀ (V : OrthonormalFeatures μ p) (i : ι) (U : Set (E p)),
      Lift U (fun θ => ν (perturbed V (radius_pos hp s (sq_pos_of_pos hB)) θ) i) (c * w i)) :
    ENNReal.ofReal (((p : ℝ)^(2 * α) + ∑ i, w i * precision p (n i) (ρ i))⁻¹ /
      Resolution.constant K c C) ≤
      risk n ρ (admissible S B) ν RandomCurve.mean := by
  obtain ⟨V,hV⟩ := hS p hp
  have ha := radius_pos hp s (sq_pos_of_pos hB)
  have he (θ : E p) (hθ : ‖θ‖^2 ≤ 1 / K / (p : ℝ)^(2 * α)) :
      perturbed V ha θ ∈ admissible S B := by
    exact perturbed_mem V ha hB.le (noise_bound hp hB hs) (hV θ hθ)
  simpa only [div_one] using Resolution.lower (s := 2 * α) (ν := ν) (target := RandomCurve.mean)
    n hp zero_lt_one zero_lt_one hK hc hρ hC w hw V (perturbed V ha)
    he (perturbed_mean V ha) (fun i => by rw [div_one]; exact L V i _)

theorem resolution (hp : 0 < p) (hq : 0 < q) (hα : 0 ≤ α) (hR : 0 < R)
    (hB : 0 < B) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
    (ν : RandomCurve (uniform 1) → (i : ι) → Measure (Y i))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L : ∀ (V : OrthonormalFeatures (uniform 1) p) (i : ι) (U : Set (E p)),
      Lift U (fun θ => ν (perturbed V (radius_pos hp s (sq_pos_of_pos hB)) θ) i) (c * w i)) :
    ENNReal.ofReal (((p : ℝ)^(2 * α) + ∑ i, w i * precision p (n i) (ρ i))⁻¹ /
      Resolution.constant (penalty α R) c C) ≤
      risk n ρ (admissible (Sobolev.ball 1 q α R) B) ν RandomCurve.mean := by
  exact resolution_of_blocks hp (interval_penalty hq hα R) (penalty_pos α hR)
    hB hs hc n hρ hC ν w hw L

end CurveRates
end FormalDP
end
