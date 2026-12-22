import FormalDP.Papers.FederatedVanTrees.Functional.CurveResolution
import FormalDP.Papers.FederatedVanTrees.Regression.Balance

/-!
# An exact obstruction on any common grid

With `k+1` orthogonal directions, evaluation at `k` points has a nonzero
kernel. Opposite points in that kernel are indistinguishable, even with
unlimited data. Repeated sites and endpoints require no separate argument.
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

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def evaluate (V : OrthonormalFeatures μ p) (t : Fin k → X) : E p →ₗ[ℝ] (Fin k → ℝ) where
  toFun θ i := (V.regression θ).eval (t i)
  map_add' x y := by
    funext i
    exact inner_add_right _ _ _
  map_smul' a x := by
    funext i
    exact real_inner_smul_right _ _ _

theorem grid_kernel (V : OrthonormalFeatures μ (k+1)) (t : Fin k → X)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ θ : E (k+1), ‖θ‖^2 = r ∧
      ∀ i, (V.regression θ).eval (t i) = (V.regression (-θ)).eval (t i) := by
  let L := evaluate V t
  have hn : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [E, finrank_euclideanSpace])
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hn
  have hnorm := norm_pos_iff.mpr hne
  let θ := (Real.sqrt r / ‖x‖) • x
  have he : L θ = 0 := by
    unfold θ
    rw [map_smul, LinearMap.mem_ker.mp hx, smul_zero]
  refine ⟨θ, ?_, fun i => ?_⟩
  · unfold θ
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hnorm.ne', Real.sq_sqrt hr]
  · change L θ i = L (-θ) i
    rw [map_neg, he, neg_zero]

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set (RegressionFunction μ)} {L : ℝ}

def commonRiskOn (S : Set (RegressionFunction μ)) (B : ℝ) (t : Fin k → X) (n : ι → ℕ) (ρ : ι → ℝ) :=
  risk (Y := fun _ => Dataset (E 1) k) n ρ
    (admissible S B) (fun P _ => P.common t) RandomCurve.mean

theorem grid_exact_of_blocks (hS : HasSpectralBlocks S (2 * α) L) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (t : Fin k → X) (n : ι → ℕ) (ρ : ι → ℝ) :
    ENNReal.ofReal (L / ((k+1 : ℕ) : ℝ)^(2 * α)) ≤
      commonRiskOn S B t n ρ := by
  obtain ⟨V,hV⟩ := hS (k+1) (Nat.succ_pos _)
  obtain ⟨θ,hθ,he⟩ := grid_kernel V t
    (show 0 ≤ L / ((k+1 : ℕ) : ℝ)^(2 * α) by positivity)
  have hpos := deterministic_mem hB (hV θ hθ.le)
  have hneg := deterministic_mem hB (hV (-θ) (by rw [norm_neg]; exact hθ.le))
  have hd : ‖(V.regression θ).toLp - (V.regression (-θ)).toLp‖^2 / 4 = ‖θ‖^2 := by
    rw [V.toLp_regression, V.toLp_regression, map_neg, sub_neg_eq_add, ← two_smul ℝ,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), V.norm_synthesis]
    ring
  rw [← hθ, ← hd]
  unfold commonRiskOn risk
  apply federatedMinimaxRisk_two_point (fun P : RandomCurve μ => P.mean.toLp) hpos hneg
  funext i
  exact congrArg (fun m => iidLaw m (n i)) (common_eq he)

theorem grid_of_blocks (hS : HasSpectralBlocks S (2 * α) (1 / L))
    (hL : 0 < L) (hα : 0 ≤ α) (hB : 0 ≤ B) (hk : 0 < k)
    (t : Fin k → X) (n : ι → ℕ) (ρ : ι → ℝ) :
    ENNReal.ofReal ((k : ℝ)^(-(2 * α))) ≤ ENNReal.ofReal (L * (2 : ℝ)^(2 * α)) *
      commonRiskOn S B t n ρ := by
  refine rescale (by positivity) ((ENNReal.ofReal_le_ofReal ?_).trans
    (grid_exact_of_blocks hS (by positivity) hB t n ρ))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hi : ((k+1 : ℕ) : ℝ)^(2 * α) ≤ (2 : ℝ)^(2 * α) * k^(2 * α) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by positivity)
  rw [Real.rpow_neg (by positivity)]
  calc
    _ = 1 / L / ((2 : ℝ)^(2 * α) * k^(2 * α)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hi

end

def commonRisk (q : ℕ) (α R B : ℝ) (t : Fin k → Box 1) (n : ι → ℕ) (ρ : ι → ℝ) :=
  commonRiskOn (Sobolev.ball 1 q α R) B t n ρ

theorem grid_exact (hq : 0 < q) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (R : ℝ) (t : Fin k → Box 1) (n : ι → ℕ) (ρ : ι → ℝ) :
    ENNReal.ofReal (R^2 / Sobolev.constant 1 α / ((k+1 : ℕ) : ℝ)^(2 * α)) ≤
      commonRisk q α R B t n ρ := by
  have hc := Sobolev.constant_pos 1 α
  exact grid_exact_of_blocks (Sobolev.interval_blocks hq hα R) (by positivity) hB t n ρ

def gridFactor (α R : ℝ) := penalty α R * (2 : ℝ)^(2 * α)

theorem gridFactor_pos (α : ℝ) (hR : 0 < R) : 0 < gridFactor α R :=
  mul_pos (penalty_pos α hR) (by positivity)

theorem grid (hq : 0 < q) (hα : 0 ≤ α) (hR : 0 < R) (hB : 0 ≤ B) (hk : 0 < k)
    (t : Fin k → Box 1) (n : ι → ℕ) (ρ : ι → ℝ) :
    ENNReal.ofReal ((k : ℝ)^(-(2 * α))) ≤ ENNReal.ofReal (gridFactor α R) *
      commonRisk q α R B t n ρ :=
  grid_of_blocks (interval_penalty hq hα R) (penalty_pos α hR) hα hB hk t n ρ

end CurveRates
end FormalDP
end
