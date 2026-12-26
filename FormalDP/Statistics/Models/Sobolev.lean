import FormalDP.Analysis.ShiftedTrigonometric
import FormalDP.Statistics.Models.OrthonormalFeatures

/-!
# Sobolev regression functions on a cube

Use the restriction of the real Fourier ellipsoid on the torus of integer
side length `q ≥ 1`. Its spectral weight uses cycles per unit length.
Taking `q = 1` imposes periodic boundary conditions. Larger periods admit
extensions across the faces of the cube. For smoothness above half the
dimension, the pointwise representative is required to be continuous.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP

def HasSpectralBlocks {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Set (RegressionFunction μ)) (s B : ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ V : OrthonormalFeatures μ p, ∀ θ : E p,
    ‖θ‖^2 ≤ B / p ^ s → V.regression θ ∈ S

namespace Sobolev
open TrigonometricSystem

variable {d p q : ℕ}

/-- Positive indices are cosines, negative indices are sines, and zero is constant. -/
def basis (q : ℕ) (k : ℤ) (x : unitInterval) : ℝ :=
  if k = 0 then 1
  else if 0 < k then √2 * Real.cos (2 * ((k : ℝ) / q) * Real.pi * x.val)
  else √2 * Real.sin (2 * ((-k : ℝ) / q) * Real.pi * x.val)

def weight (q : ℕ) (α : ℝ) (k : Fin d → ℤ) : ℝ :=
  (1 + ∑ i, ((k i : ℝ) / q)^2) ^ α

def polynomials (d q : ℕ) (α R : ℝ) : Set (Lp ℝ 2 (uniform d)) :=
  {g | ∃ (m : ℕ) (k : Fin m ↪ (Fin d → ℤ)) (θ : E m) (f : RegressionFunction (uniform d)),
    (∑ r, weight q α (k r) * (θ r)^2) ≤ R^2 ∧
    (∀ x, f.eval x = ∑ r, θ r * ∏ i, basis q (k r i) (x i)) ∧ g = f.toLp}

def ball (d q : ℕ) (α R : ℝ) : Set (RegressionFunction (uniform d)) :=
  {f | (d / (2 : ℝ) < α → Continuous f.eval) ∧ f.toLp ∈ closure (polynomials d q α R)}

/-- The chosen blocks consist of continuous functions for every smoothness. -/
def vectors (j : Fin p ↪ (Fin d → ℕ)) (x : Box d) : E p :=
  WithLp.toLp 2 fun r => tensor (j r) x

theorem vectors_continuous (j : Fin p ↪ (Fin d → ℕ)) : Continuous (vectors j) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r => tensor_continuous (j r))

def features (j : Fin p ↪ (Fin d → ℕ)) : OrthonormalFeatures (uniform d) p where
  v := vectors j
  measurable := (vectors_continuous j).measurable
  memLp := (vectors_continuous j).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  orthonormal r t := by
    change (∫ x, tensor (j r) x * tensor (j t) x ∂uniform d) = _
    simp only [tensor_orthogonal, j.injective.eq_iff]

theorem eval_features (j : Fin p ↪ (Fin d → ℕ)) (θ : E p) :
    ((features j).regression θ).eval = series j 0 θ := by
  funext x
  change ⟪vectors j x, θ⟫ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp only [series, phaseTensor_zero]
  rfl

def indices (hq : 0 < q) (j : Fin p ↪ (Fin d → ℕ)) : Fin p ↪ (Fin d → ℤ) :=
  ⟨fun r i => (q : ℤ) * ((j r i : ℤ) + 1), by
    intro a b h
    apply j.injective
    funext i
    have e := mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0) (congrFun h i)
    exact_mod_cast add_right_cancel e⟩

theorem basis_indices (hq : 0 < q) (j : Fin p ↪ (Fin d → ℕ)) (r : Fin p)
    (i : Fin d) (x : unitInterval) :
    basis q (indices hq j r i) x = mode (j r i) x := by
  have he : 0 < indices hq j r i := by
    change 0 < (q : ℤ) * ((j r i : ℤ) + 1)
    positivity
  rw [basis, ite_eq_right he.ne', ite_eq_left he, mode, wave]
  rw [show indices hq j r i = (q : ℤ) * ((j r i : ℤ) + 1) from rfl]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity : (q : ℝ) ≠ 0)]

theorem weight_indices (hq : 0 < q) (j : Fin p ↪ (Fin d → ℕ)) (r : Fin p) (α : ℝ) :
    weight q α (indices hq j r) = (1 + ∑ i, ((j r i : ℝ) + 1)^2) ^ α := by
  have he (i : Fin d) : indices hq j r i = (q : ℤ) * ((j r i : ℤ) + 1) := rfl
  simp only [weight, he]
  push_cast
  simp_rw [mul_div_cancel_left₀ _ (by positivity : (q : ℝ) ≠ 0)]

def constant (d : ℕ) (α : ℝ) := (1 + 4 * (d : ℝ)) ^ α

theorem constant_pos (d : ℕ) (α : ℝ) : 0 < constant d α := by unfold constant; positivity

theorem blocks (hd : 0 < d) (hq : 0 < q) {α : ℝ} (hα : 0 ≤ α) (R : ℝ) :
    HasSpectralBlocks (ball d q α R) (2 * α / d) (R^2 / constant d α) := by
  intro p hp
  obtain ⟨j,hj⟩ := frequencies hd hp
  refine ⟨features j, fun θ hθ => ⟨fun _ => ?_,subset_closure ?_⟩⟩
  · exact (vectors_continuous j).inner continuous_const
  refine ⟨p, indices hq j, θ, (features j).regression θ, ?_, ?_, rfl⟩
  · have hs : ∑ r, (θ r)^2 = ‖θ‖^2 := by simp [EuclideanSpace.norm_sq_eq]
    have hK := constant_pos d α
    calc
      _ ≤ ∑ r, (constant d α * p ^ (2 * α / (d : ℝ))) * (θ r)^2 :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
          ((weight_indices hq j r α).trans_le (frequency_weight hp hα (j r) (hj r)))
          (sq_nonneg _)
      _ = (constant d α * p ^ (2 * α / (d : ℝ))) * ‖θ‖^2 := by rw [← Finset.mul_sum, hs]
      _ ≤ R^2 := by
        rw [div_div] at hθ
        exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hθ)
  · intro x
    change ⟪vectors j x, θ⟫ = _
    simp_rw [basis_indices hq j]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rfl

theorem interval_blocks (hq : 0 < q) {α : ℝ} (hα : 0 ≤ α) (R : ℝ) :
    HasSpectralBlocks (ball 1 q α R) (2 * α) (R^2 / constant 1 α) := by
  simpa only [Nat.cast_one, div_one] using blocks (by decide : 0 < 1) hq hα R

end Sobolev
end FormalDP
