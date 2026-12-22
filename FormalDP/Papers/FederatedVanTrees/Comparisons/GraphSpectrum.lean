import FormalDP.Papers.FederatedVanTrees.Comparisons.GraphResistance
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Condition numbers for the weighted comparison graph

Use the positive spectrum of the full Laplacian. This avoids imposing
a spectral gap on the whole space, where the constant vector has
energy zero. The same positive spectrum is seen in centered coordinates.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Directional CenteredCoordinates
namespace ComparisonGraph
variable {p : ℕ} {ι : Type*} [Fintype ι]
local notation "Full" => Matrix (Fin (p+1)) (Fin (p+1)) ℝ
local notation "Small" => Matrix (Fin p) (Fin p) ℝ
open Module.End
variable (e : ι → Edge p) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hg : connected e w)

private theorem eigenvector_iff {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (r : ℝ) :
    r ∈ spectrum ℝ A ↔ ∃ x : Fin k → ℝ, A *ᵥ x = r • x ∧ x ≠ 0 := by
  rw [← Matrix.spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    exact ⟨x, mem_eigenspace_iff.mp hx.1, hx.2⟩
  rintro ⟨x,hx,h₀⟩
  rw [hasEigenvalue_iff]
  intro he
  have hm : x ∈ eigenspace A.toLin' r := mem_eigenspace_iff.mpr hx
  rw [he, Submodule.mem_bot] at hm
  exact h₀ hm

theorem spectrum_reduced {r : ℝ} (hr : r ≠ 0) :
    r ∈ spectrum ℝ (laplacian e w) ↔ r ∈ spectrum ℝ (reduced e w) := by
  let Q := rectangularOperatorMatrix (frame p)
  let H := reduced e w
  have hq : Qᵀ * Q = 1 := frame_gram p
  rw [laplacian_eq, eigenvector_iff, eigenvector_iff]
  constructor
  · rintro ⟨x,hx,hn⟩
    change (Q * H * Qᵀ) *ᵥ x = r • x at hx
    refine ⟨Qᵀ *ᵥ x,?_,?_⟩
    · have he := congrArg (Qᵀ.mulVec) hx
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hq,
        Matrix.one_mul, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec] at he
      exact he
    · intro he
      rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero] at hx
      exact (smul_ne_zero hr hn) hx.symm
  rintro ⟨x,hx,hn⟩
  change H *ᵥ x = r • x at hx
  refine ⟨Q *ᵥ x,?_,?_⟩
  · change (Q * H * Qᵀ) *ᵥ Q *ᵥ x = r • Q *ᵥ x
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hq, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]
  · intro he
    have hu := congrArg (Qᵀ.mulVec) he
    rw [Matrix.mulVec_mulVec, hq, Matrix.one_mulVec, Matrix.mulVec_zero] at hu
    exact hn hu

/-- All positive eigenvalue ratios are bounded by κ. On a connected graph
with at least two vertices this is λ_max / λ₂ ≤ κ. -/
def spectralCondition (κ : ℝ) : Prop :=
  ∀ r ∈ spectrum ℝ (laplacian e w), 0 < r →
    ∀ s ∈ spectrum ℝ (laplacian e w), 0 < s → r / s ≤ κ

theorem reduced_spectrum_pos (hh : (reduced e w).PosDef) {r : ℝ}
    (hr : r ∈ spectrum ℝ (reduced e w)) : 0 < r := by
  rw [hh.isHermitian.spectrum_real_eq_range_eigenvalues] at hr
  obtain ⟨i,rfl⟩ := hr
  exact hh.eigenvalues_pos i

include hg hw in
theorem spectral_bounds {κ : ℝ} (hp : 0 < p) (hκ : spectralCondition e w κ) :
    ∃ l : ℝ, 0 < l ∧ (reduced e w - l • (1 : Small)).PosSemidef ∧
      ((κ * l) • (1 : Small) - reduced e w).PosSemidef := by
  have hh := (connected_iff e w hw).mp hg
  have hf : (spectrum ℝ (reduced e w)).Finite := by
    rw [hh.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  obtain ⟨l,hl,hmin⟩ := hf.isCompact.exists_isMinOn
    ⟨_,hh.isHermitian.eigenvalues_mem_spectrum_real ⟨0,hp⟩⟩ continuous_id.continuousOn
  have hl' := reduced_spectrum_pos e w hh hl
  have hs : IsSelfAdjoint (reduced e w) := hh.isHermitian
  refine ⟨l,hl',Matrix.le_iff.mp ?_,Matrix.le_iff.mp ?_⟩
  · rw [← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum hs]
    intro r hr
    exact hmin hr
  rw [← Algebra.algebraMap_eq_smul_one, le_algebraMap_iff_spectrum_le hs]
  intro r hr
  have hr' := reduced_spectrum_pos e w hh hr
  exact (div_le_iff₀ hl').mp (hκ r ((spectrum_reduced e w hr'.ne').mpr hr) hr' l
    ((spectrum_reduced e w hl'.ne').mpr hl) hl')


include hw hg in
theorem trace_bound {κ l : ℝ} (hl : 0 < l) (hk : 0 < κ)
    (hu : ((κ * l) • (1 : Small) - reduced e w).PosSemidef) :
    (p : ℝ) / l ≤ κ * (pseudoinverse e w hw).trace := by
  have hh := (connected_iff e w hw).mp hg
  have hc := trace_inverse_lower hh (Matrix.PosDef.one (n := Fin p))
    (mul_pos hk hl) hu (1 : Small)
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, inv_one,
    Matrix.trace_one, Fintype.card_fin] at hc
  rw [trace_pseudoinverse e w hw hg, div_le_iff₀ hl]
  rw [div_le_iff₀ (mul_pos hk hl)] at hc
  exact hc.trans_eq (by ring)

/-- Comparing edge weights compares both centered information and
the dimension-scaled upper risk. -/
theorem reduced_mono {a : ι → ℝ} {c : ℝ} (ha : ∀ i, c * w i ≤ a i) :
    (reduced e a - c • reduced e w).PosSemidef := by
  simp only [reduced, design, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro i _
  rw [← sub_smul]
  exact (directionMatrix_posSemidef _).smul (sub_nonneg.mpr (ha i))

theorem chart_error {l : ℝ} (hl : 0 < l)
    (he : (reduced e w - l • (1 : Small)).PosSemidef) (x : E p) :
    ‖chart e w x‖^2 ≤ l⁻¹ * ‖x‖^2 := by
  have hh : (reduced e w).PosDef := by
    simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul hl).add_posSemidef he
  let V := CFC.sqrt (reduced e w)⁻¹
  let z := op V x
  have hm : (op V).adjoint.comp ((op (reduced e w)).comp (op V)) =
      ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [operatorMatrix_rectangular_congruence, op_matrix, show rectangularOperatorMatrix (op V) =
      V from op_matrix _, inverseSqrt_symmetric, inverseSqrt_whitens hh]
    exact (LinearMap.toMatrix_id _).symm
  have h₁ : ⟪z, op (reduced e w) z⟫ = ‖x‖^2 := by
    have hu := congrArg (fun L : E p →L[ℝ] E p => ⟪x,L x⟫) hm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hu
    exact hu
  have hu : PositiveSemidefinite (op (reduced e w) - l • ContinuousLinearMap.id ℝ (E p)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [map_sub, op_matrix, map_smul, show operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) =
      1 from LinearMap.toMatrix_id _]
    exact he
  have hv := hu.2 z
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_sub_right, h₁, real_inner_smul_right, real_inner_self_eq_norm_sq] at hv
  change ‖frame p z‖^2 ≤ _
  rw [frame_norm, ← div_eq_inv_mul, le_div_iff₀ hl, mul_comm]
  exact sub_nonneg.mp hv

theorem chart_surjective (hh : (reduced e w).PosDef) {θ : E (p+1)}
    (hθ : θ ∈ space (p+1)) : ∃ t, chart e w t = θ := by
  let V := CFC.sqrt (reduced e w)⁻¹
  have he : (op V).comp ((op (reduced e w)).comp (op V)) =
      ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [operatorMatrix_comp, operatorMatrix_comp, op_matrix, op_matrix,
      ← Matrix.mul_assoc, inverseSqrt_whitens hh]
    exact (LinearMap.toMatrix_id _).symm
  let x := (frame p).adjoint θ
  refine ⟨op (reduced e w) (op V x),?_⟩
  have hu : op V (op (reduced e w) (op V x)) = x :=
    congrArg (fun L : E p →L[ℝ] E p => L x) he
  exact (congrArg (frame p) hu).trans (frame_right hθ)

end ComparisonGraph
end FormalDP
end
