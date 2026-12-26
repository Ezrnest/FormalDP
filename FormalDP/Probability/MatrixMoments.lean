import FormalDP.LinearAlgebra.Variational
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Matrix.Normed
import FormalDP.LinearAlgebra.Factorization
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Probability / MatrixMoments

Finite-dimensional matrix averages preserve positivity and ellipsoid feasibility.
These results apply to any probability space; no group invariance is assumed.
-/

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP

variable {X n : Type*} [MeasurableSpace X] [Fintype n] {μ : Measure X} [IsProbabilityMeasure μ]
local instance : NormedAddCommGroup (Matrix n n ℝ) := inferInstanceAs (NormedAddCommGroup (n → n → ℝ))
local instance : NormedSpace ℝ (Matrix n n ℝ) := inferInstanceAs (NormedSpace ℝ (n → n → ℝ))

/-- The closed convex cone of positive semidefinite matrices is closed under probability averages. -/
theorem matrix_integral_posSemidef (F : X → Matrix n n ℝ)
    (hi : Integrable F μ) (hF : ∀ᵐ x ∂μ, (F x).PosSemidef) : (∫ x, F x ∂μ).PosSemidef := by
  have hc : Convex ℝ {A : Matrix n n ℝ | A.PosSemidef} := by
    intro A hA B hB a b ha hb hab
    exact (hA.smul ha).add (hB.smul hb)
  have hclosed : IsClosed {A : Matrix n n ℝ | A.PosSemidef} := by
    simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Set.ofPred_and]
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_id
    · simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro v
      exact isClosed_le continuous_const (by fun_prop)
  exact hc.integral_mem hclosed hF hi

omit [IsProbabilityMeasure μ] in

/-- Trace commutes with an integrable finite-dimensional matrix average. -/
theorem matrix_trace_integral (F : X → Matrix n n ℝ) (hi : Integrable F μ) :
    Matrix.trace (∫ x, F x ∂μ) = ∫ x, Matrix.trace (F x) ∂μ := by
  classical
  have he (i j : n) : (∫ x, F x ∂μ) i j = ∫ x, F x i j ∂μ :=
    (congrArg (fun f => f j) (eval_integral (fun i => hi.eval i) i)).trans
      (eval_integral (fun j => (hi.eval i).eval j) j)
  simp only [Matrix.trace, Matrix.diag, he]
  exact (integral_finsetSum _ (fun i _ => (hi.eval i).eval i)).symm


/-- Almost surely positive definite integrable matrices have a positive definite average. -/
theorem matrix_integral_posDef (F : X → Matrix n n ℝ)
    (hi : Integrable F μ) (hF : ∀ᵐ x ∂μ, (F x).PosDef) :
    (∫ x, F x ∂μ).PosDef := by
  classical
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(matrix_integral_posSemidef F hi (hF.mono fun _ h => h.posSemidef)).isHermitian, ?_⟩
  intro v hv
  let L : (n → n → ℝ) →L[ℝ] ℝ :=
    ∑ i, ∑ j, (v i * v j) • ((ContinuousLinearMap.proj j : (n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : (n → n → ℝ) →L[ℝ] (n → ℝ)))
  have hL (A : Matrix n n ℝ) : L A = star v ⬝ᵥ A.mulVec v := by
    let ev : ((n → n → ℝ) →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun φ => φ A, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change ev L = _
    simp only [L, map_sum, map_smul]
    simp [ev, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_assoc]
    rfl
  have hp : ∀ᵐ x ∂μ, 0 < L (F x) := hF.mono fun x hx => by
    rw [hL]
    exact hx.dotProduct_mulVec_pos hv
  have hs : Function.support (fun x => L (F x)) =ᵐ[μ] Set.univ := by
    filter_upwards [hp] with x hx
    change (L (F x) ≠ 0) ↔ True
    exact iff_true_intro hx.ne'
  have hpos : 0 < ∫ x, L (F x) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le)
      (L.integrable_comp hi)).mpr
    rw [measure_congr hs]
    simp
  rw [← hL]
  exact (L.integral_comp_comm hi) ▸ hpos

variable {p : ℕ}

/-- Integrability of the shape and displacement gives integrability of their Schur block. -/
theorem integrable_ellipsoidBlock (Q : X → Matrix (Fin p) (Fin p) ℝ) (v : X → E p)
    (hQ : Integrable Q μ) (hv : Integrable v μ) :
    Integrable (fun x => ellipsoidBlock (Q x) (v x)) μ := by
  apply Integrable.of_eval
  intro i
  apply Integrable.of_eval
  intro j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (hQ.eval i).eval j
    | inr j => exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hv
  | inr i =>
    cases j with
    | inl j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hv
    | inr j => exact integrable_const _

/-- The constant lower-right entry remains one under probability averaging. -/
theorem integral_ellipsoidBlock (Q : X → Matrix (Fin p) (Fin p) ℝ) (v : X → E p)
    (hQ : Integrable Q μ) (hv : Integrable v μ) :
    (∫ x, ellipsoidBlock (Q x) (v x) ∂μ) =
      ellipsoidBlock (∫ x, Q x ∂μ) (∫ x, v x ∂μ) := by
  have hb := integrable_ellipsoidBlock Q v hQ hv
  ext i j
  trans ∫ x, ellipsoidBlock (Q x) (v x) i j ∂μ
  · exact (congrArg (fun f => f j) (eval_integral (fun i => hb.eval i) i)).trans
      (eval_integral (fun j => (hb.eval i).eval j) j)
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact ((congrArg (fun f => f j) (eval_integral (fun i => hQ.eval i) i)).trans
        (eval_integral (fun j => (hQ.eval i).eval j) j)).symm
    | inr j => exact (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hv
  | inr i =>
    cases j with
    | inl j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hv
    | inr j => simp [ellipsoidBlock]

/-- Averaging positive definite ellipsoids preserves feasibility. -/
theorem ellipsoid_bound_integral (Q : X → Matrix (Fin p) (Fin p) ℝ) (v : X → E p)
    (hQ : Integrable Q μ) (hv : Integrable v μ)
    (hpos : ∀ᵐ x ∂μ, (Q x).PosDef)
    (hbound : ∀ᵐ x ∂μ, ⟪v x, (operatorMatrix p).symm (Q x)⁻¹ (v x)⟫ ≤ 1) :
    ⟪∫ x, v x ∂μ, (operatorMatrix p).symm (∫ x, Q x ∂μ)⁻¹ (∫ x, v x ∂μ)⟫ ≤ 1 := by
  apply (ellipsoidBlock_posSemidef_iff _ (matrix_integral_posDef Q hQ hpos) _).mp
  rw [← integral_ellipsoidBlock Q v hQ hv]
  apply matrix_integral_posSemidef _ (integrable_ellipsoidBlock Q v hQ hv)
  filter_upwards [hpos, hbound] with x hx hb
  exact (ellipsoidBlock_posSemidef_iff _ hx _).mpr hb

/-- All input pairs remain feasible after averaging an integrable family of influences. -/
theorem ellipsoid_diameter_integral {Y : Type*}
    (Q : X → Matrix (Fin p) (Fin p) ℝ) (ψ : X → Y → E p)
    (hQ : Integrable Q μ) (hψ : ∀ y, Integrable (fun x => ψ x y) μ)
    (hpos : ∀ᵐ x ∂μ, (Q x).PosDef)
    (hd : ∀ y z, ∀ᵐ x ∂μ,
      ⟪ψ x y - ψ x z, (operatorMatrix p).symm (Q x)⁻¹ (ψ x y - ψ x z)⟫ ≤ 1) :
    ∀ y z, ⟪(∫ x, ψ x y ∂μ) - ∫ x, ψ x z ∂μ,
      (operatorMatrix p).symm (∫ x, Q x ∂μ)⁻¹
        ((∫ x, ψ x y ∂μ) - ∫ x, ψ x z ∂μ)⟫ ≤ 1 := by
  intro y z
  simpa only [integral_sub (hψ y) (hψ z)] using
    ellipsoid_bound_integral Q (fun x => ψ x y - ψ x z) hQ
      ((hψ y).sub (hψ z)) hpos (hd y z)
end FormalDP
end

section

/-! Prior averaging without selecting a measurable Gram witness. The Loewner
lower envelope of a continuous concave map on a compact convex set is closed convex. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
open MeasureTheory
namespace FormalDP
variable {d p : ℕ}

local instance : ContinuousENorm (Matrix (Fin p) (Fin p) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-- All matrices dominated by some information matrix from the same feasible set. -/
def informationLowerEnvelope (K : Set (Matrix (Fin d) (Fin d) ℝ))
    (F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin p) (Fin p) ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ) := {A | ∃ J ∈ K, (F J - A).PosSemidef}

/-- Compact witnesses make the information envelope closed, despite its unbounded
negative directions. -/
theorem informationLowerEnvelope_isClosed
    (K : Set (Matrix (Fin d) (Fin d) ℝ)) (hK : IsCompact K)
    (F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (hF : ContinuousOn F K) : IsClosed (informationLowerEnvelope K F) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : IsClosed {z : Matrix (Fin p) (Fin p) ℝ × K | (F z.2.val - z.1).PosSemidef} :=
    matrix_posSemidef_isClosed.preimage
      ((hF.restrict.comp continuous_snd).sub continuous_fst)
  have hi := isClosedMap_fst_of_compactSpace _ hc
  convert hi using 1
  ext A
  simp only [informationLowerEnvelope, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Subtype.exists]
  aesop

/-- Loewner concavity is exactly what keeps the same feasible family after convex averaging. -/
theorem informationLowerEnvelope_convex
    (K : Set (Matrix (Fin d) (Fin d) ℝ)) (hK : Convex ℝ K)
    (F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (hF : ∀ J ∈ K, ∀ L ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (F (a • J + b • L) - (a • F J + b • F L)).PosSemidef) :
    Convex ℝ (informationLowerEnvelope K F) := by
  rintro A ⟨J, hJ, hJA⟩ B ⟨L, hL, hLB⟩ a b ha hb hab
  refine ⟨a • J + b • L, hK hJ hL ha hb hab, ?_⟩
  have h := (hF J hJ L hL a b ha hb hab).add ((hJA.smul ha).add (hLB.smul hb))
  convert h using 1
  simp only [smul_sub]
  abel

/-- Positive measurable information dominated by a compact continuous family is
integrable under every finite measure. No witness measurability is needed. -/
theorem integrable_of_compact_information_domination {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsFiniteMeasure π]
    (K : Set (Matrix (Fin d) (Fin d) ℝ)) (hK : IsCompact K)
    (F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin p) (Fin p) ℝ) (hF : ContinuousOn F K)
    (I : Ω → Matrix (Fin p) (Fin p) ℝ) (hI : AEStronglyMeasurable I π)
    (hpos : ∀ᵐ θ ∂π, (I θ).PosSemidef)
    (hbound : ∀ᵐ θ ∂π, ∃ J ∈ K, (F J - I θ).PosSemidef) : Integrable I π := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  apply Integrable.of_bound hI C
  filter_upwards [hpos, hbound] with θ hθ hb
  obtain ⟨J, hJ, hJI⟩ := hb
  exact (posSemidef_norm_le_of_difference hθ hJI).trans (hC J hJ)

/-- Integrable information can be averaged into one feasible witness without any
measurability assumption on the pointwise witness choices. -/
theorem integral_dominated_by_concave_information {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π]
    (K : Set (Matrix (Fin d) (Fin d) ℝ)) (hK : IsCompact K) (hKc : Convex ℝ K)
    (F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (hFc : ContinuousOn F K)
    (hF : ∀ J ∈ K, ∀ L ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (F (a • J + b • L) - (a • F J + b • F L)).PosSemidef)
    (I : Ω → Matrix (Fin p) (Fin p) ℝ) (hI : Integrable I π)
    (hbound : ∀ᵐ θ ∂π, ∃ J ∈ K, (F J - I θ).PosSemidef) :
    ∃ J ∈ K, (F J - ∫ θ, I θ ∂π).PosSemidef :=
  (informationLowerEnvelope_convex K hKc F hF).integral_mem
    (informationLowerEnvelope_isClosed K hK F hFc) hbound hI

end FormalDP
end

end
