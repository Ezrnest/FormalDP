import FormalDP.LinearAlgebra.InformationAllocation
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Measurable information allocations

The range inverse is allowed to jump when the rank changes. Its defining
equations give a closed graph with an injective first projection.
-/
noncomputable section
open MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
namespace FormalDP
variable {p : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

private def inverseGraph (p : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ) :=
  {z | z.1 * z.2 * z.1 = z.1 ∧ z.2 * z.1 * z.2 = z.2 ∧ z.1 * z.2 = z.2 * z.1}

private theorem inverseGraph_closed : IsClosed (inverseGraph p) :=
  (isClosed_eq ((continuous_fst.mul continuous_snd).mul continuous_fst) continuous_fst).inter
    ((isClosed_eq ((continuous_snd.mul continuous_fst).mul continuous_snd) continuous_snd).inter
      (isClosed_eq (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst)))

private theorem inverseGraph_injective :
    Function.Injective (fun z : inverseGraph p => z.val.1) := by
  rintro ⟨⟨J,U⟩, hU⟩ ⟨⟨K,V⟩, hV⟩ (he : J = K)
  subst K
  change J * U * J = J ∧ U * J * U = U ∧ J * U = U * J at hU
  change J * V * J = J ∧ V * J * V = V ∧ J * V = V * J at hV
  have he : J * U = J * V := by
    calc
      J * U = U * J := hU.2.2
      _ = U * (J * V * J) := by rw [hV.1]
      _ = J * U * J * V := by rw [hU.2.2, Matrix.mul_assoc J V, ← hV.2.2, Matrix.mul_assoc,
        Matrix.mul_assoc U]
      _ = _ := by rw [hU.1]
  have h : U = V := by
    calc
      U = U * J * U := hU.2.1.symm
      _ = V * J * U := by rw [← hU.2.2, ← hV.2.2, he]
      _ = V * J * V := by rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc]
      _ = V := hV.2.1
  subst V
  rfl

variable {Θ : Type*} [MeasurableSpace Θ] {J A : Θ → Matrix (Fin p) (Fin p) ℝ}

private theorem stronglyMeasurable_of_graph (hm : StronglyMeasurable J)
    (s : Set (Mat × Mat)) (hc : IsClosed s)
    (hinj : Function.Injective (fun z : s => z.val.1))
    (hg : ∀ θ, (J θ, A θ) ∈ s) : StronglyMeasurable A := by
  letI : MeasurableSpace Mat := borel Mat
  letI : BorelSpace Mat := ⟨rfl⟩
  letI : PolishSpace Mat := inferInstanceAs (PolishSpace (Fin p → Fin p → ℝ))
  letI : PolishSpace s := hc.polishSpace
  let g : Θ → s := fun θ => ⟨(J θ, A θ), hg θ⟩
  have hf : Continuous (fun z : s => z.val.1) := continuous_fst.comp continuous_subtypeVal
  have h : Measurable g := (hf.measurableEmbedding hinj).measurable_comp_iff.mp hm.measurable
  exact (measurable_snd.comp (measurable_subtypeVal.comp h)).stronglyMeasurable

/-- Measurability of Moore–Penrose inversion on arbitrary measurable PSD
fields. Changing rank does not require a fixed support subspace. -/
theorem rangeInverse_stronglyMeasurable (hJ : ∀ θ, (J θ).PosSemidef)
    (hm : StronglyMeasurable J) :
    StronglyMeasurable (fun θ => rangeInverse (hJ θ).isHermitian) := by
  apply stronglyMeasurable_of_graph hm (inverseGraph p) inverseGraph_closed inverseGraph_injective
  intro θ
  exact ⟨self_mul_rangeInverse_mul_self _, rangeInverse_mul_self_mul_rangeInverse _,
    rangeInverse_commute _⟩

private theorem closed_psd : IsClosed {A : Mat | A.PosSemidef} := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Set.ofPred_and]
  apply IsClosed.inter (isClosed_eq continuous_id.matrix_conjTranspose continuous_id)
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_le continuous_const
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

theorem informationSqrt_stronglyMeasurable (hJ : ∀ θ, (J θ).PosSemidef)
    (hm : StronglyMeasurable J) : StronglyMeasurable (fun θ => CFC.sqrt (J θ)) := by
  let s : Set (Mat × Mat) := {z | z.2.PosSemidef ∧ z.2 * z.2 = z.1}
  have hc : IsClosed s := (closed_psd.preimage continuous_snd).inter
    (isClosed_eq (continuous_snd.mul continuous_snd) continuous_fst)
  apply stronglyMeasurable_of_graph hm s hc
  · rintro ⟨⟨J,U⟩, hU⟩ ⟨⟨K,V⟩, hV⟩ (he : J = K)
    subst K
    change U.PosSemidef ∧ U * U = J at hU
    change V.PosSemidef ∧ V * V = J at hV
    have hu : U = V := by
      calc
        U = CFC.sqrt (U * U) := (CFC.sqrt_mul_self U hU.1.nonneg).symm
        _ = CFC.sqrt (V * V) := by rw [hU.2, hV.2]
        _ = V := CFC.sqrt_mul_self V hV.1.nonneg
    subst V
    rfl
  · intro θ
    exact ⟨Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
      CFC.sqrt_mul_sqrt_self _ (hJ θ).nonneg⟩

/-- The canonical allocation in III.3 is measurable for measurable raw and
projected information fields, without a lower bound on nonzero eigenvalues. -/
theorem informationAllocation_stronglyMeasurable (hJ : ∀ θ, (J θ).PosSemidef)
    (hm : StronglyMeasurable J) (ha : StronglyMeasurable A) :
    StronglyMeasurable (fun θ => informationAllocation (hJ θ) (A θ)) := by
  have h := (informationSqrt_stronglyMeasurable hJ hm).mul
    (rangeInverse_stronglyMeasurable hJ hm)
  exact (h.mul ha).mul (continuous_id.matrix_conjTranspose.comp_stronglyMeasurable h)

end FormalDP
end
