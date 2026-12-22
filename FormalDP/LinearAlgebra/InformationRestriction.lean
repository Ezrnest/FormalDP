import FormalDP.LinearAlgebra.KyFan

/-!
# Restricting the whitened information trace

A pullback by a rectangular matrix cannot increase the whitened
trace of a contribution below the raw information. We identify the
equality condition and obtain invariance under changes of coordinates
without requiring positive definite information.
-/

noncomputable section
open scoped Matrix MatrixOrder
namespace FormalDP
open Matrix
variable {p r : ℕ} {J A : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.PosSemidef) (hA : A.PosSemidef) (hJA : (J - A).PosSemidef)
    (C : Matrix (Fin p) (Fin r) ℝ)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

/-- The trace of the canonical supported information allocation. -/
def informationTrace (hJ : J.PosSemidef) (A : Mat) :=
  Matrix.trace (rangeInverse hJ.isHermitian * A)

private theorem projected_trace {B P : Mat} (hb : B.PosSemidef)
    (hp : P.IsHermitian) (he : P * P = P) :
    Matrix.trace (B * P) ≤ B.trace ∧ (Matrix.trace (B * P) = B.trace ↔ P * B = B) := by
  refine ⟨by simpa only [mul_one] using trace_mul_mono_right hb (projection_bounds hp he).2,
    ?_,fun h => by rw [Matrix.trace_mul_comm,h]⟩
  intro h
  let L : Mat := 1 - P
  have hl : L.IsHermitian := isHermitian_one.sub hp
  have hi : L * L = L := by
    unfold L
    rw [sub_mul,one_mul,mul_sub,mul_one,he,sub_self,sub_zero]
  have hs := hb.conjTranspose_mul_mul_same L
  have hz : Lᴴ * B * L = 0 := by
    apply hs.trace_eq_zero_iff.mp
    rw [hl.eq,Matrix.trace_mul_cycle,hi,Matrix.trace_mul_comm]
    unfold L
    rw [mul_sub,mul_one,Matrix.trace_sub,h,sub_self]
  have hx : CFC.sqrt B * L = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc Lᴴ,CFC.sqrt_mul_sqrt_self B hb.nonneg]
    exact hz
  have hu := congrArg (CFC.sqrt B * ·) hx
  rw [← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self B hb.nonneg,mul_zero] at hu
  have hu' := congrArg Matrix.conjTranspose hu
  rw [conjTranspose_mul,hl.eq,hb.isHermitian.eq,conjTranspose_zero] at hu'
  unfold L at hu'
  rw [sub_mul,one_mul] at hu'
  exact (sub_eq_zero.mp hu').symm

/-- The image of the design in the raw square-root coordinates. -/
def restrictionProjection (hJ : J.PosSemidef) (C : Matrix (Fin p) (Fin r) ℝ) :=
  let V := CFC.sqrt J * C
  V * rangeInverse (hJ.conjTranspose_mul_mul_same C).isHermitian * Vᴴ

include hJ in
private theorem restriction_gram :
    (CFC.sqrt J * C)ᴴ * (CFC.sqrt J * C) = Cᴴ * J * C := by
  rw [conjTranspose_mul,(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)).isHermitian.eq,
    ← Matrix.mul_assoc,Matrix.mul_assoc Cᴴ,CFC.sqrt_mul_sqrt_self J hJ.nonneg]

theorem restrictionProjection_spec :
    let P := restrictionProjection hJ C
    P.IsHermitian ∧ P * P = P := by
  let V := CFC.sqrt J * C
  let W := rangeInverse (hJ.conjTranspose_mul_mul_same C).isHermitian
  have hv : Vᴴ * V = Cᴴ * J * C := restriction_gram hJ C
  have he : W * (Cᴴ * J * C) * W = W :=
    rangeInverse_mul_self_mul_rangeInverse (hJ.conjTranspose_mul_mul_same C).isHermitian
  change (V * W * Vᴴ).IsHermitian ∧ V * W * Vᴴ * (V * W * Vᴴ) = V * W * Vᴴ
  constructor
  · exact (rangeInverse_posSemidef (hJ.conjTranspose_mul_mul_same C)).mul_mul_conjTranspose_same V
      |>.isHermitian
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (V * W) Vᴴ V,hv,
    Matrix.mul_assoc V W, Matrix.mul_assoc V,he]

include hA hJA in
theorem informationTrace_pullback :
    informationTrace (hJ.conjTranspose_mul_mul_same C) (Cᴴ * A * C) =
      Matrix.trace (informationAllocation hJ A * restrictionProjection hJ C) := by
  let R := CFC.sqrt J
  let V := R * C
  let B := informationAllocation hJ A
  let W := rangeInverse (hJ.conjTranspose_mul_mul_same C).isHermitian
  have hr : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)).isHermitian
  have ha : R * B * R = A := (informationAllocation_spec hJ hA hJA).2.2.1
  have he : Cᴴ * A * C = Vᴴ * B * V := by
    unfold V
    rw [conjTranspose_mul,hr.eq,← ha]
    simp only [Matrix.mul_assoc]
  change Matrix.trace (W * (Cᴴ * A * C)) = Matrix.trace (B * (V * W * Vᴴ))
  rw [he,Matrix.mul_assoc Vᴴ B V,← Matrix.mul_assoc W Vᴴ (B * V),Matrix.trace_mul_comm (W * Vᴴ)]
  simp only [Matrix.mul_assoc]

theorem restrictionProjection_fix :
    restrictionProjection hJ C * (CFC.sqrt J * C) = CFC.sqrt J * C := by
  let V := CFC.sqrt J * C
  let W := rangeInverse (hJ.conjTranspose_mul_mul_same C).isHermitian
  let P := restrictionProjection hJ C
  have he : Vᴴ * P * V = Vᴴ * V := by
    change Vᴴ * (V * W * Vᴴ) * V = Vᴴ * V
    rw [← Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc Vᴴ,
      Matrix.mul_assoc ((Vᴴ * V) * W),show Vᴴ * V = _ from restriction_gram hJ C]
    exact self_mul_rangeInverse_mul_self _
  have hx : (P * V - V)ᴴ * (P * V - V) = 0 := by
    have hu : Vᴴ * (P * V - V) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc,he,sub_self]
    have hs : P.IsHermitian := (restrictionProjection_spec hJ C).1
    rw [Matrix.conjTranspose_sub,conjTranspose_mul,hs.eq,Matrix.sub_mul,hu,sub_zero,
      Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ P P,
      show P * P = P from (restrictionProjection_spec hJ C).2,sub_self]
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hx)

include hA hJA

theorem informationTrace_restrict :
    informationTrace (hJ.conjTranspose_mul_mul_same C) (Cᴴ * A * C) ≤ informationTrace hJ A := by
  obtain ⟨hb,_,_,ht⟩ := informationAllocation_spec hJ hA hJA
  obtain ⟨hp,he⟩ := restrictionProjection_spec hJ C
  rw [informationTrace_pullback hJ hA hJA C]
  exact (projected_trace hb hp he).1.trans_eq ht

theorem informationTrace_restrict_eq_iff :
    informationTrace (hJ.conjTranspose_mul_mul_same C) (Cᴴ * A * C) = informationTrace hJ A ↔
      restrictionProjection hJ C * informationAllocation hJ A = informationAllocation hJ A := by
  obtain ⟨hb,_,_,ht⟩ := informationAllocation_spec hJ hA hJA
  obtain ⟨hp,he⟩ := restrictionProjection_spec hJ C
  rw [informationTrace_pullback hJ hA hJA C,show informationTrace hJ A = _ from ht.symm]
  exact (projected_trace hb hp he).2

/-- Equality holds exactly when every column of the contribution is
in the image of the raw information applied to the restricted directions. -/
theorem informationTrace_restrict_eq_iff_factor :
    informationTrace (hJ.conjTranspose_mul_mul_same C) (Cᴴ * A * C) = informationTrace hJ A ↔
      ∃ D : Matrix (Fin r) (Fin p) ℝ, J * C * D = A := by
  rw [informationTrace_restrict_eq_iff hJ hA hJA C]
  let R := CFC.sqrt J
  let V := R * C
  let W := rangeInverse (hJ.conjTranspose_mul_mul_same C).isHermitian
  let B := informationAllocation hJ A
  have hv : R * V = J * C := by
    unfold V R
    rw [← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self _ hJ.nonneg]
  constructor
  · intro h
    refine ⟨W * (Vᴴ * (B * R)),?_⟩
    calc
      _ = R * (restrictionProjection hJ C * B) * R := by
        rw [← hv]
        change R * V * (W * (Vᴴ * (B * R))) = R * (V * W * Vᴴ * B) * R
        simp only [Matrix.mul_assoc]
      _ = R * B * R := by rw [show restrictionProjection hJ C * B = B from h]
      _ = A := (informationAllocation_spec hJ hA hJA).2.2.1
  · rintro ⟨D,hd⟩
    let L := R * rangeInverse hJ.isHermitian
    have hl : L * J = R := by
      unfold L
      rw [Matrix.mul_assoc,← rangeInverse_commute]
      exact informationSqrt_mul_projection hJ
    have hb : B = V * D * Lᴴ := by
      change L * A * Lᴴ = R * C * D * Lᴴ
      rw [← hd,← Matrix.mul_assoc L,← Matrix.mul_assoc L,hl]
    change restrictionProjection hJ C * B = B
    rw [hb,← Matrix.mul_assoc (restrictionProjection hJ C),
      ← Matrix.mul_assoc (restrictionProjection hJ C),
      show restrictionProjection hJ C * V = V from restrictionProjection_fix hJ C]

/-- Sufficient recovery of the raw information subspace. This includes
arbitrary invertible changes of parameter, with no rank requirement on J. -/
theorem informationTrace_recover (D : Matrix (Fin r) (Fin p) ℝ) (hd : J * (C * D) = J) :
    informationTrace (hJ.conjTranspose_mul_mul_same C) (Cᴴ * A * C) = informationTrace hJ A := by
  refine le_antisymm (informationTrace_restrict hJ hA hJA C) ?_
  have hle := hJA.conjTranspose_mul_mul_same C
  rw [Matrix.mul_sub,Matrix.sub_mul] at hle
  have hh := informationTrace_restrict (hJ.conjTranspose_mul_mul_same C)
    (hA.conjTranspose_mul_mul_same C) hle D
  have eq {B : Mat} (hb : B.PosSemidef) (h : B * (C * D) = B) :
      Dᴴ * (Cᴴ * B * C) * D = B := by
    have h' := congrArg Matrix.conjTranspose h
    rw [conjTranspose_mul,hb.isHermitian.eq] at h'
    rw [Matrix.mul_assoc,Matrix.mul_assoc (Cᴴ * B),Matrix.mul_assoc Cᴴ, h,
      ← Matrix.mul_assoc, ← conjTranspose_mul, h']
  have hj := eq hJ hd
  have ha := eq hA (posSemidef_mul_eq_self_of_le hA hJA hd)
  unfold informationTrace at *
  rw [ha,rangeInverse_congr _ hJ.isHermitian hj] at hh
  exact hh

/-- A.2 is unchanged by any invertible congruence, even when J is singular. -/
theorem informationTrace_invariant (L : Mat) (hL : IsUnit L) :
    informationTrace (hJ.conjTranspose_mul_mul_same L) (Lᴴ * A * L) =
      informationTrace hJ A :=
  informationTrace_recover hJ hA hJA L L⁻¹
    (by rw [Matrix.mul_nonsing_inv _ (L.isUnit_iff_isUnit_det.mp hL),mul_one])

end FormalDP
end
