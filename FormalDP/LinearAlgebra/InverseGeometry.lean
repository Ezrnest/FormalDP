import FormalDP.LinearAlgebra.InverseLoss
import Mathlib.Tactic.Module

/-!
# LinearAlgebra / InverseGeometry

Convexity and positive definite approximation extend inverse loss to singular information.
-/

section

/-! Convexity of the inverse-information loss, including singular endpoints by regularization. -/
noncomputable section
open scoped ENNReal
namespace FormalDP
variable {p : ℕ}

theorem posDef_convexCombination {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : (a • A + b • B).PosDef := by
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by linarith
    simpa [← ha0, hb1] using hB
  · exact (hA.smul ha0).add_posSemidef (hB.posSemidef.smul hb)

/-- Exact sum of PSD quadratic residuals behind matrix inverse convexity. -/
theorem inverse_convexCombination_decomposition {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let C := a • A + b • B
    a • A⁻¹ + b • B⁻¹ - C⁻¹ =
      a • ((A⁻¹ - C⁻¹) * A * (A⁻¹ - C⁻¹)) +
        b • ((B⁻¹ - C⁻¹) * B * (B⁻¹ - C⁻¹)) := by
  dsimp only
  let C := a • A + b • B
  change a • A⁻¹ + b • B⁻¹ - C⁻¹ = _
  letI := hA.isUnit.invertible
  letI := hB.isUnit.invertible
  letI := (posDef_convexCombination hA hB ha hb hab).isUnit.invertible
  have hlast : a • (C⁻¹ * A * C⁻¹) + b • (C⁻¹ * B * C⁻¹) = C⁻¹ := by
    calc
      _ = C⁻¹ * (a • A + b • B) * C⁻¹ := by simp [mul_add, add_mul]
      _ = C⁻¹ := by change C⁻¹ * C * C⁻¹ = C⁻¹; simp [C]
  change a • A⁻¹ + b • B⁻¹ - C⁻¹ =
    a • ((A⁻¹ - C⁻¹) * A * (A⁻¹ - C⁻¹)) +
      b • ((B⁻¹ - C⁻¹) * B * (B⁻¹ - C⁻¹))
  simp only [sub_mul, mul_sub, Matrix.mul_assoc, Matrix.inv_mul_of_invertible,
    Matrix.mul_inv_of_invertible, Matrix.one_mul, Matrix.mul_one]
  have hs : a • C⁻¹ + b • C⁻¹ = C⁻¹ := by rw [← add_smul, hab, one_smul]
  simp only [Matrix.mul_assoc] at hlast
  calc
    _ = a • A⁻¹ + b • B⁻¹ - (2 : ℝ) • (a • C⁻¹ + b • C⁻¹) +
        (a • (C⁻¹ * (A * C⁻¹)) + b • (C⁻¹ * (B * C⁻¹))) := by
      rw [hs, hlast]
      module
    _ = _ := by module
/-- Matrix inverse convexity in the Loewner order, without a commutativity assumption. -/
theorem inverse_convexCombination {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • A⁻¹ + b • B⁻¹ - (a • A + b • B)⁻¹).PosSemidef := by
  let C := a • A + b • B
  have hC := posDef_convexCombination hA hB ha hb hab
  have hDA := hA.inv.isHermitian.sub hC.inv.isHermitian
  have hDB := hB.inv.isHermitian.sub hC.inv.isHermitian
  have h₁ := hA.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - C⁻¹)
  have h₂ := hB.posSemidef.conjTranspose_mul_mul_same (B⁻¹ - C⁻¹)
  rw [hDA.eq] at h₁
  rw [hDB.eq] at h₂
  rw [inverse_convexCombination_decomposition hA hB ha hb hab]
  exact (h₁.smul ha).add (h₂.smul hb)

theorem finiteInverseLoss_convexCombination {W A B : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hA : A.PosDef) (hB : B.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    finiteInverseLoss W (a • A + b • B) ≤
      a * finiteInverseLoss W A + b * finiteInverseLoss W B := by
  have ht := trace_mul_mono_right hW (inverse_convexCombination hA hB ha hb hab)
  simpa [finiteInverseLoss, mul_add, Matrix.trace_add, Matrix.trace_smul] using ht

theorem finiteInverseLoss_convexOn {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) : ConvexOn ℝ {J | J.PosDef} (finiteInverseLoss W) := by
  constructor
  · intro A hA B hB a b ha hb hab
    exact posDef_convexCombination hA hB ha hb hab
  · intro A hA B hB a b ha hb hab
    exact finiteInverseLoss_convexCombination hW hA hB ha hb hab

theorem regularizedInformation_convexCombination (A B : Matrix (Fin p) (Fin p) ℝ)
    {a b : ℝ} (hab : a + b = 1) (t : ℝ) :
    regularizedInformation (a • A + b • B) t =
      a • regularizedInformation A t + b • regularizedInformation B t := by
  have hs : a • (t • (1 : Matrix (Fin p) (Fin p) ℝ)) + b • (t • 1) = t • 1 := by
    rw [← add_smul, hab, one_smul]
  unfold regularizedInformation
  rw [smul_add, smul_add, add_add_add_comm, hs]

theorem regularizedInverseLoss_convexCombination {W A B : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t) :
    regularizedInverseLoss W (a • A + b • B) t ≤
      a * regularizedInverseLoss W A t + b * regularizedInverseLoss W B t := by
  unfold regularizedInverseLoss
  rw [regularizedInformation_convexCombination A B hab t]
  exact finiteInverseLoss_convexCombination hW
    (regularizedInformation_posDef hA ht) (regularizedInformation_posDef hB ht) ha hb hab
/-- Convexity survives singular matrices and infinite losses, including zero coefficients. -/
theorem extendedInverseLoss_convexCombination {W A B : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    extendedInverseLoss W (a • A + b • B) ≤
      ENNReal.ofReal a * extendedInverseLoss W A +
        ENNReal.ofReal b * extendedInverseLoss W B := by
  apply iSup_le
  intro t
  calc
    _ ≤ ENNReal.ofReal (a * regularizedInverseLoss W A t +
        b * regularizedInverseLoss W B t) := ENNReal.ofReal_le_ofReal
      (regularizedInverseLoss_convexCombination hW hA hB ha hb hab t.property)
    _ = ENNReal.ofReal a * ENNReal.ofReal (regularizedInverseLoss W A t) +
        ENNReal.ofReal b * ENNReal.ofReal (regularizedInverseLoss W B t) := by
      rw [ENNReal.ofReal_add
        (mul_nonneg ha (regularizedInverseLoss_nonneg hW hA t.property))
        (mul_nonneg hb (regularizedInverseLoss_nonneg hW hB t.property)),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    _ ≤ _ := add_le_add
      (mul_le_mul' le_rfl (regularizedInverseLoss_le_extended W A t.property))
      (mul_le_mul' le_rfl (regularizedInverseLoss_le_extended W B t.property))
/-- Every extended-loss sublevel set inside the PSD cone is convex. -/
theorem extendedInverseLoss_sublevel_convex {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (c : ℝ≥0∞) :
    Convex ℝ {J | J.PosSemidef ∧ extendedInverseLoss W J ≤ c} := by
  intro A hA B hB a b ha hb hab
  refine ⟨(hA.1.smul ha).add (hB.1.smul hb), ?_⟩
  calc
    _ ≤ ENNReal.ofReal a * extendedInverseLoss W A +
        ENNReal.ofReal b * extendedInverseLoss W B :=
      extendedInverseLoss_convexCombination hW hA.1 hB.1 ha hb hab
    _ ≤ ENNReal.ofReal a * c + ENNReal.ofReal b * c :=
      add_le_add (mul_le_mul' le_rfl hA.2) (mul_le_mul' le_rfl hB.2)
    _ = c := by rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab]; simp

/-- The information matrices with finite loss form a convex subset of the PSD cone. -/
theorem extendedInverseLoss_finiteDomain_convex {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) :
    Convex ℝ {J | J.PosSemidef ∧ extendedInverseLoss W J ≠ ⊤} := by
  intro A hA B hB a b ha hb hab
  refine ⟨(hA.1.smul ha).add (hB.1.smul hb), ?_⟩
  apply ne_top_of_le_ne_top _ (extendedInverseLoss_convexCombination hW hA.1 hB.1 ha hb hab)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.2,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.2⟩
end FormalDP
end

end

section

/-! Positive definite information approximates finite singular inverse-loss targets
inside a convex feasible region. This is the interior step of near-optimal attainment. -/
noncomputable section
open Filter
open scoped Topology ENNReal
namespace FormalDP
variable {p : ℕ}

/-- A finite-loss target can be perturbed towards any positive feasible matrix with
arbitrarily small loss increase; no invertibility of the original target is needed. -/
theorem exists_posDef_near_loss {W A B : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hA : A.PosSemidef) (hB : B.PosDef)
    (hfinite : extendedInverseLoss W A ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ((1 - t) • A + t • B).PosDef ∧
      finiteInverseLoss W ((1 - t) • A + t • B) < (extendedInverseLoss W A).toReal + ε := by
  let a := (extendedInverseLoss W A).toReal
  let b := (extendedInverseLoss W B).toReal
  have ht : Tendsto (fun t : ℝ => (1 - t) * a + t * b) (𝓝 0) (𝓝 a) := by
    have h : Continuous (fun t : ℝ => (1 - t) * a + t * b) := by fun_prop
    simpa using h.tendsto 0
  have he := ht.eventually (eventually_lt_nhds (lt_add_of_pos_right a hε))
  have hex : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 ∧ (1 - t) * a + t * b < a + ε := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
      he.filter_mono nhdsWithin_le_nhds] with t ht0 ht1 ht2
    exact ⟨ht0, ht1, ht2⟩
  obtain ⟨t, ht0, ht1, hnear⟩ := hex.exists
  have hpos := Matrix.PosDef.posSemidef_add (hA.smul (sub_nonneg.mpr ht1.le)) (hB.smul ht0)
  refine ⟨t, ht0, ht1, hpos, ?_⟩
  have hb := extendedInverseLoss_convexCombination hW hA hB.posSemidef
    (sub_nonneg.mpr ht1.le) ht0.le (by ring : (1 - t) + t = 1)
  rw [extendedInverseLoss_eq_finite hW hpos] at hb
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (extendedInverseLoss_ne_top hW hB)⟩) hb
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (extendedInverseLoss_ne_top hW hB))] at hr
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW hpos),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le), ENNReal.toReal_ofReal ht0.le] at hr
  exact hr.trans_lt hnear
end FormalDP
end

end

section

/-! Strict convexity and strict order monotonicity of positive-weight inverse
loss. These are properties of information matrices, not of their statistics. -/
noncomputable section
open scoped Matrix
namespace FormalDP
variable {p : ℕ}

/-- A nonzero Hermitian residual cannot vanish in a positive quadratic form. -/
theorem hermitian_congruence_ne_zero {A D : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hD : D.IsHermitian) (hD0 : D ≠ 0) : D * A * D ≠ 0 := by
  have hd : (D * D).PosSemidef := by
    simpa only [hD.eq] using Matrix.posSemidef_conjTranspose_mul_self D
  have hd0 : D * D ≠ 0 := by
    simpa only [hD.eq] using (mt Matrix.conjTranspose_mul_self_eq_zero.mp hD0)
  have ht := trace_mul_pos_of_posDef hd hd0 hA
  have he : Matrix.trace (D * A * D) = Matrix.trace (D * D * A) := by
    rw [Matrix.trace_mul_comm (D * A) D, Matrix.mul_assoc]
  intro hz
  rw [← he, hz, Matrix.trace_zero] at ht
  exact lt_irrefl _ ht

/-- Positive weights make the inverse loss strictly convex for distinct
positive information matrices and strictly positive mixture coefficients. -/
theorem finiteInverseLoss_strict_convexCombination
    {W A B : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef) (hA : A.PosDef) (hB : B.PosDef)
    (hne : A ≠ B) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    finiteInverseLoss W (a • A + b • B) <
      a * finiteInverseLoss W A + b * finiteInverseLoss W B := by
  let C := a • A + b • B
  have hC : C.PosDef := posDef_convexCombination hA hB ha.le hb.le hab
  have hCA : C ≠ A := by
    intro he
    have hz : b • (B - A) = 0 := by
      have he' : a • A + b • B = A := he
      calc
        b • (B - A) = a • A + b • B - (a + b) • A := by module
        _ = 0 := by rw [hab, one_smul, he', sub_self]
    have hba : B - A = 0 := (smul_eq_zero.mp hz).resolve_left hb.ne'
    exact hne (sub_eq_zero.mp hba).symm
  have hi : A⁻¹ - C⁻¹ ≠ 0 := by
    intro hz
    have he := congrArg (fun J : Matrix (Fin p) (Fin p) ℝ => J⁻¹) (sub_eq_zero.mp hz)
    haveI := hA.isUnit.invertible
    haveI := hC.isUnit.invertible
    simp only [Matrix.inv_inv_of_invertible] at he
    exact hCA he.symm
  have hDA := hA.inv.isHermitian.sub hC.inv.isHermitian
  have hDB := hB.inv.isHermitian.sub hC.inv.isHermitian
  have hPA : ((A⁻¹ - C⁻¹) * A * (A⁻¹ - C⁻¹)).PosSemidef := by
    simpa only [hDA.eq] using hA.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - C⁻¹)
  have hPB : ((B⁻¹ - C⁻¹) * B * (B⁻¹ - C⁻¹)).PosSemidef := by
    simpa only [hDB.eq] using hB.posSemidef.conjTranspose_mul_mul_same (B⁻¹ - C⁻¹)
  have hta : 0 < Matrix.trace (W * ((A⁻¹ - C⁻¹) * A * (A⁻¹ - C⁻¹))) := by
    rw [Matrix.trace_mul_comm]
    exact trace_mul_pos_of_posDef hPA (hermitian_congruence_ne_zero hA hDA hi) hW
  have htb := trace_mul_nonneg hW.posSemidef hPB
  have he := congrArg (fun J => Matrix.trace (W * J))
    (inverse_convexCombination_decomposition hA hB ha.le hb.le hab)
  change Matrix.trace (W * (a • A⁻¹ + b • B⁻¹ - C⁻¹)) =
    Matrix.trace (W * (a • ((A⁻¹ - C⁻¹) * A * (A⁻¹ - C⁻¹)) +
      b • ((B⁻¹ - C⁻¹) * B * (B⁻¹ - C⁻¹)))) at he
  have lin (X Y : Matrix (Fin p) (Fin p) ℝ) :
      Matrix.trace (W * (a • X + b • Y)) = a * Matrix.trace (W * X) + b * Matrix.trace (W * Y) := by
    simp only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [mul_sub, Matrix.trace_sub, lin, lin] at he
  change Matrix.trace (W * C⁻¹) < a * Matrix.trace (W * A⁻¹) + b * Matrix.trace (W * B⁻¹)
  nlinarith [mul_pos ha hta, mul_nonneg hb.le htb]

/-- A nontrivial Loewner improvement strictly reduces positive-weight inverse loss. -/
theorem finiteInverseLoss_strict_antitone
    {W A B : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef) (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) (hne : A ≠ B) : finiteInverseLoss W B < finiteInverseLoss W A := by
  have hd := inverse_antitone hA hB hAB
  have hn : A⁻¹ - B⁻¹ ≠ 0 := by
    intro hz
    have he := congrArg (fun J : Matrix (Fin p) (Fin p) ℝ => J⁻¹) (sub_eq_zero.mp hz)
    haveI := hA.isUnit.invertible
    haveI := hB.isUnit.invertible
    simp only [Matrix.inv_inv_of_invertible] at he
    exact hne he
  have ht := trace_mul_pos_of_posDef hd hn hW
  rw [Matrix.trace_mul_comm, mul_sub, Matrix.trace_sub] at ht
  exact sub_pos.mp ht
end FormalDP
end

end

noncomputable section
open scoped Matrix
namespace FormalDP
variable {d : ℕ}

/-- The supporting affine matrix bound for inversion, proved by a PSD residual. -/
theorem inverse_tangent_posSemidef {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (B⁻¹ - (2 : ℝ) • A⁻¹ + A⁻¹ * B * A⁻¹).PosSemidef := by
  have hd := hB.inv.isHermitian.sub hA.inv.isHermitian
  have hp := hB.posSemidef.conjTranspose_mul_mul_same (B⁻¹ - A⁻¹)
  rw [hd.eq] at hp
  letI := hB.isUnit.invertible
  convert hp using 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
    Matrix.one_mul, Matrix.mul_one]
  module

/-- The isotropic supporting plane bounds inverse loss using only a trace budget. -/
theorem finiteInverseLoss_one_lower_of_trace {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.PosDef) {a : ℝ} (ha : 0 < a) (ht : J.trace ≤ (d : ℝ) * a) :
    (d : ℝ) / a ≤ finiteInverseLoss 1 J := by
  have hA : (a • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul ha
  have hinv : (a • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = a⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    simp [ha.ne']
  have h := (inverse_tangent_posSemidef hA hJ).trace_nonneg
  rw [hinv] at h
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h
  have ht' := mul_le_mul_of_nonneg_left ht (sq_nonneg a⁻¹)
  have he : a⁻¹ ^ 2 * ((d : ℝ) * a) = (d : ℝ) / a := by field_simp
  rw [he] at ht'
  simp only [finiteInverseLoss, one_mul, div_eq_mul_inv] at *
  nlinarith

end FormalDP
end

open Filter
open scoped ENNReal Topology
namespace FormalDP
variable {p : ℕ}
theorem finiteInverseLoss_one_lower_of_trace_bound {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.PosDef) {Γ : ℝ} (hΓ : 0 < Γ) (ht : J.trace ≤ Γ) :
    (p : ℝ)^2 / Γ ≤ finiteInverseLoss 1 J := by
  by_cases hp : p = 0
  · subst p
    simpa using finiteInverseLoss_nonneg Matrix.PosSemidef.one hJ
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hh := finiteInverseLoss_one_lower_of_trace hJ (div_pos hΓ hp')
    (show J.trace ≤ (p : ℝ) * (Γ / p) by
      have he : (p : ℝ) * (Γ / p) = Γ := by field_simp
      rw [he]; exact ht)
  convert hh using 1
  field_simp

theorem extendedInverseLoss_one_lower_of_trace_bound {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.PosSemidef) {Γ : ℝ} (hΓ : 0 < Γ) (ht : J.trace ≤ Γ) :
    ENNReal.ofReal ((p : ℝ)^2 / Γ) ≤ extendedInverseLoss 1 J := by
  have hc : ContinuousAt (fun t : ℝ => ENNReal.ofReal ((p : ℝ)^2 / (Γ + p * t))) 0 := by
    apply ENNReal.continuous_ofReal.continuousAt.comp
    apply ContinuousAt.div (g := fun t : ℝ => Γ + p * t) continuousAt_const (by fun_prop)
    simpa using hΓ.ne'
  have hh : Tendsto (fun t : ℝ => ENNReal.ofReal ((p : ℝ)^2 / (Γ + p * t)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((p : ℝ)^2 / Γ))) := by
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply le_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have hpos : 0 < Γ + (p : ℝ) * t := add_pos_of_pos_of_nonneg hΓ
    (mul_nonneg (Nat.cast_nonneg _) ht0.le)
  have htrace : (regularizedInformation J t).trace ≤ Γ + p * t := by
    simpa [regularizedInformation, Matrix.trace_add, Matrix.trace_smul, mul_comm] using
      add_le_add_right ht ((p : ℝ) * t)
  exact (ENNReal.ofReal_le_ofReal (finiteInverseLoss_one_lower_of_trace_bound
    (regularizedInformation_posDef hJ ht0) hpos htrace)).trans
    (regularizedInverseLoss_le_extended 1 J ht0)
end FormalDP
