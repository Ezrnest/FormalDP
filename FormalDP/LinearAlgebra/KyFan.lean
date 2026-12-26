import FormalDP.LinearAlgebra.InformationAllocation
import Mathlib.LinearAlgebra.Trace

/-!
# Fractional Ky Fan support function

The eigenbasis is used only pointwise. We index it by the decreasing
eigenvalue order, independently of Mathlib's reindexing of that basis.
-/

noncomputable section
open scoped Matrix MatrixOrder
namespace FormalDP
variable {p : ℕ} {t : ℝ}

/-- Portion of a unit interval consumed by a budget starting at zero.
This is one before the cut, the fractional part at the cut, and zero after. -/
def fractionalWeight (t : ℝ) (i : ℕ) := min t (i + 1 : ℝ) - min t (i : ℝ)

theorem fractionalWeight_bounds (t : ℝ) (i : ℕ) :
    0 ≤ fractionalWeight t i ∧ fractionalWeight t i ≤ 1 := by
  unfold fractionalWeight
  constructor
  · exact sub_nonneg.mpr (min_le_min_left _ (by linarith))
  · rcases le_total t (i : ℝ) with h | h
    · rw [min_eq_left h]; linarith [min_le_left t ((i : ℝ) + 1)]
    · rw [min_eq_right h]; linarith [min_le_right t ((i : ℝ) + 1)]

theorem fractionalWeight_sum (ht : 0 ≤ t) (p : ℕ) :
    ∑ i : Fin p, fractionalWeight t i = min t p := by
  rw [Fin.sum_univ_eq_sum_range (fractionalWeight t)]
  simpa [fractionalWeight, min_eq_right ht] using
    Finset.sum_range_sub (fun k : ℕ => min t (k : ℝ)) p

/-- Price of the next direction, with zero padding past the dimension. -/
def spectralPrice (d : Fin p → ℝ) (t : ℝ) : ℝ :=
  if h : ⌊t⌋₊ < p then d ⟨⌊t⌋₊, h⟩ else 0

private theorem price_weight (ht : 0 ≤ t) {d : Fin p → ℝ} (hd : Antitone d)
    (hn : ∀ i, 0 ≤ d i) (i : Fin p) :
    (spectralPrice d t < d i → fractionalWeight t i = 1) ∧
    (d i < spectralPrice d t → fractionalWeight t i = 0) := by
  have full (hi : i.val < ⌊t⌋₊) : fractionalWeight t i = 1 := by
    have hu : (i : ℝ) + 1 ≤ t := (show (i : ℝ) + 1 ≤ (⌊t⌋₊ : ℝ) by exact_mod_cast hi).trans
      (Nat.floor_le ht)
    rw [fractionalWeight, min_eq_right hu, min_eq_right (by linarith : (i : ℝ) ≤ t)]
    ring
  unfold spectralPrice
  split
  next h =>
    constructor
    · intro hi
      apply full
      exact lt_of_not_ge (fun he => hi.not_ge (hd (show (⟨⌊t⌋₊, h⟩ : Fin p) ≤ i from he)))
    · intro hi
      have hh : ⌊t⌋₊ < i.val :=
        lt_of_not_ge (fun he => hi.not_ge (hd (show i ≤ (⟨⌊t⌋₊, h⟩ : Fin p) from he)))
      have hu : t ≤ (i : ℝ) := (Nat.lt_floor_add_one t).le.trans (by exact_mod_cast hh)
      rw [fractionalWeight, min_eq_left (by linarith : t ≤ (i : ℝ) + 1), min_eq_left hu,
        sub_self]
  next h => exact ⟨fun _ => full (lt_of_lt_of_le i.isLt (le_of_not_gt h)),
    fun hi => (hi.not_ge (hn i)).elim⟩

/-- Fractional knapsack with ties. Equality forces all strictly more
valuable directions to be full and all strictly cheaper ones to be empty. -/
theorem fractionalWeight_optimal (ht : 0 ≤ t) {d b : Fin p → ℝ}
    (hd : Antitone d) (hn : ∀ i, 0 ≤ d i) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (hs : ∑ i, b i ≤ t) :
    (∑ i, b i * d i) ≤ ∑ i : Fin p, fractionalWeight t i * d i ∧
    ((∑ i, b i * d i) = ∑ i : Fin p, fractionalWeight t i * d i ↔
      (spectralPrice d t * (t - ∑ i, b i) = 0 ∧ ∀ i,
        (spectralPrice d t < d i → b i = 1) ∧ (d i < spectralPrice d t → b i = 0))) := by
  let c := spectralPrice d t
  let gap := fun i : Fin p => (fractionalWeight t i - b i) * (d i - c)
  have hc : 0 ≤ c := by unfold c spectralPrice; split; exact hn _; exact le_rfl
  have hp : c * (min t p) = c * t := by
    unfold c spectralPrice
    split
    next h =>
      have hh := Nat.lt_floor_add_one t
      have : (⌊t⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast h
      rw [min_eq_left (by linarith : t ≤ p)]
    next => simp
  have hg (i : Fin p) : 0 ≤ gap i ∧
      (gap i = 0 ↔ (c < d i → b i = 1) ∧ (d i < c → b i = 0)) := by
    obtain ⟨hi, hj⟩ := price_weight ht hd hn i
    unfold gap
    rcases lt_trichotomy c (d i) with h | h | h
    · rw [hi h]
      refine ⟨mul_nonneg (sub_nonneg.mpr (hb i).2) (sub_nonneg.mpr h.le), ?_⟩
      simp [h, h.not_gt, h.ne', sub_eq_zero]
      exact eq_comm
    · simp [h]
    · rw [hj h]
      refine ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hb i).1) (sub_nonpos.mpr h.le), ?_⟩
      simp [h, h.not_gt, h.ne, sub_eq_zero]
  have hid : (∑ i : Fin p, fractionalWeight t i * d i) - (∑ i, b i * d i) =
      c * (t - ∑ i, b i) + ∑ i, gap i := by
    simp only [gap, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
      fractionalWeight_sum ht]
    rw [mul_comm (min t (p : ℝ)), hp]
    ring
  have h₁ := mul_nonneg hc (sub_nonneg.mpr hs)
  have h₂ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hg i).1)
  refine ⟨sub_nonneg.mp ((add_nonneg h₁ h₂).trans hid.ge), ?_⟩
  rw [eq_comm, ← sub_eq_zero, hid, add_eq_zero_iff_of_nonneg h₁ h₂,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hg i).1)]
  simp only [Finset.mem_univ, forall_true_left, (hg _).2, c]


variable {B C P : Matrix (Fin p) (Fin p) ℝ}

/-- The sum of the leading eigenvalues with at most one fractional weight,
in the convention of `eq:main-fractional-ky-fan`. -/
def fractionalKyFan (t : ℝ) (hC : C.PosSemidef) : ℝ :=
  ∑ i : Fin (Fintype.card (Fin p)), fractionalWeight t i * hC.isHermitian.eigenvalues₀ i

private def orderIndex (p : ℕ) : Fin p ≃ Fin (Fintype.card (Fin p)) :=
  (Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin p))) (Fintype.card_fin _)).symm

/-- Mass on each ordered eigenvector. The cut may lie inside a tied eigenspace. -/
def spectralMass (B : Matrix (Fin p) (Fin p) ℝ) (hC : C.PosSemidef)
    (i : Fin (Fintype.card (Fin p))) : ℝ :=
  spectralWeight B hC.isHermitian ((orderIndex p).symm i) ((orderIndex p).symm i)

private theorem spectralMass_sum (B : Matrix (Fin p) (Fin p) ℝ) (hC : C.PosSemidef) :
    ∑ i, spectralMass B hC i = B.trace := by
  rw [← (orderIndex p).sum_comp]
  simp only [spectralMass, Equiv.symm_apply_apply]
  change Matrix.trace (spectralWeight B hC.isHermitian) = _
  rw [spectralWeight, Matrix.trace_mul_cycle, hC.isHermitian.eigenvectorUnitary.property.2, one_mul]

private theorem ordered_nonneg (hC : C.PosSemidef) (i : Fin (Fintype.card (Fin p))) :
    0 ≤ hC.isHermitian.eigenvalues₀ i := by
  have h := hC.eigenvalues_nonneg ((orderIndex p).symm i)
  change 0 ≤ hC.isHermitian.eigenvalues₀ (orderIndex p ((orderIndex p).symm i)) at h
  rwa [Equiv.apply_symm_apply] at h

theorem trace_spectralMass (B : Matrix (Fin p) (Fin p) ℝ) (hC : C.PosSemidef) :
    Matrix.trace (B * C) = ∑ i, spectralMass B hC i * hC.isHermitian.eigenvalues₀ i := by
  rw [← (orderIndex p).sum_comp]
  simp only [spectralMass, Equiv.symm_apply_apply]
  conv_lhs => rw [hC.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.mul_diagonal, spectralWeight, Matrix.IsHermitian.eigenvalues,
    orderIndex]

/-- Sharp upper bound with a necessary and sufficient tie-aware equality rule. -/
theorem fractionalKyFan_optimal (ht : 0 ≤ t) (hC : C.PosSemidef)
    (hb : B.PosSemidef) (hu : (1 - B).PosSemidef) (hs : B.trace ≤ t) :
    Matrix.trace (B * C) ≤ fractionalKyFan t hC ∧
    (Matrix.trace (B * C) = fractionalKyFan t hC ↔
      let c := spectralPrice hC.isHermitian.eigenvalues₀ t
      c * (t - B.trace) = 0 ∧ ∀ i,
        (c < hC.isHermitian.eigenvalues₀ i → spectralMass B hC i = 1) ∧
        (hC.isHermitian.eigenvalues₀ i < c → spectralMass B hC i = 0)) := by
  have hm (i) : 0 ≤ spectralMass B hC i ∧ spectralMass B hC i ≤ 1 := by
    refine ⟨(spectralWeight_posSemidef hb hC.isHermitian).diag_nonneg, ?_⟩
    have hn := spectralWeight_posSemidef hu hC.isHermitian
    rw [spectralWeight, mul_sub, sub_mul, mul_one, Unitary.coe_star_mul_self] at hn
    have h := hn.diag_nonneg (i := (orderIndex p).symm i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h
    exact sub_nonneg.mp h
  have h := fractionalWeight_optimal ht hC.isHermitian.eigenvalues₀_antitone
    (ordered_nonneg hC) hm ((spectralMass_sum B hC).trans_le hs)
  rw [spectralMass_sum B hC] at h
  rwa [trace_spectralMass B hC]

/-- The maximum is realized by a spectral matrix, even for zero budget,
singular input, and budgets larger than the dimension. -/
theorem fractionalKyFan_exists (ht : 0 ≤ t) (hC : C.PosSemidef) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ, B.PosSemidef ∧ (1 - B).PosSemidef ∧
      B.trace ≤ t ∧ Matrix.trace (B * C) = fractionalKyFan t hC := by
  let U := hC.isHermitian.eigenvectorUnitary
  let V : Matrix (Fin p) (Fin p) ℝ := U
  let w := fun i : Fin p => fractionalWeight t (orderIndex p i)
  let W := Matrix.diagonal w
  let B := V * W * Vᴴ
  have h₁ : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  have h₂ : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
  have he : spectralWeight B hC.isHermitian = W := by
    change Vᴴ * (V * W * Vᴴ) * V = W
    rw [Matrix.mul_assoc, Matrix.mul_assoc (V * W), h₁, mul_one,
      ← Matrix.mul_assoc, h₁, one_mul]
  have hw (i) : spectralMass B hC i = fractionalWeight t i := by
    simp [spectralMass, he, W, w]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · have hn : W.PosSemidef := Matrix.PosSemidef.diagonal
      (fun i => (fractionalWeight_bounds t (orderIndex p i)).1)
    exact hn.mul_mul_conjTranspose_same V
  · have hn : (1 - W).PosSemidef := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
      exact Matrix.PosSemidef.diagonal
        (fun i => sub_nonneg.mpr (fractionalWeight_bounds t (orderIndex p i)).2)
    have h := hn.mul_mul_conjTranspose_same V
    rw [mul_sub, sub_mul, mul_one, h₂] at h
    exact h
  · rw [← spectralMass_sum B hC]
    simp only [hw, fractionalWeight_sum ht, min_le_iff, le_refl, true_or]
  · rw [trace_spectralMass B hC]
    simp only [hw, fractionalKyFan]


/-- The order interval with a trace budget. -/
def spectralAllocations (P : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :=
  {B | B.PosSemidef ∧ (P - B).PosSemidef ∧ Matrix.trace B ≤ t}

theorem projection_bounds (hp : P.IsHermitian) (he : P * P = P) :
    P.PosSemidef ∧ (1 - P).PosSemidef := by
  have ha := Matrix.posSemidef_conjTranspose_mul_self P
  have hb := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  rw [hp.eq, he] at ha
  rw [(Matrix.isHermitian_one.sub hp).eq, sub_mul, mul_sub P, mul_one, he,
    sub_self, sub_zero, one_mul] at hb
  exact ⟨ha, hb⟩

theorem projection_trace (he : P * P = P) : P.trace = (P.rank : ℝ) := by
  have h : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin ∘ₗ P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, he]
  rw [← Matrix.trace_mulVecLin_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace, Matrix.finrank_range_mulVecLin]

theorem informationProjection_trace (hC : C.PosSemidef) :
    (informationProjection hC).trace = (C.rank : ℝ) := by
  rw [projection_trace (informationProjection_idempotent hC)]
  congr 1
  apply le_antisymm (Matrix.rank_mul_le_left _ _)
  have he : informationProjection hC * C = C := self_mul_rangeInverse_mul_self hC.isHermitian
  exact (congrArg Matrix.rank he.symm).trans_le (Matrix.rank_mul_le_left _ _)

theorem spectralAllocations_le_one (hp : P.IsHermitian) (he : P * P = P)
    (hb : B ∈ spectralAllocations P t) : B ∈ spectralAllocations 1 t := by
  refine ⟨hb.1, ?_, hb.2.2⟩
  simpa only [sub_add_sub_cancel] using ((projection_bounds hp he).2.add hb.2.1)

/-- Compression preserves feasibility and cannot increase the trace. -/
theorem spectralAllocations_compress (hp : P.IsHermitian) (he : P * P = P)
    (hb : B ∈ spectralAllocations 1 t) : P * B * P ∈ spectralAllocations P t := by
  obtain ⟨hb, hu, hs⟩ := hb
  have ha := hb.mul_mul_conjTranspose_same P
  have hd := hu.mul_mul_conjTranspose_same P
  rw [hp.eq] at ha
  rw [hp.eq, mul_sub, sub_mul, mul_one, he] at hd
  refine ⟨ha, hd, ?_⟩
  have h := trace_mul_mono_right hb (projection_bounds hp he).2
  rw [mul_one] at h
  rw [Matrix.trace_mul_cycle, he, Matrix.trace_mul_comm]
  exact h.trans hs

/-- `eq:main-fractional-spectral-allocation` for any orthogonal projection,
including the zero projection. The supremum is a maximum. -/
theorem fractionalKyFan_projection (ht : 0 ≤ t) (hC : C.PosSemidef)
    (hp : P.IsHermitian) (he : P * P = P) :
    IsGreatest ((fun B => Matrix.trace (B * C)) '' spectralAllocations P t)
      (fractionalKyFan t (show (P * C * P).PosSemidef by
        simpa only [hp.eq] using hC.mul_mul_conjTranspose_same P)) := by
  have hc : (P * C * P).PosSemidef := by
    simpa only [hp.eq] using hC.mul_mul_conjTranspose_same P
  have hid (B : Matrix (Fin p) (Fin p) ℝ) :
      Matrix.trace (P * B * P * C) = Matrix.trace (B * (P * C * P)) := by
    rw [Matrix.mul_assoc (P * B), Matrix.mul_assoc P B, Matrix.trace_mul_comm P,
      Matrix.mul_assoc]
  constructor
  · obtain ⟨B, hb, hu, hs, h⟩ := fractionalKyFan_exists ht hc
    exact ⟨P * B * P, spectralAllocations_compress hp he ⟨hb, hu, hs⟩, (hid B).trans h⟩
  · rintro _ ⟨B, hb, rfl⟩
    have hu := spectralAllocations_le_one hp he hb
    have hr := posSemidef_mul_eq_self_of_le hb.1 hb.2.1 he
    have hl := congrArg Matrix.conjTranspose hr
    rw [Matrix.conjTranspose_mul, hp.eq, hb.1.isHermitian.eq] at hl
    have h := (fractionalKyFan_optimal ht hc hb.1 hu.2.1 hb.2.2).1
    rwa [← hid, hl, hr] at h

/-- Capping at the rank is redundant for a supported objective. -/
theorem fractionalKyFan_rank_cap (ht : 0 ≤ t) (hC : C.PosSemidef)
    (hp : P.IsHermitian) (he : P * P = P) (hs : P * C * P = C) :
    fractionalKyFan (min t (P.rank : ℝ)) hC = fractionalKyFan t hC := by
  have hev : spectralAllocations P (min t (P.rank : ℝ)) = spectralAllocations P t := by
    ext B
    refine ⟨fun h => ⟨h.1, h.2.1, (le_min_iff.mp h.2.2).1⟩, fun h => ?_⟩
    have hu := h.2.1.trace_nonneg
    rw [Matrix.trace_sub, projection_trace he] at hu
    exact ⟨h.1, h.2.1, le_min h.2.2 (sub_nonneg.mp hu)⟩
  have h₁ := fractionalKyFan_projection (le_min ht (Nat.cast_nonneg P.rank)) hC hp he
  have h₂ := fractionalKyFan_projection ht hC hp he
  rw [hev] at h₁
  have h := h₁.unique h₂
  simpa only [hs] using h

private theorem spectralMass_kill {μ : ℝ} (hC : C.PosSemidef) (hb : B.PosSemidef)
    (hz : ∀ i, hC.isHermitian.eigenvalues₀ i = μ → spectralMass B hC i = 0)
    {v : Fin p → ℝ} (hv : C *ᵥ v = μ • v) : B *ᵥ v = 0 := by
  let U := hC.isHermitian.eigenvectorUnitary
  let w := (star U : Matrix (Fin p) (Fin p) ℝ) *ᵥ v
  have he : Matrix.diagonal hC.isHermitian.eigenvalues *ᵥ w = μ • w := by
    have hu := congrArg (fun x => (star U : Matrix (Fin p) (Fin p) ℝ) *ᵥ x) hv
    change (star U : Matrix (Fin p) (Fin p) ℝ) *ᵥ (C *ᵥ v) = _ at hu
    conv_lhs at hu => rw [hC.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [U, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, one_mul, RCLike.ofReal_real_eq_id, Function.id_comp] at hu
    rw [show w = (star U : Matrix (Fin p) (Fin p) ℝ) *ᵥ v from rfl, Matrix.mulVec_mulVec]
    exact hu
  have hw : spectralWeight B hC.isHermitian *ᵥ w = 0 := by
    funext j
    change (∑ i, spectralWeight B hC.isHermitian j i * w i) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    change spectralWeight B hC.isHermitian j i * w i = 0
    by_cases h : w i = 0
    · exact mul_eq_zero_of_right _ h
    have hd : hC.isHermitian.eigenvalues i * w i = μ * w i := by
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal_apply] using congrFun he i
    have hi := hz (orderIndex p i) (mul_right_cancel₀ h hd)
    rw [spectralMass, Equiv.symm_apply_apply] at hi
    rw [(posSemidef_diag_zero_iff_column_zero
      (spectralWeight_posSemidef hb hC.isHermitian) i).mp hi j, zero_mul]
  have hk := congrArg (fun x => (U : Matrix (Fin p) (Fin p) ℝ) *ᵥ x) hw
  have hi : (U : Matrix (Fin p) (Fin p) ℝ) * (star U : Matrix (Fin p) (Fin p) ℝ) = 1 :=
    U.property.2
  simp only [w, spectralWeight, Matrix.mulVec_mulVec, Matrix.mulVec_zero, ← Matrix.mul_assoc,
    show hC.isHermitian.eigenvectorUnitary = U from rfl, hi, one_mul] at hk
  rwa [Matrix.mul_assoc, hi, mul_one] at hk

/-- An optimal allocation acts on whole eigenspaces on either side of the
price. Repetitions within an eigenspace do not require a choice of basis. -/
theorem fractionalKyFan_eigenspaces (ht : 0 ≤ t) (hC : C.PosSemidef)
    (hb : B ∈ spectralAllocations 1 t)
    (he : Matrix.trace (B * C) = fractionalKyFan t hC)
    {μ : ℝ} {v : Fin p → ℝ} (hv : C *ᵥ v = μ • v) :
    let c := spectralPrice hC.isHermitian.eigenvalues₀ t
    (c < μ → B *ᵥ v = v) ∧ (μ < c → B *ᵥ v = 0) := by
  have hm := ((fractionalKyFan_optimal ht hC hb.1 hb.2.1 hb.2.2).2.mp he).2
  constructor
  · intro h
    have hh : (1 - B) *ᵥ v = 0 := by
      apply spectralMass_kill hC hb.2.1 _ hv
      intro i hi
      have ha := (hm i).1 (h.trans_eq hi.symm)
      unfold spectralMass spectralWeight at ha ⊢
      rw [mul_sub, sub_mul, mul_one, Unitary.coe_star_mul_self, Matrix.sub_apply,
        Matrix.one_apply_eq, ha, sub_self]
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm] at hh
  · intro h
    exact spectralMass_kill hC hb.1 (fun i hi => (hm i).2 (hi.trans_lt h)) hv


/-- The tied eigenspace can carry a non-scalar allocation, but it cannot
exchange mass with other eigenspaces. -/
theorem fractionalKyFan_commute (ht : 0 ≤ t) (hC : C.PosSemidef)
    (hb : B ∈ spectralAllocations 1 t)
    (he : Matrix.trace (B * C) = fractionalKyFan t hC) : Commute B C := by
  let U := hC.isHermitian.eigenvectorUnitary
  let A := spectralWeight B hC.isHermitian
  let d := hC.isHermitian.eigenvalues
  let c := spectralPrice hC.isHermitian.eigenvalues₀ t
  have ha : A.PosSemidef := spectralWeight_posSemidef hb.1 _
  have hu : (1 - A).PosSemidef := by
    have hu := spectralWeight_posSemidef hb.2.1 hC.isHermitian
    rw [spectralWeight, mul_sub, sub_mul, mul_one, Unitary.coe_star_mul_self] at hu
    exact hu
  have hz (i j : Fin p) (hij : i ≠ j) (hi : d i ≠ c) : A j i = 0 := by
    have hm := ((fractionalKyFan_optimal ht hC hb.1 hb.2.1 hb.2.2).2.mp he).2 (orderIndex p i)
    simp only [spectralMass, Equiv.symm_apply_apply] at hm
    rcases lt_or_gt_of_ne hi with h | h
    · exact (posSemidef_diag_zero_iff_column_zero ha i).mp (hm.2 h) j
    have he : (1 - A) i i = 0 := by
      rw [Matrix.sub_apply, Matrix.one_apply_eq, show A i i = 1 from hm.1 h, sub_self]
    have hj := (posSemidef_diag_zero_iff_column_zero hu i).mp he j
    simpa [Matrix.sub_apply, Matrix.one_apply, hij.symm] using hj
  have hd : A * Matrix.diagonal d = Matrix.diagonal d * A := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : d i = d j
    · rw [h, mul_comm]
    have hij : i ≠ j := ne_of_apply_ne d h
    have h0 : A i j = 0 := by
      by_cases hj : d j = c
      · rw [show A i j = A j i by simpa using ha.isHermitian.apply j i]
        exact hz i j hij (fun hi => h (hi.trans hj.symm))
      exact hz j i hij.symm hj
    rw [h0, mul_zero, zero_mul]
  have hs : C = (U : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d *
      (star U : Matrix (Fin p) (Fin p) ℝ) := by
    simpa [U, d, Unitary.conjStarAlgAut_apply] using hC.isHermitian.spectral_theorem
  have h1 : (U : Matrix (Fin p) (Fin p) ℝ) * (star U : Matrix (Fin p) (Fin p) ℝ) = 1 :=
    U.property.2
  have hl : (U : Matrix (Fin p) (Fin p) ℝ) * A = B * U := by
    unfold A spectralWeight
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, one_mul]
  have hr : A * (star U : Matrix (Fin p) (Fin p) ℝ) = (star U : Matrix (Fin p) (Fin p) ℝ) * B := by
    unfold A spectralWeight
    rw [Matrix.mul_assoc, h1, mul_one]
  change B * C = C * B
  rw [hs, ← Matrix.mul_assoc B, ← Matrix.mul_assoc B, ← hl, Matrix.mul_assoc _ A,
    hd, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, hr, Matrix.mul_assoc, Matrix.mul_assoc _ _ B,
    Matrix.mul_assoc]


/-- Spending the budget evenly already gives this fraction of the raw
trace, with the usual real division convention at dimension zero. -/
theorem fractionalKyFan_trace_lower (ht : 0 ≤ t) (hC : C.PosSemidef) :
    min 1 (t / p) * C.trace ≤ fractionalKyFan t hC := by
  let c := min 1 (t / p)
  let B : Matrix (Fin p) (Fin p) ℝ := c • 1
  have hc : 0 ≤ c := le_min zero_le_one (by positivity)
  have hl : B.PosSemidef := Matrix.PosSemidef.one.smul hc
  have hu : (1 - B).PosSemidef := by
    have h : (0 : ℝ) ≤ 1 - c := sub_nonneg.mpr (min_le_left _ _)
    simpa only [B, sub_smul, one_smul] using
      (Matrix.PosSemidef.one (n := Fin p) (R := ℝ)).smul h
  have hs : B.trace ≤ t := by
    rw [show B = c • 1 from rfl, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    by_cases hp : p = 0
    · simpa only [hp, Nat.cast_zero, mul_zero] using ht
    exact (le_div_iff₀ (by positivity : 0 < (p : ℝ))).mp (min_le_right _ _)
  simpa only [B, c, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul] using
    (fractionalKyFan_optimal ht hC hl hu hs).1

theorem fractionalKyFan_eq_zero_iff (ht : 0 ≤ t) (hC : C.PosSemidef) :
    fractionalKyFan t hC = 0 ↔ t = 0 ∨ C = 0 := by
  constructor
  · intro h
    by_cases hz : t = 0
    · exact Or.inl hz
    right
    apply hC.trace_eq_zero_iff.mp
    by_cases hp : p = 0
    · subst p
      exact Matrix.trace_eq_zero_of_isEmpty C
    have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    have hc : 0 < min 1 (t / p) := by positivity
    have hl := (fractionalKyFan_trace_lower ht hC).trans_eq h
    exact le_antisymm (nonpos_of_mul_nonpos_right hl hc) hC.trace_nonneg
  · obtain ⟨B,hb,_,hB,h⟩ := fractionalKyFan_exists ht hC
    rw [← h]
    rintro (rfl | rfl)
    · rw [hb.trace_eq_zero_iff.mp (le_antisymm hB hb.trace_nonneg), zero_mul,
        Matrix.trace_zero]
    · rw [mul_zero, Matrix.trace_zero]

/-- Decreasing eigenvalues with zero padding, indexed from zero.
Index j corresponds to λ_(j+1) in the fractional Ky Fan formula. -/
def paddedEigenvalue (hC : C.PosSemidef) (j : ℕ) : ℝ :=
  if h : j < Fintype.card (Fin p) then hC.isHermitian.eigenvalues₀ ⟨j,h⟩ else 0

theorem paddedEigenvalue_nonneg (hC : C.PosSemidef) (j : ℕ) : 0 ≤ paddedEigenvalue hC j := by
  unfold paddedEigenvalue
  split
  · exact ordered_nonneg hC _
  · exact le_rfl

theorem paddedEigenvalue_pos_iff (hC : C.PosSemidef) (j : ℕ) :
    0 < paddedEigenvalue hC j ↔ j < C.rank := by
  let I := {i : Fin p // hC.isHermitian.eigenvalues i ≠ 0}
  have rank : C.rank = Fintype.card I := hC.isHermitian.rank_eq_card_non_zero_eigs
  have ha := hC.isHermitian.eigenvalues₀_antitone
  by_cases hj : j < Fintype.card (Fin p)
  · let r : Fin (Fintype.card (Fin p)) := ⟨j,hj⟩
    rw [paddedEigenvalue,dite_eq_left hj,rank]
    constructor
    · intro h
      let g (i : Fin (j+1)) : Fin (Fintype.card (Fin p)) := ⟨i.val,by omega⟩
      have hg (i : Fin (j+1)) : hC.isHermitian.eigenvalues ((orderIndex p).symm (g i)) ≠ 0 := by
        change hC.isHermitian.eigenvalues₀ (orderIndex p ((orderIndex p).symm (g i))) ≠ 0
        rw [Equiv.apply_symm_apply]
        exact (h.trans_le (ha (show g i ≤ r from Nat.le_of_lt_succ i.isLt))).ne'
      let f : Fin (j+1) → I := fun i => ⟨_,hg i⟩
      have hf : Function.Injective f := by
        intro a b hab
        have he : g a = g b := (orderIndex p).symm.injective (congrArg Subtype.val hab)
        have hx := congrArg Fin.val he
        exact Fin.ext hx
      simpa only [Fintype.card_fin,Nat.succ_le_iff] using Fintype.card_le_of_injective f hf
    · intro h
      by_contra! hz
      have hg (i : I) : (orderIndex p i.val).val < j := by
        by_contra! hu
        have hle := (ha (show r ≤ orderIndex p i.val from hu)).trans hz
        exact i.property (le_antisymm hle (ordered_nonneg hC _))
      let f : I → Fin j := fun i => ⟨_,hg i⟩
      have hf : Function.Injective f := by
        intro a b hab
        have hx := congrArg Fin.val hab
        exact Subtype.ext ((orderIndex p).injective (Fin.ext hx))
      exact h.not_ge (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf)
  · have hl : C.rank ≤ j := (Matrix.rank_le_card_width C).trans (not_lt.mp hj)
    rw [paddedEigenvalue,dite_eq_right hj]
    simp [not_lt.mpr hl]

theorem paddedEigenvalue_eq_zero_iff (hC : C.PosSemidef) (j : ℕ) :
    paddedEigenvalue hC j = 0 ↔ C.rank ≤ j := by
  rw [← not_lt, ← paddedEigenvalue_pos_iff hC,not_lt]
  exact ⟨le_of_eq,fun h => le_antisymm h (paddedEigenvalue_nonneg hC j)⟩

/-- The first unused eigenvalue vanishes exactly when the available
budget covers the whole positive spectrum. -/
theorem spectralPrice_eq_zero_iff (ht : 0 ≤ t) (hC : C.PosSemidef) :
    spectralPrice hC.isHermitian.eigenvalues₀ t = 0 ↔ (C.rank : ℝ) ≤ t := by
  change paddedEigenvalue hC ⌊t⌋₊ = 0 ↔ _
  rw [paddedEigenvalue_eq_zero_iff, Nat.le_floor_iff ht]

/-- `eq:main-fractional-ky-fan` and `eq:supp-fractional-ky-fan`.
The padded version also covers budgets exceeding the matrix size. -/
theorem fractionalKyFan_floor (ht : 0 ≤ t) (hC : C.PosSemidef) :
    fractionalKyFan t hC =
      (∑ j ∈ Finset.range ⌊t⌋₊, paddedEigenvalue hC j) +
      (t - (⌊t⌋₊ : ℝ)) * paddedEigenvalue hC ⌊t⌋₊ := by
  let f (i : ℕ) := fractionalWeight t i * paddedEigenvalue hC i
  let n := Fintype.card (Fin p)
  let r := ⌊t⌋₊
  have hr : (r : ℝ) ≤ t := Nat.floor_le ht
  have hr' : t ≤ (r : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  calc
    _ = ∑ i ∈ Finset.range n, f i := by
      rw [← Fin.sum_univ_eq_sum_range f n]
      exact Finset.sum_congr rfl fun i _ => by simp only [f,paddedEigenvalue,dite_eq_left i.isLt]
    _ = ∑ i ∈ Finset.range (max n (r+1)), f i := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => ?_
      dsimp only [f]
      rw [paddedEigenvalue,dite_eq_right (mt Finset.mem_range.mpr hi),mul_zero]
    _ = ∑ i ∈ Finset.range (r+1), f i := by
      refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => ?_).symm
      have hh : r + 1 ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
      have hu := hr'.trans (show (r:ℝ) + 1 ≤ i by exact_mod_cast hh)
      dsimp only [f]
      rw [fractionalWeight,min_eq_left (by linarith : t ≤ (i:ℝ)+1),min_eq_left hu,
        sub_self,zero_mul]
    _ = _ := by
      rw [Finset.sum_range_succ, show f r = (t - (r:ℝ)) * paddedEigenvalue hC r by
        dsimp only [f]
        rw [fractionalWeight,min_eq_left hr',min_eq_right hr]]
      refine congrArg (· + (t - (r:ℝ)) * paddedEigenvalue hC r) (Finset.sum_congr rfl ?_)
      intro j hj
      have hu : (j:ℝ)+1 ≤ t := (show (j:ℝ)+1 ≤ r by exact_mod_cast Finset.mem_range.mp hj).trans hr
      dsimp only [f]
      rw [fractionalWeight,min_eq_right hu,min_eq_right (by linarith : (j:ℝ) ≤ t),
        add_sub_cancel_left,one_mul]

/-- `eq:supp-fractional-spectral-allocation`. The rank cap applies
to the projection, including the zero projection. -/
theorem fractionalKyFan_projection_capped (ht : 0 ≤ t) (hC : C.PosSemidef)
    (hp : P.IsHermitian) (he : P * P = P) :
    IsGreatest ((fun B => Matrix.trace (B * C)) '' spectralAllocations P t)
      (fractionalKyFan (min t (P.rank : ℝ)) (show (P * C * P).PosSemidef by
        simpa only [hp.eq] using hC.mul_mul_conjTranspose_same P)) := by
  have hs : P * (P * C * P) * P = P * C * P := by
    simp only [← Matrix.mul_assoc,he]
    rw [Matrix.mul_assoc _ P,he]
  rw [fractionalKyFan_rank_cap ht _ hp he hs]
  exact fractionalKyFan_projection ht hC hp he

end FormalDP
end
