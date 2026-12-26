import FormalDP.Papers.FiniteSample.VectorAxisPacking
import FormalDP.Papers.FiniteSample.VectorNoise

/-! Orthogonal signs with power-of-two dimension for additive-privacy lower bounds. -/

noncomputable section
open scoped ENNReal BigOperators RealInnerProductSpace
namespace FormalDP

private def walshFactor (a b : Bool) : ℝ := if a && b then -1 else 1

/-- The real Walsh character on the binary cube. -/
def walshSign {k : ℕ} (u x : Fin k → Bool) : ℝ := ∏ i, walshFactor (u i) (x i)

theorem walshSign_abs {k : ℕ} (u x : Fin k → Bool) : |walshSign u x| = 1 := by
  rw [walshSign, Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  cases u i <;> cases x i <;> norm_num [walshFactor]

private theorem walshSign_mul {k : ℕ} (u v x : Fin k → Bool) :
    walshSign u x * walshSign v x = walshSign (fun i => (u i).xor (v i)) x := by
  rw [walshSign, walshSign, walshSign, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases u i <;> cases v i <;> cases x i <;> norm_num [walshFactor]

private def walshFlip {k : ℕ} (i : Fin k) : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  right_inv x := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]

private theorem walshSign_flip {k : ℕ} (w : Fin k → Bool) (i : Fin k) (hi : w i = true)
    (x : Fin k → Bool) : walshSign w (walshFlip i x) = -walshSign w x := by
  unfold walshSign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hcongr : ∏ j ∈ Finset.univ.erase i, walshFactor (w j) ((walshFlip i) x j) =
      ∏ j ∈ Finset.univ.erase i, walshFactor (w j) (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [walshFlip, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hcongr, ← neg_mul, hi]
  congr 1
  simp only [walshFlip, Equiv.coe_fn_mk, Function.update_self]
  cases x i <;> norm_num [walshFactor]

/-- Unnormalized Walsh rows have squared length the cube cardinality and
distinct rows have zero inner product. -/
theorem walshSign_orthogonal {k : ℕ} (u v : Fin k → Bool) :
    (∑ x : Fin k → Bool, walshSign u x * walshSign v x) =
      if u = v then (2 : ℝ) ^ k else 0 := by
  classical
  simp_rw [walshSign_mul]
  let w : Fin k → Bool := fun i => (u i).xor (v i)
  change (∑ x : Fin k → Bool, walshSign w x) = _
  by_cases huv : u = v
  · subst v
    simp [w, walshSign, walshFactor, Fintype.card_pi, Fintype.card_bool]
  rw [ite_eq_right huv]
  have hw : ∃ i, w i = true := by
    by_contra! h
    apply huv
    funext i
    have hbad := h i
    unfold w at hbad
    cases hu : u i <;> cases hv : v i <;> simp_all
  obtain ⟨i, hi⟩ := hw
  have hs := Equiv.sum_comp (walshFlip i) (walshSign w)
  simp_rw [walshSign_flip w i hi, Finset.sum_neg_distrib] at hs
  linarith


private theorem walshSign_one_or_neg_one {k : ℕ} (u x : Fin k → Bool) :
    walshSign u x = 1 ∨ walshSign u x = -1 := by
  have h := walshSign_abs u x
  rcases le_total 0 (walshSign u x) with h0 | h0
  · left; rwa [abs_of_nonneg h0] at h
  · right; rw [abs_of_nonpos h0] at h; linarith

private def walshIndex (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])

private def walshRecord {k d : ℕ} (u : Fin k → Bool) (positive : Bool) :
    VectorSignRecord d := fun i =>
  if hi : i.val < 2 ^ k then
    if walshSign u ((walshIndex k).symm ⟨i.val, hi⟩) = 1 then positive else !positive
  else true

private theorem walshRecord_difference_apply {k d : ℕ} (u : Fin k → Bool) (i : Fin d) :
    (vectorSignRecordValue (walshRecord (d := d) u true) - vectorSignRecordValue (walshRecord (d := d) u false)) i =
    if hi : i.val < 2 ^ k then 2 * walshSign u ((walshIndex k).symm ⟨i.val, hi⟩) else 0 := by
  rw [PiLp.sub_apply, vectorSignRecordValue_apply, vectorSignRecordValue_apply]
  by_cases hi : i.val < 2 ^ k
  · rcases walshSign_one_or_neg_one u ((walshIndex k).symm ⟨i.val, hi⟩) with he | he
    · simp [walshRecord, hi, he]
      norm_num
    · simp [walshRecord, hi, he]
      norm_num
  · simp [walshRecord, hi]

/-- An orthogonal family of differences of genuine sign-cube records.
Its size is the largest power of two at most the ambient dimension. -/
theorem exists_vectorSign_orthogonalPairs (d : ℕ) (hd : 0 < d) :
    ∃ (m : ℕ) (_ : 0 < m), m ≤ d ∧ d < 2 * m ∧
      ∃ x y : Fin m → VectorSignRecord d,
        ∀ i j, ⟪vectorSignRecordValue (x i) - vectorSignRecordValue (y i),
            vectorSignRecordValue (x j) - vectorSignRecordValue (y j)⟫ =
            if i = j then 4 * (m : ℝ) else 0 := by
  let k := Nat.log 2 d
  let m := 2 ^ k
  have hm : m ≤ d := Nat.pow_log_le_self 2 hd.ne'
  have hm' : d < 2 * m := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : (1 : ℕ) < 2) d
    rwa [pow_succ', ← show m = 2 ^ (Nat.log 2 d) from rfl] at h
  refine ⟨m, by positivity, hm, hm', fun i => walshRecord ((walshIndex k).symm i) true,
    fun i => walshRecord ((walshIndex k).symm i) false, ?_⟩
  intro i j
  let u := (walshIndex k).symm i
  let v := (walshIndex k).symm j
  let D (u : Fin k → Bool) := vectorSignRecordValue (walshRecord (d := d) u true) -
    vectorSignRecordValue (walshRecord (d := d) u false)
  let emb := Fin.castLEEmb hm
  let T := Finset.univ.map emb
  have hmem (a : Fin d) : a ∈ T ↔ a.val < m := by
    constructor
    · intro ha
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp ha
      rw [← hb]
      exact b.isLt
    · intro ha
      exact Finset.mem_map.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, Fin.ext rfl⟩
  change ⟪D u, D v⟫ = _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ a : Fin d, D v a * D u a = _
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun a _ ha => ?_)]
  · dsimp [T]
    rw [Finset.sum_map]
    have he (a : Fin m) :
        D v (emb a) * D u (emb a) =
          4 * (walshSign u ((walshIndex k).symm a) * walshSign v ((walshIndex k).symm a)) := by
      rw [show D v (emb a) = _ from walshRecord_difference_apply v (emb a),
        show D u (emb a) = _ from walshRecord_difference_apply u (emb a)]
      have ha : (emb a).val < 2 ^ k := a.isLt
      simp only [dite_eq_left ha]
      have ha' : (⟨(emb a).val, ha⟩ : Fin (2 ^ k)) = a := rfl
      rw [ha']
      ring
    simp only [he, ← Finset.mul_sum]
    rw [Equiv.sum_comp (walshIndex k).symm (fun x => walshSign u x * walshSign v x),
      walshSign_orthogonal]
    have huv : (u = v) ↔ i = j := (walshIndex k).symm.injective.eq_iff
    simp [huv, m, mul_ite]
  · have hn : ¬a.val < 2 ^ k := fun h => ha ((hmem a).2 h)
    rw [show D v a = _ from walshRecord_difference_apply v a, dite_eq_right hn, zero_mul]

/-- The orthogonal rare-record construction on the sign cube gives the
dimension-sensitive additive privacy term up to a universal factor. -/
theorem vectorSignMinimaxRisk_additivePrivacy_lower (d n : ℕ) (hd : 0 < d)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hL : 0 < vectorMeanPrivacyScale n ε δ) :
    let B := max 1 (vectorMeanPrivacyScale n ε δ)
    ENNReal.ofReal ((d : ℝ) * min (d : ℝ) B / (64 * B ^ 2)) ≤ vectorSignMinimaxRisk d n ε δ := by
  obtain ⟨m, hm, hmd, hdm, x, y, hinner⟩ := exists_vectorSign_orthogonalPairs d hd
  let B := max 1 (vectorMeanPrivacyScale n ε δ)
  let α := Real.sqrt (m : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hα : 0 < α := Real.sqrt_pos.2 hmR
  let e (j : Fin m) := vectorSignRecordValue (x j) - vectorSignRecordValue (y j)
  let v (j : Fin m) := (2 * α)⁻¹ • e j
  have ha2 : α ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
  have hv : Orthonormal ℝ v := by
    apply orthonormal_iff_ite.2
    intro i j
    rw [show v i = (2 * α)⁻¹ • e i from rfl, show v j = (2 * α)⁻¹ • e j from rfl,
      real_inner_smul_left, real_inner_smul_right]
    rw [show ⟪e i, e j⟫ = _ from hinner i j]
    split_ifs with hij
    · rw [← ha2]
      field_simp
      ring
    · ring
  obtain ⟨k, hkm, p, hp, hkp, hpriv, hrate⟩ := orthogonalRareAxis_budget m hL
  let I := Fin.castLEEmb hkm
  let r (j : Fin k) (t : Bool) := if t then x (I j) else y (I j)
  have haxis (j : Fin k) :
      vectorSignRecordValue (r j true) - vectorSignRecordValue (r j false) =
        (2 * α) • v (I j) := by
    simp only [r, if_true, Bool.false_eq_true, if_false, v, smul_smul]
    rw [mul_inv_cancel₀ (by positivity : 2 * α ≠ 0), one_smul]
  have h := vectorMeanMinimaxRisk_orthogonalRareAxis_lower vectorSignRecordValue r
    (fun _ => true) (fun j => v (I j)) (hv.comp I I.injective) hp hkp hε hδ haxis hpriv
  refine (ENNReal.ofReal_le_ofReal ?_).trans h
  have hdmR : (d : ℝ) ≤ 2 * m := by exact_mod_cast hdm.le
  have hmin : min (d : ℝ) B ≤ 2 * min (m : ℝ) B := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact min_le_min hdmR (by
      have : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
      linarith)
  have hnon : 0 ≤ min (m : ℝ) B :=
    le_min hmR.le (zero_le_one.trans (le_max_left _ _))
  have hh : (d : ℝ) * min (d : ℝ) B ≤ 4 * ((m : ℝ) * min (m : ℝ) B) := by
    have hm' := mul_le_mul hdmR hmin (le_min (by positivity) (zero_le_one.trans (le_max_left _ _)))
      (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith
  calc
    _ ≤ (m : ℝ) * min (m : ℝ) B / (16 * B ^ 2) := by
      rw [show (m : ℝ) * min (m : ℝ) B / (16 * B ^ 2) =
          4 * ((m : ℝ) * min (m : ℝ) B) / (64 * B ^ 2) by ring]
      exact div_le_div_of_nonneg_right hh (by positivity)
    _ ≤ (m : ℝ) * ((k : ℝ) * p ^ 2 / 4) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hrate hmR.le
    _ = _ := by rw [mul_pow, ha2]; ring


private theorem vectorCappedAdditivePrivacy_eq {D L : ℝ} (hD : 1 ≤ D) (hL : 0 < L) :
    min D (max 1 L) / (max 1 L) ^ 2 = min 1 (1 / L * min 1 (D / L)) := by
  by_cases hL1 : L ≤ 1
  · have hLD : L ≤ D := hL1.trans hD
    rw [max_eq_left hL1, min_eq_right hD, min_eq_left ((one_le_div hL).2 hLD), mul_one,
      min_eq_left ((one_le_div hL).2 hL1)]
    norm_num
  · have h1L : 1 ≤ L := le_of_not_ge hL1
    have hLe : 1 / L ≤ 1 := (div_le_one hL).2 h1L
    have hmin : 1 / L * min 1 (D / L) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
        (by simpa using hLe)
    rw [max_eq_right h1L, min_eq_right hmin]
    rw [show min D L = L * min 1 (D / L) by
      rw [mul_min_of_nonneg _ _ hL.le, mul_one, mul_div_cancel₀ _ hL.ne', min_comm]]
    field_simp

/-- The additive-dominated regime has matching rates
on all three full record domains. -/
theorem vectorMinimaxRisk_additive_rate (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδdom : Real.exp ε - 1 ≤ δ) :
    let L := vectorMeanPrivacyScale n ε δ
    let a := min 1 (1 / (n : ℝ) + 1 / L * min 1 ((d : ℝ) / L))
    (ENNReal.ofReal ((d : ℝ) * a / 128) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (128 * d * a)) ∧
    (ENNReal.ofReal ((d : ℝ) * a / 128) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (128 * d * a)) ∧
    (ENNReal.ofReal (a / 128) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (128 * a)) := by
  let L := vectorMeanPrivacyScale n ε δ
  let s := 1 / (n : ℝ)
  let a := 1 / L * min 1 ((d : ℝ) / L)
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L := by
    unfold L vectorMeanPrivacyScale
    have h := Real.one_le_exp hε
    exact mul_pos hN (by linarith)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ha : 0 ≤ a := by
    unfold a
    exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hcap : min 1 (s + a) ≤ s + min 1 a := by
    rcases le_total a 1 with h | h
    · rw [min_eq_right h]
      exact min_le_right _ _
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
  have hsam : ENNReal.ofReal ((d : ℝ) * s / 64) ≤ vectorSignMinimaxRisk d n ε δ := by
    convert vectorSignMinimaxRisk_sampling_lower d n hn ε δ using 2
    unfold s
    ring
  have hpri : ENNReal.ofReal ((d : ℝ) * min 1 a / 64) ≤ vectorSignMinimaxRisk d n ε δ := by
    have he := vectorCappedAdditivePrivacy_eq hD hL
    have he' : (d : ℝ) * min 1 a / 64 =
        (d : ℝ) * min (d : ℝ) (max 1 L) / (64 * (max 1 L) ^ 2) := by
      unfold a
      rw [← he]
      ring
    rw [he']
    exact vectorSignMinimaxRisk_additivePrivacy_lower d n hd hε hδ.le hL
  have hsign : ENNReal.ofReal ((d : ℝ) * min 1 (s + a) / 128) ≤ vectorSignMinimaxRisk d n ε δ := by
    apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1
    have he : 2 * ((d : ℝ) * min 1 (s + a) / 128) ≤
        (d : ℝ) * s / 64 + (d : ℝ) * min 1 a / 64 := by
      have hh := mul_le_mul_of_nonneg_left hcap (show (0 : ℝ) ≤ d by positivity)
      linarith
    calc
      _ = ENNReal.ofReal (2 * ((d : ℝ) * min 1 (s + a) / 128)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal ((d : ℝ) * s / 64 + (d : ℝ) * min 1 a / 64) :=
        ENNReal.ofReal_le_ofReal he
      _ ≤ _ := by
        rw [ENNReal.ofReal_add (by positivity : 0 ≤ (d : ℝ) * s / 64)
          (div_nonneg (mul_nonneg (by positivity) (le_min zero_le_one ha)) (by norm_num)), two_mul]
        exact add_le_add hsam hpri
  have hcube := hsign.trans (vectorSignMinimaxRisk_le_cube d n hε hδ.le)
  have hball := vectorBallMinimaxRisk_additiveRate_lower d n hd hn hε hδ.le hL
  have hu := vectorMinimaxRisk_additiveRate_upper d n hn hε hδ hδ1 hδdom
  exact ⟨⟨hsign, hu.1⟩, ⟨hcube, hu.2.1⟩, ⟨hball, hu.2.2⟩⟩

end FormalDP
end
