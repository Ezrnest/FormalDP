import FormalDP.PrivateStatistics.ShiftedBinomialQuantizer
import FormalDP.Statistics.Models.BinomialInterval
import FormalDP.Statistics.Models.BinomialTail

/-! The likelihood and affinity of the public random-offset binomial quantizer. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory

namespace FormalDP

private theorem shiftedBinomialBin_eq_interval (v : Fin L) (b k : ℕ) :
    (k + v.val) / L = b ↔ b * L - v.val ≤ k ∧ k ≤ b * L + L - 1 - v.val := by
  have hL : 0 < L := by have := v.isLt; omega
  have hv : v.val < L := v.isLt
  rw [Nat.div_eq_iff hL]
  omega

/-- Each feasible bin gives a log-concave likelihood throughout `(0,1)`. -/
theorem shiftedBinomialBinMass_log_concave {n : ℕ} (hn : 0 < n) (v : Fin L) (b : ℕ)
    (hb : ∃ k : Fin (n + 1), (k.val + v.val) / L = b) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun p => Real.log (shiftedBinomialBinMass n p v b)) := by
  rcases hb with ⟨k, hk⟩
  obtain ⟨ha, hz⟩ := (shiftedBinomialBin_eq_interval v b k.val).mp hk
  apply (binomialIntervalMass_log_concave hn (ha.trans hz) (ha.trans (Nat.le_of_lt_succ k.isLt))).congr
  intro p _
  simp only [binomialIntervalMass_eq_sum, shiftedBinomialBinMass, shiftedBinomialBin_eq_interval]

private theorem shiftedCountBin_le (v : Fin L) (k : Fin (n + 1)) : (k.val + v.val) / L ≤ n := by
  have hv := v.isLt
  have hL : 0 < L := by omega
  have hk := k.isLt
  have hmul : n ≤ n * L := by
    conv_lhs => rw [← mul_one n]
    exact Nat.mul_le_mul_left _ hL
  rw [Nat.div_le_iff_le_mul hL]
  omega

/-- The actual bin probabilities at one offset sum to one over the whole
finite bin range, including bins with zero probability. -/
theorem shiftedBinomialBinMass_total (n : ℕ) (p : ℝ) (v : Fin L) :
    ∑ b : Fin (n + 1), shiftedBinomialBinMass n p v b = 1 := by
  let g (k : Fin (n + 1)) : Fin (n + 1) := ⟨(k.val + v.val) / L, Nat.lt_succ_of_le (shiftedCountBin_le v k)⟩
  have h (b : Fin (n + 1)) : shiftedBinomialBinMass n p v b =
      ∑ i ∈ Finset.univ with g i = b, bernoulliCountMass n p i := by
    rw [Finset.sum_filter, shiftedBinomialBinMass]
    simp only [← Fin.val_inj, g]
  simp_rw [h]
  rw [Finset.sum_fiberwise]
  exact bernoulliCountMass_sum n p

theorem shiftedBinomialBinMass_nonneg (n : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (v : Fin L) (b : ℕ) : 0 ≤ shiftedBinomialBinMass n p v b := by
  unfold shiftedBinomialBinMass
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact bernoulliCountMass_nonneg n hp hp' i
  · exact le_rfl

/-- A count threshold divisible after shifting is a visible bin threshold. -/
theorem shiftedBinomialBinMass_visible_tail (n k : ℕ) (p : ℝ) (v : Fin L)
    (hvis : (k + v.val) % L = 0) :
    ∑ b : Fin (n + 1), shiftedBinomialBinMass n p v b *
      (if (k + v.val) / L ≤ b.val then 1 else 0) = binomialTailMass n k p := by
  let g (j : Fin (n + 1)) : Fin (n + 1) := ⟨(j.val + v.val) / L, Nat.lt_succ_of_le (shiftedCountBin_le v j)⟩
  have hL : 0 < L := by have := v.isLt; omega
  have hth (j : Fin (n + 1)) : (k + v.val) / L ≤ (g j).val ↔ k ≤ j.val := by
    change (k + v.val) / L ≤ (j.val + v.val) / L ↔ k ≤ j.val
    rw [Nat.le_div_iff_mul_le hL]
    have h := Nat.div_add_mod (k + v.val) L
    rw [hvis, add_zero, mul_comm] at h
    rw [h]
    omega
  let f (j : Fin (n + 1)) : ℝ := bernoulliCountMass n p j * (if k ≤ j.val then 1 else 0)
  have h (b : Fin (n + 1)) : shiftedBinomialBinMass n p v b *
        (if (k + v.val) / L ≤ b.val then 1 else 0) =
      ∑ j ∈ Finset.univ with g j = b, f j := by
    rw [Finset.sum_filter, shiftedBinomialBinMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hgb : g j = b
    · have he : (j.val + v.val) / L = b.val := congrArg Fin.val hgb
      simp only [ite_eq_left he, ite_eq_left hgb, f]
      rw [← hgb]
      simp only [hth]
    · have he : (j.val + v.val) / L ≠ b.val := fun h => hgb (Fin.ext h)
      simp [he, hgb]
  simp_rw [h]
  rw [Finset.sum_fiberwise]
  rfl

/-- Bhattacharyya affinity over all bins of the conditional output at `v`. -/
def shiftedBinomialConditionalAffinity (n : ℕ) (p q : ℝ) (v : Fin L) : ℝ :=
  ∑ b : Fin (n + 1), Real.sqrt (shiftedBinomialBinMass n p v b * shiftedBinomialBinMass n q v b)

/-- The joint affinity averages conditional affinities because the public
shift has the same uniform probability for both populations. -/
def shiftedBinomialAffinity (n L : ℕ) (p q : ℝ) : ℝ :=
  (∑ v : Fin L, shiftedBinomialConditionalAffinity n p q v) / L

theorem shiftedBinomialAffinity_comm (n L : ℕ) (p q : ℝ) :
    shiftedBinomialAffinity n L p q = shiftedBinomialAffinity n L q p := by
  simp only [shiftedBinomialAffinity, shiftedBinomialConditionalAffinity, mul_comm]

/-- Interior Bernoulli parameters share feasible bins with positive probability. -/
theorem shiftedBinomialAffinity_pos (n L : ℕ) (hL : 0 < L) {p q : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    0 < shiftedBinomialAffinity n L p q := by
  let v : Fin L := ⟨0, hL⟩
  have hmass {u : ℝ} (hu : 0 < u) (hu' : u < 1) : 0 < shiftedBinomialBinMass n u v 0 := by
    unfold shiftedBinomialBinMass
    refine (bernoulliCountMass_pos n hu hu' 0 (Nat.zero_le _)).trans_le ?_
    have h := Finset.single_le_sum (f := fun (k : Fin (n+1)) =>
        if (k.val + v.val) / L = 0 then bernoulliCountMass n u k else 0)
      (fun k _ => by split_ifs <;> simp [bernoulliCountMass_nonneg n hu.le hu'.le])
      (Finset.mem_univ (0 : Fin (n+1)))
    simpa [v] using h
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  unfold shiftedBinomialAffinity
  apply div_pos _ hL₀
  have h₁ := Finset.single_le_sum (f := shiftedBinomialConditionalAffinity n p q)
    (fun v _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Finset.mem_univ v)
  apply lt_of_lt_of_le _ h₁
  unfold shiftedBinomialConditionalAffinity
  have h₂ := Finset.single_le_sum
    (f := fun b : Fin (n+1) => Real.sqrt (shiftedBinomialBinMass n p v b * shiftedBinomialBinMass n q v b))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ (0 : Fin (n+1)))
  exact (Real.sqrt_pos.mpr (mul_pos (hmass hp hp') (hmass hq hq'))).trans_le h₂

/-- The finite formula computes the singleton-mass affinity of the actual
joint release, including zero masses outside its finite bin range. -/
theorem shiftedBinomialAffinity_eq_tsum (n L : ℕ) (hL : 0 < L)
    (p q : Icc (0:ℝ) 1) :
    shiftedBinomialAffinity n L p q =
      ∑' y : Fin L × ℕ, Real.sqrt
        ((shiftedBinomialLaw n L hL p).real {y} * (shiftedBinomialLaw n L hL q).real {y}) := by
  let s : Finset (Fin L × ℕ) := Finset.univ ×ˢ Finset.range (n + 1)
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  have hm (u : Icc (0:ℝ) 1) (v : Fin L) (b : ℕ) :
      (shiftedBinomialLaw n L hL u).real {(v,b)} = shiftedBinomialBinMass n u v b / L := by
    rw [measureReal_def, shiftedBinomialLaw_singleton, ENNReal.toReal_ofReal]
    exact div_nonneg (shiftedBinomialBinMass_nonneg n u.property.1 u.property.2 v b) hL₀.le
  rw [tsum_eq_sum (s := s)]
  · unfold s
    rw [Finset.sum_product]
    have hroot (v : Fin L) (b : ℕ) :
        Real.sqrt ((shiftedBinomialLaw n L hL p).real {(v,b)} *
          (shiftedBinomialLaw n L hL q).real {(v,b)}) =
          Real.sqrt (shiftedBinomialBinMass n p v b * shiftedBinomialBinMass n q v b) / L := by
      rw [hm, hm, div_mul_div_comm, ← pow_two,
        Real.sqrt_div (mul_nonneg (shiftedBinomialBinMass_nonneg n p.property.1 p.property.2 v b)
          (shiftedBinomialBinMass_nonneg n q.property.1 q.property.2 v b)),
        Real.sqrt_sq hL₀.le]
    simp_rw [hroot, ← Finset.sum_div]
    unfold shiftedBinomialAffinity shiftedBinomialConditionalAffinity
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    exact Fin.sum_univ_eq_sum_range
      (fun b : ℕ => Real.sqrt (shiftedBinomialBinMass n p v b * shiftedBinomialBinMass n q v b)) (n+1)
  · rintro ⟨v,b⟩ hb
    have hb' : n < b := by simpa [s] using hb
    have hz : shiftedBinomialBinMass n p v b = 0 := by
      unfold shiftedBinomialBinMass
      apply Finset.sum_eq_zero
      intro k _
      have hk := shiftedCountBin_le v k
      rw [ite_eq_right (show (k.val + v.val) / L ≠ b by omega)]
    rw [hm, hz, zero_div, zero_mul, Real.sqrt_zero]

private theorem bin_square_difference (n : ℕ) {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (v : Fin L) :
    ∑ b : Fin (n + 1), (Real.sqrt (shiftedBinomialBinMass n q v b) -
      Real.sqrt (shiftedBinomialBinMass n p v b)) ^ 2 =
      2 * (1 - shiftedBinomialConditionalAffinity n p q v) := by
  have he (b : Fin (n + 1)) :
      (Real.sqrt (shiftedBinomialBinMass n q v b) - Real.sqrt (shiftedBinomialBinMass n p v b)) ^ 2 =
        shiftedBinomialBinMass n p v b + shiftedBinomialBinMass n q v b -
          2 * Real.sqrt (shiftedBinomialBinMass n p v b * shiftedBinomialBinMass n q v b) := by
    have hp0 := shiftedBinomialBinMass_nonneg n hp hp' v b
    have hq0 := shiftedBinomialBinMass_nonneg n hq hq' v b
    rw [Real.sqrt_mul hp0]
    nlinarith only [Real.sq_sqrt hp0, Real.sq_sqrt hq0]
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    shiftedBinomialBinMass_total, shiftedBinomialConditionalAffinity]
  ring

private theorem shiftedBinomialConditionalAffinity_le_one (n : ℕ) {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (v : Fin L) :
    shiftedBinomialConditionalAffinity n p q v ≤ 1 := by
  have hs : 0 ≤ ∑ b : Fin (n + 1), (Real.sqrt (shiftedBinomialBinMass n q v b) -
      Real.sqrt (shiftedBinomialBinMass n p v b)) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [bin_square_difference n hp hp' hq hq' v] at hs
  linarith

/-- Visible threshold differences force separation for the conditional bin law. -/
theorem shiftedBinomialConditionalAffinity_visible_tail (n k : ℕ) {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (v : Fin L) (hv : (k + v.val) % L = 0) :
    (binomialTailMass n k q - binomialTailMass n k p) ^ 2 ≤
      8 * (1 - shiftedBinomialConditionalAffinity n p q v) := by
  let P (b : Fin (n + 1)) := shiftedBinomialBinMass n p v b
  let Q (b : Fin (n + 1)) := shiftedBinomialBinMass n q v b
  let f (b : Fin (n + 1)) := Real.sqrt (Q b) - Real.sqrt (P b)
  let g (b : Fin (n + 1)) := if (k + v.val) / L ≤ b.val then Real.sqrt (Q b) + Real.sqrt (P b) else 0
  have hfg : ∑ b, f b * g b = binomialTailMass n k q - binomialTailMass n k p := by
    rw [← shiftedBinomialBinMass_visible_tail n k p v hv, ← shiftedBinomialBinMass_visible_tail n k q v hv,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [f, g, P, Q]
    split_ifs
    · nlinarith only [Real.sq_sqrt (shiftedBinomialBinMass_nonneg n hp hp' v b),
        Real.sq_sqrt (shiftedBinomialBinMass_nonneg n hq hq' v b)]
    · ring
  have hg : ∑ b, (g b) ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ b, 2 * (Q b + P b) := by
        apply Finset.sum_le_sum
        intro b _
        dsimp [g]
        have hp0 := shiftedBinomialBinMass_nonneg n hp hp' v b
        have hq0 := shiftedBinomialBinMass_nonneg n hq hq' v b
        split_ifs
        · nlinarith only [sq_nonneg (Real.sqrt (Q b) - Real.sqrt (P b)),
            Real.sq_sqrt hp0, Real.sq_sqrt hq0]
        · simpa only [zero_pow (by decide : 2 ≠ 0)] using
            mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg hq0 hp0)
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, P, Q, shiftedBinomialBinMass_total]
        norm_num
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hf : 0 ≤ ∑ b, (f b) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [hfg] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left hg hf)
  dsimp [f, Q, P] at hh
  rw [bin_square_difference n hp hp' hq hq' v] at hh
  linarith

/-- The offset at which an integer count threshold becomes an exact bin
threshold. -/
def shiftedBinomialVisibleOffset (L : ℕ) (hL : 0 < L) (k : ℕ) : Fin L :=
  ⟨(L - k % L) % L, Nat.mod_lt _ hL⟩

theorem shiftedBinomialVisibleOffset_mod (L : ℕ) (hL : 0 < L) (k : ℕ) :
    (k + (shiftedBinomialVisibleOffset L hL k).val) % L = 0 := by
  dsimp [shiftedBinomialVisibleOffset]
  rw [Nat.add_mod]
  have h := Nat.mod_lt k hL
  by_cases hk : k % L = 0
  · simp only [hk, Nat.sub_zero, Nat.mod_self, zero_add, Nat.zero_mod]
  · have hsub : L - k % L < L := by omega
    rw [Nat.mod_mod, Nat.mod_eq_of_lt hsub, show k % L + (L - k % L) = L by omega, Nat.mod_self]

/-- A consecutive block of at most `L` thresholds uses distinct offsets. -/
theorem shiftedBinomialVisibleOffset_block_injective (L : ℕ) (hL : 0 < L) (a s : ℕ) (hs : s ≤ L) :
    Function.Injective (fun i : Fin s => shiftedBinomialVisibleOffset L hL (a + i.val)) := by
  intro i j hij
  let v := shiftedBinomialVisibleOffset L hL (a + i.val)
  have hi := shiftedBinomialVisibleOffset_mod L hL (a + i.val)
  have hj := shiftedBinomialVisibleOffset_mod L hL (a + j.val)
  change shiftedBinomialVisibleOffset L hL (a + i.val) =
    shiftedBinomialVisibleOffset L hL (a + j.val) at hij
  rw [← hij] at hj
  have hm : a + i.val + v.val ≡ a + j.val + v.val [MOD L] := hi.trans hj.symm
  have hij' := (Nat.ModEq.add_left_cancel' a (Nat.ModEq.add_right_cancel' v.val hm)).eq_of_lt_of_lt
    (i.isLt.trans_le hs) (j.isLt.trans_le hs)
  exact Fin.ext hij'

private theorem local_binomialTailMass_gap :
    ∃ c > (0 : ℝ), ∀ (n k : ℕ) (p q : ℝ), 16 ≤ n →
      1 / 4 ≤ p → p ≤ q → q ≤ 3 / 4 →
      q - p ≤ 1 / (8 * Real.sqrt (n : ℝ)) →
      |(k : ℝ) - (n : ℝ) * p| ≤ Real.sqrt (n : ℝ) / 8 →
      c * Real.sqrt (n : ℝ) * (q - p) ≤ binomialTailMass n k q - binomialTailMass n k p := by
  obtain ⟨c, hc, h⟩ := binomialTailMass_local_derivative_lower
  refine ⟨c, hc, ?_⟩
  intro n k p q hn hp hpq hq hwidth hk
  rcases hpq.eq_or_lt with rfl | hpq
  · simp
  obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_slope (binomialTailMass n k) hpq
    (fun t ht => by obtain ⟨d, hd, -⟩ := h n k p q t hn hp ht.1 ht.2 hq hwidth hk
                    exact hd.continuousAt.continuousWithinAt)
    (fun t ht => by obtain ⟨d, hd, -⟩ := h n k p q t hn hp ht.1.le ht.2.le hq hwidth hk
                    exact hd.differentiableAt.differentiableWithinAt)
  obtain ⟨d, hd, _, hl⟩ := h n k p q x hn hp hx.1.le hx.2.le hq hwidth hk
  rw [hd.deriv] at hx'
  apply (le_div_iff₀ (sub_pos.mpr hpq)).1
  rwa [← hx']

private theorem binomialTailMass_monotone_interior (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    MonotoneOn (binomialTailMass n k) (Ioo (0 : ℝ) 1) := by
  cases n with
  | zero => omega
  | succ n =>
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · intro p hp
      exact (hasDerivAt_binomialTailMass n k hk hkn hp.1 hp.2).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro p hp
      exact (hasDerivAt_binomialTailMass n k hk hkn hp.1 hp.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro p hp
      rw [(hasDerivAt_binomialTailMass n k hk hkn hp.1 hp.2).deriv]
      exact mul_nonneg (by positivity) (bernoulliCountMass_nonneg n hp.1.le hp.2.le _)

private theorem clipped_binomialTailMass_gap :
    ∃ c > (0 : ℝ), ∀ (n k : ℕ) (p q : ℝ), 16 ≤ n →
      1 / 4 ≤ p → p ≤ q → q ≤ 3 / 4 →
      |(k : ℝ) - (n : ℝ) * p| ≤ Real.sqrt (n : ℝ) / 8 →
      c * Real.sqrt (n : ℝ) * min (q - p) (1 / (8 * Real.sqrt (n : ℝ))) ≤
        binomialTailMass n k q - binomialTailMass n k p := by
  obtain ⟨c, hc, h⟩ := local_binomialTailMass_gap
  refine ⟨c, hc, ?_⟩
  intro n k p q hn hp hpq hq hk
  let ρ := Real.sqrt (n : ℝ)
  let r := min (q - p) (1 / (8 * ρ))
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ : (1 : ℝ) ≤ ρ := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by linarith)
  have hρsq : ρ^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hr₀ : 0 ≤ r := le_min (sub_nonneg.mpr hpq) (by positivity)
  have hp₀ : 0 < p := by linarith only [hp]
  have hq₁ : q < 1 := by linarith only [hq]
  have hrq : p + r ≤ q := by linarith only [min_le_left (q-p) (1/(8*ρ))]
  have hpr : p ≤ p + r := by linarith only [hr₀]
  have hpu : p ≤ 3/4 := hpq.trans hq
  have hρn : ρ ≤ (n : ℝ) := by nlinarith only [hρ, hρsq]
  have hnp₁ : (n : ℝ) / 4 ≤ (n : ℝ) * p := by
    nlinarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) n)]
  have hnp₂ : (n : ℝ) * p ≤ (n : ℝ) * (3/4) :=
    mul_le_mul_of_nonneg_left hpu (Nat.cast_nonneg n)
  have hk₀ : (0 : ℝ) < k := by
    obtain ⟨hk', -⟩ := abs_le.mp hk
    change -(ρ / 8) ≤ (k : ℝ) - (n : ℝ) * p at hk'
    linarith only [hk', hnp₁, hρn, hnR]
  have hkn : (k : ℝ) ≤ n := by
    obtain ⟨-, hk'⟩ := abs_le.mp hk
    change (k : ℝ) - (n : ℝ) * p ≤ ρ / 8 at hk'
    linarith only [hk', hnp₂, hρn, hnR]
  have gap := h n k p (p+r) hn hp hpr (hrq.trans hq)
    (by nlinarith only [min_le_right (q-p) (1/(8*ρ))]) hk
  have mono := binomialTailMass_monotone_interior n k (by exact_mod_cast hk₀) (by exact_mod_cast hkn)
    (show p+r ∈ Ioo (0 : ℝ) 1 from ⟨hp₀.trans_le hpr, hrq.trans_lt hq₁⟩)
    (show q ∈ Ioo (0 : ℝ) 1 from ⟨hp₀.trans_le hpq, hq₁⟩) hrq
  change c * ρ * r ≤ _
  linarith only [gap, mono]

private theorem avg_deficit_block (n L : ℕ) (hL : 0 < L) (a s : ℕ) (hs : s ≤ L)
    {p q z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ∀ i : Fin s, z ≤ 1 - shiftedBinomialConditionalAffinity n p q
      (shiftedBinomialVisibleOffset L hL (a + i.val))) :
    (s : ℝ) * z ≤ (L : ℝ) * (1 - shiftedBinomialAffinity n L p q) := by
  let f := fun i : Fin s => shiftedBinomialVisibleOffset L hL (a + i.val)
  let d := fun v : Fin L => 1 - shiftedBinomialConditionalAffinity n p q v
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ = ∑ _ : Fin s, z := by simp
    _ ≤ ∑ i : Fin s, d (f i) := Finset.sum_le_sum (fun i _ => h i)
    _ = ∑ v ∈ Finset.univ.image f, d v := by
      rw [Finset.sum_image (shiftedBinomialVisibleOffset_block_injective L hL a s hs).injOn]
    _ ≤ ∑ v : Fin L, d v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => sub_nonneg.mpr (shiftedBinomialConditionalAffinity_le_one n hp hp' hq hq' v))
    _ = _ := by
      unfold shiftedBinomialAffinity
      simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      field_simp [hL₀.ne']

private theorem ceil_floor_thresholdBlock {u w : ℝ} (hu : 0 ≤ u) (hw : 1 ≤ w) :
    ∃ a m : ℕ, w / 2 ≤ (m : ℝ) ∧ ∀ i : ℕ, i < m →
      u ≤ ((a + i : ℕ) : ℝ) ∧ ((a + i : ℕ) : ℝ) ≤ u + w := by
  let a := ⌈u⌉₊
  let m := ⌊w⌋₊
  have ha := Nat.le_ceil u
  have ha' := Nat.ceil_lt_add_one hu
  have hm : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using hw)
  have hm' := Nat.floor_le (show 0 ≤ w by linarith)
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmw := Nat.lt_floor_add_one w
  refine ⟨a, m, by linarith only [hmR, hmw], ?_⟩
  intro i hi
  have hi' : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
  push_cast
  constructor
  · dsimp [a]
    linarith only [ha, Nat.cast_nonneg (α := ℝ) i]
  · dsimp [a, m] at hi' ⊢
    linarith only [ha', hm', hi']

private theorem thresholdBlock_scale (L m : ℕ) (hL : 0 < L) {a t : ℝ}
    (ha : 1 ≤ a) (ht : t ≤ a * (m : ℝ)) :
    min 1 (t / (L : ℝ)) ≤ a * (((min m L : ℕ) : ℝ) / L) := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have h : min (L : ℝ) t ≤ a * (((min m L : ℕ) : ℝ)) := by
    by_cases hLm : L ≤ m
    · rw [min_eq_right hLm]
      exact (min_le_left _ _).trans (by nlinarith only [ha, hL₀])
    · rw [min_eq_left (Nat.le_of_not_ge hLm)]
      exact (min_le_right _ _).trans ht
  calc
    _ = min ((L : ℝ) / L) (t / (L : ℝ)) := by rw [div_self hL₀.ne']
    _ = min (L : ℝ) t / L := min_div_div_right hL₀.le _ _
    _ ≤ (a * (((min m L : ℕ) : ℝ))) / L := div_le_div_of_nonneg_right h hL₀.le
    _ = _ := by ring

/-- Uniform affinity separation of the actual joint binomial release, capped at
the local scale. The result keeps the factor `min 1 (sqrt n / L)`. -/
theorem shiftedBinomialAffinity_clipped_gap :
    ∃ C > (0 : ℝ), ∀ (n L : ℕ), 16 ≤ n → 0 < L →
      ∀ p q : ℝ, 1 / 4 ≤ p → p ≤ q → q ≤ 3 / 4 →
      C * (n : ℝ) * (min (q - p) (1 / (8 * Real.sqrt (n : ℝ))))^2 *
        min 1 (Real.sqrt (n : ℝ) / L) ≤ 1 - shiftedBinomialAffinity n L p q := by
  obtain ⟨c, hc, hgap⟩ := clipped_binomialTailMass_gap
  refine ⟨c^2 / 64, by positivity, ?_⟩
  intro n L hn hL p q hp hpq hq
  let ρ := Real.sqrt (n : ℝ)
  let r := min (q - p) (1 / (8 * ρ))
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hρsq : ρ^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hρ : (4 : ℝ) ≤ ρ := by
    have h : Real.sqrt (16 : ℝ) = 4 := by simp [show (16 : ℝ) = 4^2 by norm_num]
    rw [← h]
    exact Real.sqrt_le_sqrt hnR
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hq₀ : 0 ≤ q := by linarith only [hp, hpq]
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hp₁ : p ≤ 1 := by linarith only [hpq, hq]
  have hq₁ : q ≤ 1 := by linarith only [hq]
  have hnp : (n : ℝ) / 4 ≤ (n : ℝ) * p := by nlinarith
  have hz : 0 ≤ (n : ℝ) * p - ρ / 8 := by nlinarith only [hnp, hρsq, hρ, hρ₀]
  obtain ⟨a, m, hm, hblock⟩ := ceil_floor_thresholdBlock hz
    (show 1 ≤ ρ / 4 by linarith only [hρ])
  let s := min m L
  have hr : 0 ≤ r := le_min (sub_nonneg.mpr hpq) (by positivity)
  let z := (c * ρ * r)^2 / 8
  have hs : s ≤ L := min_le_right _ _
  have hsM : s ≤ m := min_le_left _ _
  have hterm (i : Fin s) : z ≤ 1 - shiftedBinomialConditionalAffinity n p q
      (shiftedBinomialVisibleOffset L hL (a + i.val)) := by
    obtain ⟨hb, hb'⟩ := hblock i.val (i.isLt.trans_le hsM)
    have hk : |((a + i.val : ℕ) : ℝ) - (n : ℝ) * p| ≤ Real.sqrt (n : ℝ) / 8 := by
      change |((a + i.val : ℕ) : ℝ) - (n : ℝ) * p| ≤ ρ / 8
      rw [abs_le]
      constructor <;> linarith only [hb, hb']
    have hg := hgap n (a + i.val) p q hn hp hpq hq hk
    have hsg : (c * ρ * r)^2 ≤ (binomialTailMass n (a + i.val) q - binomialTailMass n (a + i.val) p)^2 :=
      (sq_le_sq₀ (by positivity) (by linarith only [hg, mul_nonneg (mul_nonneg hc.le hρ₀) hr])).2 hg
    have hh := shiftedBinomialConditionalAffinity_visible_tail n (a + i.val) hp₀ hp₁ hq₀ hq₁
      (shiftedBinomialVisibleOffset L hL (a + i.val)) (shiftedBinomialVisibleOffset_mod L hL _)
    exact (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using hsg.trans hh)
  have havg := avg_deficit_block n L hL a s hs hp₀ hp₁ hq₀ hq₁ hterm
  have hscale : min 1 (ρ / (L : ℝ)) ≤ 8 * ((s : ℝ) / L) :=
    thresholdBlock_scale L m hL (by norm_num) (by linarith only [hm])
  calc
    _ ≤ (c^2 / 64) * (n : ℝ) * r^2 * (8 * ((s : ℝ) / L)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = ((s : ℝ) * z) / L := by dsimp [z]; rw [← hρsq]; ring
    _ ≤ _ := (div_le_iff₀ hL₀).2 (by simpa only [mul_comm] using havg)

/-- The unclipped form when the separation is in the local window. -/
theorem shiftedBinomialAffinity_local_gap :
    ∃ C > (0 : ℝ), ∀ (n L : ℕ), 16 ≤ n → 0 < L →
      ∀ p q : ℝ, 1 / 4 ≤ p → p ≤ q → q ≤ 3 / 4 →
      q - p ≤ 1 / (8 * Real.sqrt (n : ℝ)) →
      C * (n : ℝ) * (q - p)^2 * min 1 (Real.sqrt (n : ℝ) / L) ≤
        1 - shiftedBinomialAffinity n L p q := by
  obtain ⟨C, hC, h⟩ := shiftedBinomialAffinity_clipped_gap
  exact ⟨C, hC, fun n L hn hL p q hp hpq hq hw => by
    simpa only [min_eq_left hw] using h n L hn hL p q hp hpq hq⟩

private theorem binomialEventMass_le_quarter (n : ℕ) (hn : 0 < n)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (E : Fin (n + 1) → Prop) [DecidablePred E]
    (hE : ∀ j, E j → (n : ℝ) ≤ ((j.val : ℝ) - (n : ℝ) * p)^2) :
    ∑ j : Fin (n + 1), bernoulliCountMass n p j * (if E j then 1 else 0) ≤ 1 / 4 := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_of_mul_le_mul_left (a := (n : ℝ)) ?_ hn₀)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j : Fin (n + 1), ((j.val : ℝ) - (n : ℝ) * p)^2 * bernoulliCountMass n p j := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : E j
      · simp only [ite_eq_left hj, mul_one]
        exact mul_le_mul_of_nonneg_right (hE j hj) (bernoulliCountMass_nonneg n hp hp' j)
      · simp only [ite_eq_right hj, mul_zero]
        exact mul_nonneg (sq_nonneg _) (bernoulliCountMass_nonneg n hp hp' j)
    _ = (n : ℝ) * p * (1 - p) := bernoulliCountMass_centered_secondMoment n p
    _ ≤ (n : ℝ) * (1 / 4) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (p - 1 / 2)]) hn₀.le

private theorem binomialTailMass_le_quarter (n k : ℕ) (hn : 0 < n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : (n : ℝ) * p + Real.sqrt (n : ℝ) ≤ k) :
    binomialTailMass n k p ≤ 1 / 4 := by
  apply binomialEventMass_le_quarter n hn hp hp' (fun j => k ≤ j.val)
  intro j hj
  have hj' : (k : ℝ) ≤ j.val := by exact_mod_cast hj
  have ht : Real.sqrt (n : ℝ) ≤ (j.val : ℝ) - (n : ℝ) * p := by linarith only [hk, hj']
  calc
    _ = Real.sqrt (n : ℝ)^2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
    _ ≤ _ := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans ht)).2 ht

private theorem binomialTailMass_three_quarters_le (n k : ℕ) (hn : 0 < n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : (k : ℝ) ≤ (n : ℝ) * p - Real.sqrt (n : ℝ)) :
    3 / 4 ≤ binomialTailMass n k p := by
  have h := binomialEventMass_le_quarter n hn hp hp' (fun j => j.val < k) (by
    intro j hj
    have hj' : (j.val : ℝ) ≤ k := by exact_mod_cast hj.le
    have ht : Real.sqrt (n : ℝ) ≤ (n : ℝ) * p - (j.val : ℝ) := by linarith only [hk, hj']
    calc
      _ = Real.sqrt (n : ℝ)^2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
      _ ≤ ((n : ℝ) * p - (j.val : ℝ)) ^ 2 :=
        (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans ht)).2 ht
      _ = _ := by ring)
  have he : binomialTailMass n k p +
      (∑ j : Fin (n + 1), bernoulliCountMass n p j * (if j.val < k then 1 else 0)) = 1 := by
    unfold binomialTailMass
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ j : Fin (n + 1), bernoulliCountMass n p j := ?_
      _ = 1 := bernoulliCountMass_sum n p
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < k
    · simp [hj, Nat.not_le_of_lt hj]
    · simp [hj, Nat.le_of_not_lt hj]
  linarith only [h, he]

/-- For well-separated means, the public offset reveals enough informative
thresholds to produce a deficit of order `min 1 (n * (q-p) / L)`. -/
theorem shiftedBinomialAffinity_separated_gap {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hΔ : 8 / Real.sqrt (n : ℝ) ≤ q - p) :
    (1 / 128) * min 1 ((n : ℝ) * (q - p) / L) ≤ 1 - shiftedBinomialAffinity n L p q := by
  let ρ := Real.sqrt (n : ℝ)
  let w := (n : ℝ) * (q - p)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnR' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρsq : ρ^2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hρ : (1 : ℝ) ≤ ρ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hnR'
  have hρ₀ : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ
  have hw : 8 * ρ ≤ w := calc
    _ = ρ * (ρ * (8 / ρ)) := by field_simp
    _ ≤ ρ * (ρ * (q - p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ hρ₀.le) hρ₀.le
    _ = _ := by dsimp [w]; rw [← hρsq]; ring
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hz : 0 ≤ (n : ℝ) * p + ρ := by positivity
  obtain ⟨a, m, hm, hblock⟩ := ceil_floor_thresholdBlock hz
    (show 1 ≤ w / 2 by linarith only [hρ, hw])
  let s := min m L
  have hs : s ≤ L := min_le_right _ _
  have hsM : s ≤ m := min_le_left _ _
  have hterm (i : Fin s) : 1 / 32 ≤ 1 - shiftedBinomialConditionalAffinity n p q
      (shiftedBinomialVisibleOffset L hL (a + i.val)) := by
    obtain ⟨hb, hb'⟩ := hblock i.val (i.isLt.trans_le hsM)
    have hbq : ((a + i.val : ℕ) : ℝ) ≤ (n : ℝ) * q - ρ := by
      dsimp [w] at hw hb'
      linarith only [hb', hw, hρ₀]
    have htp := binomialTailMass_le_quarter n (a + i.val) hn hp (hpq.trans hq) hb
    have htq := binomialTailMass_three_quarters_le n (a + i.val) hn (hp.trans hpq) hq hbq
    have hg : 1 / 2 ≤ binomialTailMass n (a + i.val) q - binomialTailMass n (a + i.val) p :=
      by linarith only [htp, htq]
    have hsg : (1 / 2 : ℝ)^2 ≤ (binomialTailMass n (a + i.val) q - binomialTailMass n (a + i.val) p)^2 :=
      (sq_le_sq₀ (by norm_num) (by linarith only [hg])).2 hg
    have hh := shiftedBinomialConditionalAffinity_visible_tail n (a + i.val) hp (hpq.trans hq)
      (hp.trans hpq) hq (shiftedBinomialVisibleOffset L hL (a + i.val))
      (shiftedBinomialVisibleOffset_mod L hL _)
    have := hsg.trans hh
    linarith only [this]
  have havg := avg_deficit_block n L hL a s hs hp (hpq.trans hq) (hp.trans hpq) hq hterm
  have hscale : min 1 (w / (L : ℝ)) ≤ 4 * ((s : ℝ) / L) :=
    thresholdBlock_scale L m hL (by norm_num) (by linarith only [hm])
  calc
    _ ≤ (1 / 128) * (4 * ((s : ℝ) / L)) := mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ = ((s : ℝ) * (1 / 32)) / L := by ring
    _ ≤ _ := (div_le_iff₀ hL₀).2 (by simpa only [mul_comm] using havg)

private theorem binomialTailMass_small_gap {n : ℕ} (hn : 0 < n) (hn' : n < 16)
    {p q : ℝ} (hp : 1 / 4 ≤ p) (hpq : p ≤ q) (hq : q ≤ 3 / 4) :
    (1 / 4 : ℝ)^15 * (q - p) ≤ binomialTailMass n 1 q - binomialTailMass n 1 p := by
  cases n with
  | zero => omega
  | succ n =>
    have hderiv (x : ℝ) (hx : x ∈ Icc p q) : HasDerivAt (binomialTailMass (n + 1) 1)
        ((n + 1 : ℝ) * (1 - x)^n) x := by
      have hd := hasDerivAt_binomialTailMass n 1 (by omega) (by omega)
        (p := x) (by linarith only [hp, hx.1]) (by linarith only [hq, hx.2])
      simpa [bernoulliCountMass] using hd
    rcases hpq.eq_or_lt with rfl | hpq
    · simp
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope (binomialTailMass (n + 1) 1) hpq
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    rw [(hderiv x (Ioo_subset_Icc_self hx)).deriv] at he
    apply (le_div_iff₀ (sub_pos.mpr hpq)).mp
    rw [← he]
    have hbase : (1/4:ℝ) ≤ 1 - x := by linarith only [hq, hx.2]
    calc
      _ ≤ (1/4:ℝ)^n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ (1 - x)^n := pow_le_pow_left₀ (by norm_num) hbase _
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans hbase) _) (by linarith)

private theorem shiftedBinomialAffinity_small_gap {n L : ℕ} (hn : 0 < n) (hn' : n < 16) (hL : 0 < L)
    {p q : ℝ} (hp : 1 / 4 ≤ p) (hpq : p ≤ q) (hq : q ≤ 3 / 4) :
    ((1 / 4 : ℝ)^30 / 8) * (q-p)^2 / (L:ℝ) ≤ 1 - shiftedBinomialAffinity n L p q := by
  let c := (1/4:ℝ)^15
  let z := (c*(q-p))^2 / 8
  have h₀ : 0 ≤ p := by linarith only [hp]
  have h₁ : q ≤ 1 := by linarith only [hq]
  have hs : (1 : ℕ) ≤ L := hL
  have hterm (i : Fin 1) : z ≤ 1 - shiftedBinomialConditionalAffinity n p q
      (shiftedBinomialVisibleOffset L hL (1 + i.val)) := by
    have hi : i.val = 0 := by have := i.isLt; omega
    simp only [hi, add_zero]
    have hg := binomialTailMass_small_gap hn hn' hp hpq hq
    have hg₀ : 0 ≤ c * (q-p) := mul_nonneg (by positivity) (sub_nonneg.mpr hpq)
    have hsg : (c * (q-p))^2 ≤ (binomialTailMass n 1 q - binomialTailMass n 1 p)^2 :=
      (sq_le_sq₀ hg₀ (hg₀.trans hg)).2 hg
    have hh := shiftedBinomialConditionalAffinity_visible_tail n 1 h₀ (hpq.trans h₁)
      (h₀.trans hpq) h₁ (shiftedBinomialVisibleOffset L hL 1)
      (shiftedBinomialVisibleOffset_mod L hL 1)
    exact (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using hsg.trans hh)
  have havg := avg_deficit_block n L hL 1 1 hs h₀ (hpq.trans h₁) (h₀.trans hpq) h₁ hterm
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  calc
    _ = z / (L:ℝ) := by dsimp [z, c]; ring
    _ ≤ _ := (div_le_iff₀ hL₀).2 (by simpa only [Nat.cast_one, one_mul, mul_comm] using havg)

/-- The single-site count-specific separation profile with quantization width `L`. -/
def shiftedBinomialProfile (n L : ℕ) (x : ℝ) : ℝ :=
  min ((n : ℝ) * min 1 (Real.sqrt (n : ℝ) / L) * x^2) ((n : ℝ) * x / L)

theorem shiftedBinomialProfile_nonneg (n L : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ shiftedBinomialProfile n L x := by
  unfold shiftedBinomialProfile
  exact le_min (mul_nonneg (mul_nonneg (by positivity) (le_min (by norm_num) (by positivity))) (sq_nonneg _))
    (by positivity)

/-- The affinity deficit binds at the quadratic or linear profile, capped at one. -/
theorem shiftedBinomialAffinity_profile_gap :
    ∃ C > (0 : ℝ), ∀ (n L : ℕ), 0 < n → 0 < L →
      ∀ p q : ℝ, 1 / 4 ≤ p → p ≤ q → q ≤ 3 / 4 →
      C * min 1 (shiftedBinomialProfile n L (q-p)) ≤ 1 - shiftedBinomialAffinity n L p q := by
  obtain ⟨c, hc, hclip⟩ := shiftedBinomialAffinity_clipped_gap
  let b := (1 / 4 : ℝ)^30 / 8
  let C := min (c / 4096) (min (1 / 128) (b / 64))
  have hC : 0 < C := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hCc : C ≤ c / 4096 := min_le_left _ _
  have hCd : C ≤ 1 / 128 := (min_le_right _ _).trans (min_le_left _ _)
  have hCb : C ≤ b / 64 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C, hC, ?_⟩
  intro n L hn hL p q hp hpq hq
  let ρ := Real.sqrt (n : ℝ)
  let a := min 1 (ρ / (L:ℝ))
  let x := q - p
  let ψ := shiftedBinomialProfile n L x
  have hx : 0 ≤ x := sub_nonneg.mpr hpq
  have hψ : 0 ≤ ψ := shiftedBinomialProfile_nonneg n L hx
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have ha : 0 ≤ a := le_min (by norm_num) (by positivity)
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  have hρsq : ρ^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hψa : ψ ≤ (n:ℝ) * a * x^2 := min_le_left _ _
  have hψb : ψ ≤ (n:ℝ) * x / (L:ℝ) := min_le_right _ _
  have hmin : 0 ≤ min 1 ψ := le_min (by norm_num) hψ
  by_cases hn' : n < 16
  · have h := shiftedBinomialAffinity_small_gap hn hn' hL hp hpq hq
    have hnR : (n:ℝ) ≤ 16 := by exact_mod_cast hn'.le
    have hρ' : ρ ≤ 4 := by
      have h' : Real.sqrt (16:ℝ) = 4 := by simp [show (16:ℝ) = 4^2 by norm_num]
      rw [← h']
      exact Real.sqrt_le_sqrt hnR
    have haux : ψ ≤ 64 * x^2 / (L:ℝ) := by
      calc
        _ ≤ (n:ℝ) * a * x^2 := hψa
        _ ≤ (n:ℝ) * (ρ / (L:ℝ)) * x^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) (sq_nonneg _)
        _ = ((n:ℝ) * ρ) * x^2 / (L:ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by nlinarith only [hnR, hρ', hρ]) (sq_nonneg _)) hL₀.le
    calc
      _ ≤ (b / 64) * min 1 ψ := mul_le_mul_of_nonneg_right hCb hmin
      _ ≤ (b / 64) * (64 * x^2 / (L:ℝ)) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans haux) (by positivity)
      _ = b * x^2 / (L:ℝ) := by ring
      _ ≤ _ := h
  · have hn16 : 16 ≤ n := Nat.le_of_not_gt hn'
    by_cases hsep : 8 / ρ ≤ x
    · calc
        _ ≤ (1 / 128) * min 1 ψ := mul_le_mul_of_nonneg_right hCd hmin
        _ ≤ (1 / 128) * min 1 ((n:ℝ) * x / (L:ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_min le_rfl hψb) (by norm_num)
        _ ≤ _ := shiftedBinomialAffinity_separated_gap hn hL (by linarith only [hp]) hpq
          (by linarith only [hq]) hsep
    · have h := hclip n L hn16 hL p q hp hpq hq
      change c * (n:ℝ) * min x (1/(8*ρ))^2 * a ≤ _ at h
      have hxmin : x / 64 ≤ min x (1/(8*ρ)) := by
        apply le_min
        · linarith only [hx]
        · have he : (8 / ρ) / 64 = 1 / (8 * ρ) := by ring
          rw [← he]
          exact div_le_div_of_nonneg_right (le_of_not_ge hsep) (by norm_num)
      have hmin₀ : 0 ≤ min x (1/(8*ρ)) :=
        le_min hx (by positivity)
      have hs := (sq_le_sq₀ (show 0 ≤ x/64 by positivity) hmin₀).2 hxmin
      calc
        _ ≤ (c / 4096) * min 1 ψ := mul_le_mul_of_nonneg_right hCc hmin
        _ ≤ (c / 4096) * ((n:ℝ) * a * x^2) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hψa) (by positivity)
        _ = (c * (n:ℝ) * a) * (x/64)^2 := by ring
        _ ≤ (c * (n:ℝ) * a) * min x (1/(8*ρ))^2 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = c * (n:ℝ) * min x (1/(8*ρ))^2 * a := by ring
        _ ≤ _ := h

end FormalDP
end
