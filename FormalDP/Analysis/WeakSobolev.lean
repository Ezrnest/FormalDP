import FormalDP.Analysis.Gagliardo

/-!
# Inhomogeneous Sobolev norms on the unit cube

The integer-order part sums the L² norms of weak derivatives up to
order m. For a fractional remainder 0 < s < 1 only the derivatives of
order m contribute a Gagliardo seminorm. Nondecreasing words represent
multi-indices, so each mixed derivative is counted once.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem

variable {d m p : ℕ} {s N : ℝ}

def HasWeakJet (m : ℕ) (f : Box d → ℝ) (D : List (Fin d) → Box d → ℝ) : Prop :=
  D [] = f ∧ (∀ w, w.length ≤ m → MemLp (D w) 2 (uniform d)) ∧
    ∀ w, w.length < m → ∀ i, WeakPartial i (D w) (D (i :: w))

theorem hasWeakJet_series (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ) (m : ℕ) :
    HasWeakJet m (series j 0 a) (jet j a) :=
  ⟨rfl, fun w _ => (jet_continuous j a w).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), fun w _ i => jet_cons j a i w⟩

def multiIndices (d r : ℕ) : Finset (Fin r → Fin d) := by
  classical
  exact Finset.univ.filter Monotone

theorem multiIndices_card_le (d r : ℕ) : (multiIndices d r).card ≤ d^r := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ (multiIndices d r)

def derivativeEnergy (f : Box d → ℝ) (s : ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂uniform d) + if s = 0 then 0 else gagliardo s f

def weakNormSq (m : ℕ) (s : ℝ) (D : List (Fin d) → Box d → ℝ) : ℝ≥0∞ :=
  ∑ r ∈ Finset.range (m+1), ∑ w ∈ multiIndices d r,
    derivativeEnergy (D (List.ofFn w)) (if r = m then s else 0)

def fractionalCost (d : ℕ) (s : ℝ) := if s = 0 then 0 else gagliardoCost d s

theorem fractionalCost_nonneg (d : ℕ) (hs : 0 ≤ s) (hs' : s < 1) : 0 ≤ fractionalCost d s := by
  unfold fractionalCost
  split_ifs with h
  · exact le_rfl
  · exact gagliardoCost_nonneg d (hs.lt_of_ne (Ne.symm h)) hs'

def weakCost (d m : ℕ) (s : ℝ) :=
  ∑ r ∈ Finset.range (m+1),
    (d : ℝ)^r * ((1 + fractionalCost d s) * ((4 * Real.pi)^2)^r)

theorem weakCost_pos (d m : ℕ) (hs : 0 ≤ s) (hs' : s < 1) : 0 < weakCost d m s := by
  have hc := fractionalCost_nonneg d hs hs'
  refine Finset.sum_pos' (fun r _ => by positivity) ⟨0, Finset.mem_range.mpr (by omega),?_⟩
  rw [pow_zero]
  positivity

theorem jet_lintegral {N : ℝ} (hN : 0 ≤ N) (j : Fin p ↪ (Fin d → ℕ))
    (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N) (a : Fin p → ℝ) (w : List (Fin d)) :
    (∫⁻ x, ENNReal.ofReal ((jet j a w x)^2) ∂uniform d) ≤
      ENNReal.ofReal (((4 * Real.pi * N)^2)^w.length * ∑ r, (a r)^2) := by
  have hi := ((jet_continuous j a w).fun_pow 2).integrable_of_hasCompactSupport
    (μ := uniform d) (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (jet_norm_sq hN j hj a w)

theorem derivativeEnergy_le (hd : 0 < d) (hs : 0 ≤ s) (hs' : s < 1) (hN : 1 ≤ N)
    (j : Fin p ↪ (Fin d → ℕ)) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N)
    (a : Fin p → ℝ) (w : List (Fin d)) (hw : w.length ≤ m) :
    derivativeEnergy (jet j a w) (if w.length = m then s else 0) ≤
      ENNReal.ofReal ((1 + fractionalCost d s) * ((4 * Real.pi)^2)^w.length *
        (N ^ (2*((m : ℝ)+s)) * ∑ r, (a r)^2)) := by
  let W := ∑ r, (a r)^2
  let A := ((4 * Real.pi * N)^2)^w.length * W
  have hN' := zero_lt_one.trans_le hN
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ A := by unfold A; positivity
  have hc := fractionalCost_nonneg d hs hs'
  have ht := Real.one_le_rpow hN (by positivity : 0 ≤ 2*s)
  refine le_trans (b := ENNReal.ofReal ((1 + fractionalCost d s) * (N^(2*s) * A))) ?_ ?_
  · rw [derivativeEnergy, add_mul,one_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((jet_lintegral hN'.le j hj a w).trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hA ht))) ?_
    by_cases hw' : w.length = m
    · simp only [ite_eq_left hw']
      by_cases hz : s = 0
      · rw [ite_eq_left hz]
        exact zero_le
      · rw [ite_eq_right hz, fractionalCost, ite_eq_right hz]
        exact gagliardo_jet hd (hs.lt_of_ne (Ne.symm hz)) hs' hN' j hj a w
    · simp [hw']
  refine ENNReal.ofReal_le_ofReal ?_
  have hscale : N^(2*s) * (N^2)^w.length ≤ N ^ (2*((m : ℝ)+s)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul_natCast hN'.le, ← Real.rpow_add hN']
    exact Real.rpow_le_rpow_of_exponent_le hN (by
      have hh : (w.length : ℝ) ≤ m := by exact_mod_cast hw
      linarith)
  change _ ≤ _ * (N ^ (2*((m : ℝ)+s)) * W)
  calc
    _ = (1 + fractionalCost d s) * ((4 * Real.pi)^2)^w.length *
        ((N^(2*s) * (N^2)^w.length) * W) := by
          unfold A
          rw [mul_pow (4 * Real.pi) N,mul_pow]
          ring
    _ ≤ _ := by gcongr

theorem weakNormSq_le (hd : 0 < d) (hs : 0 ≤ s) (hs' : s < 1) (hN : 1 ≤ N)
    (j : Fin p ↪ (Fin d → ℕ)) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N)
    (a : Fin p → ℝ) (m : ℕ) :
    weakNormSq m s (jet j a) ≤ ENNReal.ofReal
      (weakCost d m s * (N ^ (2*((m : ℝ)+s)) * ∑ r, (a r)^2)) := by
  let W := N ^ (2*((m : ℝ)+s)) * ∑ r, (a r)^2
  have hN' := zero_lt_one.trans_le hN
  have hw : 0 ≤ W := by unfold W; positivity
  have hc := fractionalCost_nonneg d hs hs'
  rw [weakNormSq, weakCost, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_le_sum fun r hr => ?_
  let B := (1 + fractionalCost d s) * ((4 * Real.pi)^2)^r * W
  have hb : 0 ≤ B := by unfold B; positivity
  have he : (∑ _w ∈ multiIndices d r, ENNReal.ofReal B) =
      ENNReal.ofReal (((multiIndices d r).card : ℝ) * B) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hb),Finset.sum_const,nsmul_eq_mul]
  refine le_trans (b := ∑ _w ∈ multiIndices d r, ENNReal.ofReal B) ?_ ?_
  · refine Finset.sum_le_sum fun w _ => ?_
    have hl : (List.ofFn w).length ≤ m := by
      simpa only [List.length_ofFn] using Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    simpa only [B, W, List.length_ofFn] using derivativeEnergy_le hd hs hs' hN j hj a (List.ofFn w) hl
  · rw [he,mul_assoc ((d : ℝ)^r)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by exact_mod_cast multiIndices_card_le d r) hb)

theorem weakCost_zero (d : ℕ) : weakCost d 0 0 = 1 := by
  simp [weakCost, fractionalCost]

theorem multiIndices_zero (d : ℕ) : multiIndices d 0 = Finset.univ := by
  classical
  ext w
  simp only [multiIndices, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact fun {i} => Fin.elim0 i

theorem weakNormSq_zero (D : List (Fin d) → Box d → ℝ) :
    weakNormSq 0 0 D = ∫⁻ x, ENNReal.ofReal ((D [] x)^2) ∂uniform d := by
  simp [weakNormSq, multiIndices_zero, derivativeEnergy, Finset.sum_const]

theorem weakNormSq_integer (m : ℕ) (D : List (Fin d) → Box d → ℝ) :
    weakNormSq m 0 D = ∑ r ∈ Finset.range (m+1), ∑ w ∈ multiIndices d r,
      ∫⁻ x, ENNReal.ofReal ((D (List.ofFn w) x)^2) ∂uniform d := by
  simp only [weakNormSq, ite_self, derivativeEnergy, if_true, add_zero]

theorem weakNormSq_one (D : List (Fin d) → Box d → ℝ) :
    weakNormSq 1 0 D = (∫⁻ x, ENNReal.ofReal ((D [] x)^2) ∂uniform d) +
      ∑ i, ∫⁻ x, ENNReal.ofReal ((D [i] x)^2) ∂uniform d := by
  have he : multiIndices d 1 = Finset.univ := by
    classical
    ext w
    simp only [multiIndices, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun {i j} _ => le_of_eq (congrArg w (Subsingleton.elim i j))
  rw [weakNormSq_integer,Finset.sum_range_succ,← weakNormSq_integer,weakNormSq_zero,he]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ ?_ |> congrArg (_ + ·)
  intro w
  simp [List.ofFn_succ, Equiv.funUnique]

end TrigonometricSystem
end FormalDP
end
