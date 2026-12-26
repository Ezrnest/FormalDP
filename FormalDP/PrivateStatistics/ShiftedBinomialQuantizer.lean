import FormalDP.Privacy.ApproximateDP
import FormalDP.Probability.Counts
import FormalDP.Statistics.Models.BernoulliSample
import FormalDP.Probability.UniformPMF

/-! The public random-offset integer quantizer. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

/-- The announced offset and the bin containing the shifted count. -/
def shiftedCountReport (k : ℕ) (v : Fin L) : Fin L × ℕ := (v, (k + v.val) / L)

/-- The actual joint offset-and-bin channel on integer counts. -/
def shiftedCountKernel (L : ℕ) (hL : 0 < L) : Kernel ℕ (Fin L × ℕ) :=
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  Kernel.ofFunOfCountable fun k =>
    (uniformOfFintype (Fin L)).toMeasure.map (shiftedCountReport k)

instance shiftedCountKernel_isMarkov (L : ℕ) (hL : 0 < L) :
    IsMarkovKernel (shiftedCountKernel L hL) := by
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  constructor
  intro k
  change IsProbabilityMeasure ((uniformOfFintype (Fin L)).toMeasure.map (shiftedCountReport k))
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

theorem shiftedCountKernel_apply (L : ℕ) (hL : 0 < L) (k : ℕ) (A : Set (Fin L × ℕ)) :
    shiftedCountKernel L hL k A =
      letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
      (uniformOfFintype (Fin L)).toMeasure (shiftedCountReport k ⁻¹' A) := by
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  change (uniformOfFintype (Fin L)).toMeasure.map (shiftedCountReport k) A = _
  rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable A).measurableSet]

private theorem shiftedCountReport_changes {L : ℕ} (hL : 0 < L) (k : ℕ) (v : Fin L) :
    shiftedCountReport k v ≠ shiftedCountReport (k + 1) v ↔ (k + v.val) % L = L - 1 := by
  rcases eq_or_lt_of_le (show 1 ≤ L from hL) with h | h
  · subst L
    simp [shiftedCountReport, Nat.mod_one, add_comm, add_left_comm]
  · simp only [shiftedCountReport, ne_eq, Prod.mk.injEq, true_and]
    rw [show k + 1 + v.val = (k + v.val) + 1 by omega,
      Nat.add_div (a := k + v.val) (b := 1) hL,
      Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, add_zero]
    have hmod := Nat.mod_lt (k + v.val) hL
    split_ifs <;> omega

/-- A unit increment changes the reported bin at exactly one offset. -/
theorem shiftedCountReport_existsUnique_change {L : ℕ} (hL : 0 < L) (k : ℕ) :
    ∃! v : Fin L, shiftedCountReport k v ≠ shiftedCountReport (k + 1) v := by
  let w : Fin L := ⟨L - 1 - k % L, by omega⟩
  have hmod := Nat.mod_lt k hL
  refine ⟨w, ?_, ?_⟩
  · change shiftedCountReport k w ≠ shiftedCountReport (k + 1) w
    rw [shiftedCountReport_changes hL, Nat.add_mod, Nat.mod_eq_of_lt w.isLt]
    have hw : k % L + w.val = L - 1 := by dsimp [w]; omega
    rw [hw, Nat.mod_eq_of_lt (by omega)]
  · intro v hv
    rw [shiftedCountReport_changes hL, Nat.add_mod, Nat.mod_eq_of_lt v.isLt] at hv
    apply Fin.ext
    change v.val = L - 1 - k % L
    by_cases hv' : k % L + v.val < L
    · rw [Nat.mod_eq_of_lt hv'] at hv
      omega
    · have he : k % L + v.val = L + (k % L + v.val - L) := by omega
      conv at hv => lhs; lhs; rw [he]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv
      omega

private theorem shiftedCountKernel_apply_le_add_of_report_agrees_off {L : ℕ} (hL : 0 < L)
    (k k' : ℕ) (w : Fin L) (hw : ∀ v, v ≠ w → shiftedCountReport k v = shiftedCountReport k' v)
    (A : Set (Fin L × ℕ)) :
    shiftedCountKernel L hL k A ≤ shiftedCountKernel L hL k' A + (L : ℝ≥0∞)⁻¹ := by
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [shiftedCountKernel_apply, shiftedCountKernel_apply]
  let P := (uniformOfFintype (Fin L)).toMeasure
  have hs : shiftedCountReport k ⁻¹' A ⊆ shiftedCountReport k' ⁻¹' A ∪ {w} := by
    intro v hv
    by_cases h : v = w
    · exact Or.inr h
    · exact Or.inl (show shiftedCountReport k' v ∈ A from hw v h ▸ hv)
  have hwMass : P {w} = (L : ℝ≥0∞)⁻¹ := by
    change (uniformOfFintype (Fin L)).toMeasure {w} = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp
  calc
    P (shiftedCountReport k ⁻¹' A) ≤ P (shiftedCountReport k' ⁻¹' A ∪ {w}) := measure_mono hs
    _ ≤ P (shiftedCountReport k' ⁻¹' A) + P {w} := measure_union_le _ _
    _ = _ := by rw [hwMass]

/-- The joint release is additively private on counts one step apart. -/
theorem shiftedCountKernel_isApproxDP {L : ℕ} (hL : 0 < L) :
    IsApproxDPKernel (shiftedCountKernel L hL) (fun k k' => k + 1 = k' ∨ k' + 1 = k)
      0 (1 / (L : ℝ)) := by
  intro k k' h A _
  simp only [approxDPFactor, Real.exp_zero, ENNReal.ofReal_one, one_mul, approxDPDefect, one_div]
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hL), ENNReal.ofReal_natCast]
  rcases h with h | h
  · subst k'
    obtain ⟨w, _, hw⟩ := shiftedCountReport_existsUnique_change hL k
    exact shiftedCountKernel_apply_le_add_of_report_agrees_off hL _ _ w
      (fun v hv => not_not.mp fun hn => hv (hw v hn)) A
  · subst k
    obtain ⟨w, _, hw⟩ := shiftedCountReport_existsUnique_change hL k'
    exact shiftedCountKernel_apply_le_add_of_report_agrees_off hL _ _ w
      (fun v hv => (not_not.mp fun hn => hv (hw v hn)).symm) A

/-- The conditional bin probability at a singleton reports the original
uniform offset mass precisely when that offset gives the observed bin. -/
theorem shiftedCountKernel_singleton {L : ℕ} (hL : 0 < L) (k : ℕ) (v : Fin L) (b : ℕ) :
    shiftedCountKernel L hL k {(v, b)} =
      if (k + v.val) / L = b then (L : ℝ≥0∞)⁻¹ else 0 := by
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [shiftedCountKernel_apply]
  by_cases h : (k + v.val) / L = b
  · have he : shiftedCountReport k ⁻¹' ({(v, b)} : Set (Fin L × ℕ)) = {v} := by
      ext w
      constructor
      · intro hw
        exact congrArg Prod.fst (Set.mem_singleton_iff.mp hw)
      · intro hw
        change w = v at hw
        subst w
        simp [shiftedCountReport, h]
    rw [he, ite_eq_left h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp
  · have he : shiftedCountReport k ⁻¹' ({(v, b)} : Set (Fin L × ℕ)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have he := Set.mem_singleton_iff.mp hw
      have hev : w = v := congrArg Prod.fst he
      subst w
      exact h (congrArg Prod.snd he)
    simp [he, h]

/-- The actual release on a binary database, including the announced offset. -/
def shiftedBinaryCountRelease (n L : ℕ) (hL : 0 < L) : Mechanism Bool (Fin L × ℕ) n where
  kernel := (shiftedCountKernel L hL).comap
    (fun S : Dataset Bool n => (bernoulliPositiveCount S).val) (measurable_of_countable _)
  markov := inferInstance

private theorem boolCount_adjacent {n : ℕ} {S T : Dataset Bool n} (h : Adjacent S T) :
    (bernoulliPositiveCount S).val + 1 = (bernoulliPositiveCount T).val ∨
      (bernoulliPositiveCount T).val + 1 = (bernoulliPositiveCount S).val := by
  classical
  obtain ⟨i, hi, hrest⟩ := h
  have hT : Function.update S i (T i) = T := by
    funext j
    by_cases hj : j = i
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hj, hrest j hj]
  have he := datasetCounts_update S i (T i) true
  rw [hT] at he
  have hc (U : Dataset Bool n) : (bernoulliPositiveCount U).val = datasetCounts U true := by
    rw [datasetCounts, Fintype.card_subtype]
    rfl
  rw [hc S, hc T]
  cases hsi : S i <;> cases hti : T i <;> simp_all

theorem shiftedBinaryCountRelease_isApproxDP (n L : ℕ) (hL : 0 < L) :
    IsApproxDP (shiftedBinaryCountRelease n L hL) 0 (1 / (L : ℝ)) := by
  intro S T h A hA
  have hDP := shiftedCountKernel_isApproxDP hL _ _ (boolCount_adjacent h) A hA
  simpa only [shiftedBinaryCountRelease, Kernel.comap_apply] using hDP

/-- The law `Q_p` is the output of the quantizer
under independent Bernoulli records. -/
def shiftedBinomialLaw (n L : ℕ) (hL : 0 < L) (p : Icc (0 : ℝ) 1) : Measure (Fin L × ℕ) :=
  (bernoulliSampleLaw n p).bind (shiftedBinaryCountRelease n L hL).kernel

instance shiftedBinomialLaw_isProbability (n L : ℕ) (hL : 0 < L) (p : Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (shiftedBinomialLaw n L hL p) := by
  unfold shiftedBinomialLaw
  infer_instance

theorem shiftedBinomialLaw_count_bind (n L : ℕ) (hL : 0 < L) (p : Icc (0 : ℝ) 1) :
    shiftedBinomialLaw n L hL p =
      ((bernoulliSampleLaw n p).map bernoulliPositiveCount).bind
        ((shiftedCountKernel L hL).comap (Fin.val : Fin (n + 1) → ℕ) (measurable_of_countable _)) := by
  ext A hA
  rw [shiftedBinomialLaw, Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  rw [lintegral_map (Kernel.measurable_coe _ hA) (measurable_of_countable _)]
  rfl

/-- The bin likelihood conditional on the public offset. -/
def shiftedBinomialBinMass (n : ℕ) (p : ℝ) (v : Fin L) (b : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), if (k.val + v.val) / L = b then bernoulliCountMass n p k else 0

/-- A joint singleton has one uniform offset factor times the probability of
the consecutive count interval belonging to its bin. -/
theorem shiftedBinomialLaw_singleton (n L : ℕ) (hL : 0 < L) (p : Icc (0 : ℝ) 1)
    (v : Fin L) (b : ℕ) :
    shiftedBinomialLaw n L hL p {(v, b)} =
      ENNReal.ofReal (shiftedBinomialBinMass n p v b / L) := by
  classical
  unfold shiftedBinomialBinMass
  rw [shiftedBinomialLaw_count_bind, Measure.bind_apply (measurableSet_singleton _)
    (Kernel.aemeasurable _), lintegral_fintype]
  simp_rw [Kernel.comap_apply, shiftedCountKernel_singleton, bernoulliSampleLaw_map_positiveCount_singleton]
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hL), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg]
  · rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp [mul_comm]
  · intro k _
    split_ifs
    · exact bernoulliCountMass_nonneg n p.property.1 p.property.2 k
    · exact le_rfl

private theorem bernoulliCountMass_cross {n k l : ℕ} (hkl : k ≤ l) (hln : l ≤ n)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    bernoulliCountMass n q k * bernoulliCountMass n p l ≤
      bernoulliCountMass n p k * bernoulliCountMass n q l := by
  let d := l - k
  let c := (n.choose k : ℝ) * (n.choose l : ℝ) * (p * q) ^ k * ((1 - p) * (1 - q)) ^ (n - l)
  have hpl : 0 ≤ 1 - p := sub_nonneg.mpr (hpq.trans hq)
  have hql : 0 ≤ 1 - q := sub_nonneg.mpr hq
  have hq₀ := hp.trans hpq
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hl : l = k + d := by dsimp [d]; omega
  have hn : n - k = n - l + d := by dsimp [d]; omega
  have hpow (x : ℝ) : x ^ l = x ^ k * x ^ d := by rw [← pow_add, ← hl]
  have hpow' (x : ℝ) : x ^ (n - k) = x ^ (n - l) * x ^ d := by rw [← pow_add, ← hn]
  have hleft : bernoulliCountMass n q k * bernoulliCountMass n p l =
      c * (p * (1 - q)) ^ d := by
    unfold bernoulliCountMass c
    rw [hpow p, hpow' (1 - q), mul_pow, mul_pow, mul_pow]
    ring
  have hright : bernoulliCountMass n p k * bernoulliCountMass n q l =
      c * (q * (1 - p)) ^ d := by
    unfold bernoulliCountMass c
    rw [hpow q, hpow' (1 - p), mul_pow, mul_pow, mul_pow]
    ring
  rw [hleft, hright]
  apply mul_le_mul_of_nonneg_left _ hc
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

/-- Cross-product form of monotone likelihood ratios, including infeasible
bins without using division by their zero probabilities. -/
theorem shiftedBinomialBinMass_cross (n : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (v : Fin L) {b b' : ℕ} (hbb : b ≤ b') :
    shiftedBinomialBinMass n q v b * shiftedBinomialBinMass n p v b' ≤
      shiftedBinomialBinMass n p v b * shiftedBinomialBinMass n q v b' := by
  rcases hbb.eq_or_lt with rfl | hbb
  · rw [mul_comm]
  unfold shiftedBinomialBinMass
  rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
  by_cases hk : (k.val + v.val) / L = b <;> by_cases hl : (l.val + v.val) / L = b' <;>
    simp only [hk, hl, ite_eq_left, if_false, zero_mul, mul_zero, le_refl]
  have hkl : k.val ≤ l.val := by
    by_contra! hh
    have hquot := Nat.div_le_div_right (c := L) (Nat.add_le_add_right hh.le v.val)
    rw [hk, hl] at hquot
    exact hbb.not_ge hquot
  exact bernoulliCountMass_cross hkl (Nat.le_of_lt_succ l.isLt) hp hpq hq

theorem shiftedBinomialBinMass_pos (n : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (v : Fin L) (b : ℕ) (h : ∃ k : Fin (n + 1), (k.val + v.val) / L = b) :
    0 < shiftedBinomialBinMass n p v b := by
  classical
  rcases h with ⟨k, hk⟩
  unfold shiftedBinomialBinMass
  have hpos : 0 < (if (k.val + v.val) / L = b then bernoulliCountMass n p k else 0) := by
    rw [ite_eq_left hk]
    exact bernoulliCountMass_pos n hp hp' k (Nat.le_of_lt_succ k.isLt)
  refine hpos.trans_le (Finset.single_le_sum
    (f := fun j : Fin (n + 1) => if (j.val + v.val) / L = b then bernoulliCountMass n p j else 0)
    (fun j _ => ?_) (Finset.mem_univ k))
  split_ifs
  · exact bernoulliCountMass_nonneg n hp.le hp'.le j
  · exact le_rfl

/-- For positive feasible bins, the ordinary likelihood ratio is
nondecreasing in the reported bin at the fixed public offset. -/
theorem shiftedBinomialBinMass_likelihoodRatio_mono (n : ℕ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) (v : Fin L) {b b' : ℕ} (hbb : b ≤ b')
    (hb : ∃ k : Fin (n + 1), (k.val + v.val) / L = b)
    (hb' : ∃ k : Fin (n + 1), (k.val + v.val) / L = b') :
    shiftedBinomialBinMass n q v b / shiftedBinomialBinMass n p v b ≤
      shiftedBinomialBinMass n q v b' / shiftedBinomialBinMass n p v b' := by
  rw [div_le_div_iff₀ (shiftedBinomialBinMass_pos n hp (hpq.trans_lt hq) v b hb)
    (shiftedBinomialBinMass_pos n hp (hpq.trans_lt hq) v b' hb')]
  simpa only [mul_comm (shiftedBinomialBinMass n q v b')] using
    shiftedBinomialBinMass_cross n hp.le hpq hq.le v hbb

end FormalDP
end
