import FormalDP.Privacy.RecordContraction
import FormalDP.Statistics.Models.BernoulliSample

/-! Binomial averaging of the group-privacy allowance for population tracing and packing. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

/-- The binomial moment is exact, including zero copies and zero replacement probability. -/
theorem bernoulliCountMass_expMoment (n : ℕ) (p ε : ℝ) :
    (∑ k : Fin (n + 1), bernoulliCountMass n p k * Real.exp ((k.val : ℝ) * ε)) =
      (1 + p * (Real.exp ε - 1)) ^ n := by
  rw [Fin.sum_univ_eq_sum_range (f := fun k : ℕ => bernoulliCountMass n p k * Real.exp ((k : ℝ) * ε))]
  have he : 1 + p * (Real.exp ε - 1) = p * Real.exp ε + (1 - p) := by ring
  rw [he, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.exp_nat_mul, mul_pow]
  unfold bernoulliCountMass
  ring

/-- The comparison at each count can be averaged with the full binomial moment,
so a reference probability bounded by `γ` at every count has coefficient `γ`. -/
theorem binomial_average_groupPrivacy_le {n : ℕ} {p ε δ γ : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (u v : Fin (n + 1) → ℝ) (hv : ∀ k, v k ≤ γ)
    (hcomp : ∀ k : Fin (n + 1),
      u k ≤ Real.exp ((k.val : ℝ) * ε) * v k +
        if ε = 0 then (k.val : ℝ) * δ
        else δ * (Real.exp ((k.val : ℝ) * ε) - 1) / (Real.exp ε - 1)) :
    (∑ k : Fin (n + 1), bernoulliCountMass n p k * u k) ≤
      γ * (1 + p * (Real.exp ε - 1)) ^ n +
        if ε = 0 then (n : ℝ) * p * δ
        else δ * ((1 + p * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1) := by
  let c (k : Fin (n + 1)) := Real.exp ((k.val : ℝ) * ε)
  let w (k : Fin (n + 1)) := bernoulliCountMass n p k
  let A := (1 + p * (Real.exp ε - 1)) ^ n
  have hm : ∑ k, w k * c k = A := bernoulliCountMass_expMoment n p ε
  have hmass : ∑ k, w k = 1 := bernoulliCountMass_sum n p
  have hle (k : Fin (n + 1)) : w k * u k ≤ w k * (c k * γ +
      if ε = 0 then (k.val : ℝ) * δ else δ * (c k - 1) / (Real.exp ε - 1)) := by
    apply mul_le_mul_of_nonneg_left _ (bernoulliCountMass_nonneg n hp hp1 k)
    exact (hcomp k).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hv k) (Real.exp_pos _).le) _)
  refine (Finset.sum_le_sum (fun k _ => hle k)).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [show (∑ k, w k * (c k * γ)) = γ * A by
    rw [← hm, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
  congr 1
  by_cases h : ε = 0
  · simp only [h, if_true]
    calc
      _ = (∑ k : Fin (n + 1), (k.val : ℝ) * w k) * δ := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [bernoulliCountMass_firstMoment]
  · simp only [h, if_false]
    calc
      _ = (δ / (Real.exp ε - 1)) * ((∑ k, w k * c k) - ∑ k, w k) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by rw [hm, hmass]; ring

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- Real-probability form of the finite group comparison, with its exact
zero-multiplicative-budget convention. -/
theorem IsApproxDP.changeCount_real_le_of_le (M : Mechanism X Y n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (S T : Dataset X n) {k : ℕ} (hk : datasetChangeCount S T ≤ k)
    (B : Set Y) (hB : MeasurableSet B) :
    (M.kernel S).real B ≤ Real.exp ((k : ℝ) * ε) * (M.kernel T).real B +
      if ε = 0 then (k : ℝ) * δ
      else δ * (Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1) := by
  rcases hε.eq_or_lt with hzero | hpos
  · subst ε
    have h := hM.changeCount_bound_of_le_zero_budget M hδ S T hk B hB
    rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_add measureReal_nonneg (by positivity)] at h
    simpa only [mul_zero, Real.exp_zero, one_mul, if_true] using
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have h := hM.changeCount_bound_of_le M hε hδ S T hk B hB
  have hr : 0 ≤ Real.exp ((k : ℝ) * ε) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by positivity) hε))
  have hv : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
  have he : 1 + (Real.exp ε - 1) = Real.exp ε := by ring
  have hfirst : 0 ≤ Real.exp ((k : ℝ) * ε) * (M.kernel T).real B :=
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  have hsecond : 0 ≤ δ / (Real.exp ε - 1) * (Real.exp ((k : ℝ) * ε) - 1) :=
    mul_nonneg (div_nonneg hδ hv.le) hr
  rw [recordContractionFactor_one, recordContractionDefect_eq_quotient k hpos hδ zero_le_one,
    mul_one, he, approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_pos ε).le,
    ← Real.exp_nat_mul, ← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add hfirst hsecond] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hfirst hsecond)).1 h
  rw [ite_eq_right hpos.ne']
  convert hreal using 1
  ring

/-- Uniform label recovery with a binomial copy count. All reference
probabilities are taken from the same output law at each fixed count. -/
theorem binomial_private_label_recovery_le {J : Type*} [Fintype J] [Nonempty J]
    (M : Mechanism X Y n) {ε δ p : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Fin (n + 1) → J → Dataset X n) (T : Fin (n + 1) → Dataset X n)
    (hcount : ∀ k j, datasetChangeCount (S k j) (T k) ≤ k.val)
    (B : J → Set Y) (hB : ∀ j, MeasurableSet (B j))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j))) :
    (∑ k : Fin (n + 1), bernoulliCountMass n p k *
      ((∑ j, (M.kernel (S k j)).real (B j)) / (Fintype.card J : ℝ))) ≤
      (1 + p * (Real.exp ε - 1)) ^ n / (Fintype.card J : ℝ) +
        if ε = 0 then (n : ℝ) * p * δ
        else δ * ((1 + p * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1) := by
  classical
  let m := (Fintype.card J : ℝ)
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  let u (k : Fin (n + 1)) := (∑ j, (M.kernel (S k j)).real (B j)) / m
  let v (k : Fin (n + 1)) := (∑ j, (M.kernel (T k)).real (B j)) / m
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) B := by
    intro i _ j _ hij
    exact hdisj hij
  have hv (k : Fin (n + 1)) : v k ≤ 1 / m := by
    apply div_le_div_of_nonneg_right _ hm.le
    simpa using (sum_measureReal_le_measureReal_univ (μ := M.kernel (T k))
      (fun j _ => hB j) hpair)
  have hcomp (k : Fin (n + 1)) : u k ≤ Real.exp ((k.val : ℝ) * ε) * v k +
      if ε = 0 then (k.val : ℝ) * δ
      else δ * (Real.exp ((k.val : ℝ) * ε) - 1) / (Real.exp ε - 1) := by
    let c := Real.exp ((k.val : ℝ) * ε)
    let D := if ε = 0 then (k.val : ℝ) * δ else δ * (c - 1) / (Real.exp ε - 1)
    change u k ≤ c * v k + D
    have hs : (∑ j, (M.kernel (S k j)).real (B j)) ≤
        ∑ j, (c * (M.kernel (T k)).real (B j) + D) := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact hM.changeCount_real_le_of_le M hε hδ (S k j) (T k) (hcount k j) (B j) (hB j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs
    calc
      u k ≤ (c * (∑ j, (M.kernel (T k)).real (B j)) + m * D) / m :=
        div_le_div_of_nonneg_right hs hm.le
      _ = c * v k + D := by dsimp [v]; field_simp
  have h := binomial_average_groupPrivacy_le hp hp1 u v hv hcomp
  simpa only [u, m, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using h

private theorem iid_bernoulli_move_mask (u v : X) (p : Set.Icc (0 : ℝ) 1) :
    (bernoulliSampleLaw n p).map (fun S i => if S i then u else v) =
      iidLaw (bernoulliMeasure u v p) n := by
  let f (b : Bool) := if b then u else v
  have hf : Measurable f := measurable_of_finite _
  change (iidLaw (bernoulliMeasure true false p) n).map (fun S i => f (S i)) = _
  rw [iidLaw_map _ _ _ hf, map_bernoulliMeasure' _ _ hf]
  rfl

omit [MeasurableSpace X] in
private theorem copyMask_changeCount_le (S : Dataset Bool n) (u v : X) :
    datasetChangeCount (fun i => if S i then u else v) (fun _ => v) ≤
      (bernoulliPositiveCount S).val := by
  classical
  unfold datasetChangeCount bernoulliPositiveCount
  simp only [Fintype.card_subtype]
  exact Finset.card_le_card (fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hn
    simp [Bool.eq_false_iff.mpr hn] at hi)

private theorem copyMask_outputLaw_measureReal (M : Mechanism X Y n)
    (p : Set.Icc (0 : ℝ) 1) (u v : X) (B : Set Y) (hB : MeasurableSet B) :
    ((iidLaw (bernoulliMeasure u v p) n).bind M.kernel).real B =
      ∫ S, (M.kernel (fun i => if S i then u else v)).real B ∂bernoulliSampleLaw n p := by
  rw [← iid_bernoulli_move_mask u v p, measureReal_def, Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe M.kernel hB) (measurable_of_finite _), lintegral_fintype,
    ENNReal.toReal_sum, integral_fintype (Integrable.of_finite)]
  · simp only [smul_eq_mul, measureReal_def, ENNReal.toReal_mul]
    apply Finset.sum_congr rfl
    intro S _
    ring
  · intro S _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- Actual iid rare records satisfy the binomial label-recovery bound for every
family of disjoint decoding events and every record-private mechanism. -/
theorem iid_bernoulli_private_label_recovery_le {J : Type*} [Fintype J] [Nonempty J]
    (M : Mechanism X Y n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (p : Set.Icc (0 : ℝ) 1)
    (x : J → X) (x₀ : X) (B : J → Set Y) (hB : ∀ j, MeasurableSet (B j))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j))) :
    (∑ j, ((iidLaw (bernoulliMeasure (x j) x₀ p) n).bind M.kernel).real (B j)) /
        (Fintype.card J : ℝ) ≤
      (1 + (p : ℝ) * (Real.exp ε - 1)) ^ n / (Fintype.card J : ℝ) +
        if ε = 0 then (n : ℝ) * (p : ℝ) * δ
        else δ * ((1 + (p : ℝ) * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1) := by
  classical
  let m := (Fintype.card J : ℝ)
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  let R (S : Dataset Bool n) (j : J) := M.kernel (fun i => if S i then x j else x₀)
  let Q := M.kernel (fun _ => x₀)
  let c (k : Fin (n + 1)) := Real.exp ((k.val : ℝ) * ε)
  let a (k : Fin (n + 1)) := if ε = 0 then (k.val : ℝ) * δ
    else δ * (c k - 1) / (Real.exp ε - 1)
  let u (S : Dataset Bool n) := (∑ j, (R S j).real (B j)) / m
  let L (k : Fin (n + 1)) := c k * (1 / m) + a k
  have hv : ∑ j, Q.real (B j) ≤ 1 := by
    have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) B :=
      fun _ _ _ _ hij => hdisj hij
    simpa [Q] using (sum_measureReal_le_measureReal_univ (μ := Q) (fun j _ => hB j) hpair)
  have hpoint (S : Dataset Bool n) : u S ≤ L (bernoulliPositiveCount S) := by
    let k := bernoulliPositiveCount S
    have hcomp (j : J) : (R S j).real (B j) ≤ c k * Q.real (B j) + a k :=
      hM.changeCount_real_le_of_le M hε hδ _ _ (copyMask_changeCount_le S (x j) x₀) _ (hB j)
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcomp j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs
    calc
      u S ≤ (c k * (∑ j, Q.real (B j)) + m * a k) / m :=
        div_le_div_of_nonneg_right hs hm.le
      _ ≤ (c k * 1 + m * a k) / m := by
        gcongr
      _ = L k := by dsimp [L]; field_simp
  have hi : ∫ S, u S ∂bernoulliSampleLaw n p ≤
      ∫ S, L (bernoulliPositiveCount S) ∂bernoulliSampleLaw n p :=
    integral_mono Integrable.of_finite Integrable.of_finite hpoint
  have heq : (∫ S, L (bernoulliPositiveCount S) ∂bernoulliSampleLaw n p) =
      ∑ k : Fin (n + 1), bernoulliCountMass n p k * L k := by
    rw [← integral_map (measurable_of_finite bernoulliPositiveCount).aemeasurable
      (measurable_of_finite L).aestronglyMeasurable, integral_fintype Integrable.of_finite]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_eq_mul, measureReal_def, bernoulliSampleLaw_map_positiveCount_singleton,
      ENNReal.toReal_ofReal (bernoulliCountMass_nonneg n p.property.1 p.property.2 k)]
  have hsum : (∑ j, ((iidLaw (bernoulliMeasure (x j) x₀ p) n).bind M.kernel).real (B j)) / m =
      ∫ S, u S ∂bernoulliSampleLaw n p := by
    simp_rw [copyMask_outputLaw_measureReal M p _ _ _ (hB _)]
    simp only [u, R, div_eq_mul_inv]
    rw [integral_mul_const, integral_finsetSum _ fun _ _ => Integrable.of_finite]
  have hfinal := binomial_average_groupPrivacy_le p.property.1 p.property.2 L (fun _ => 1 / m)
    (fun _ => le_rfl) (fun _ => le_rfl)
  rw [hsum]
  apply hi.trans
  rw [heq]
  simpa only [m, one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using hfinal

end FormalDP
end
