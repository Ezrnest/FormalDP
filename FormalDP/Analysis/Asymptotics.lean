import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Order.Filter.ENNReal
import FormalDP.LinearAlgebra.Euclidean
import Mathlib.Basic.NNReal.Defs

/-!
# Analysis / Asymptotics

Diagonal choices and subsequence arguments transfer asymptotic bounds to a single sequence.
-/

section

/-! Deterministic diagonal selection shared by risk upper and lower bounds. -/
noncomputable section
open Filter
namespace FormalDP
/-- A deterministic index tends to infinity while meeting an eventually valid
condition for each fixed candidate. This is the slow diagonal selection step. -/
theorem exists_eventual_diagonal (Q : ℕ → ℕ → Prop)
    (hQ : ∀ k, ∀ᶠ n in atTop, Q k n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, Q (k n) n := by
  classical
  let k := fun n => Nat.findGreatest (fun j => Q j n) n
  refine ⟨k, ?_, ?_⟩
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [hQ m, eventually_ge_atTop m] with n hn hmn
    exact Nat.le_findGreatest hmn hn
  · filter_upwards [hQ 0] with n hn
    exact Nat.findGreatest_spec (P := fun j => Q j n) (Nat.zero_le n) hn

/-- A slow diagonal can be chosen nondecreasing. Each selected stage remains
valid at every later sample size; this preserves deterministic stage blocks
while accommodating arbitrarily many eventual side conditions. -/
theorem exists_monotone_eventual_diagonal (Q : ℕ → ℕ → Prop)
    (hQ : ∀ j, ∀ᶠ n in atTop, Q j n) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, Q (k n) n := by
  classical
  let k := fun n => Nat.findGreatest (fun j => ∀ m ≥ n, Q j m) n
  refine ⟨k, ?_, ?_, ?_⟩
  · intro i j hij
    exact Nat.findGreatest_mono (fun a ha m hm => ha m (hij.trans hm)) hij
  · apply tendsto_atTop.mpr
    intro j
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hQ j)
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop j] with n hn hj
    exact Nat.le_findGreatest hj (fun m hm => hN m (hn.trans hm))
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hQ 0)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact Nat.findGreatest_spec (P := fun j => ∀ m ≥ n, Q j m) (Nat.zero_le n)
      (fun m hm => hN m (hn.trans hm)) n le_rfl

end FormalDP
end

end

section

/-! Finite-color subsequence principles. These convert branchwise eventual
properties into a property of an interleaved sequence. -/
noncomputable section
open Filter Set
open scoped Topology ENNReal
namespace FormalDP

private noncomputable def selectAbove (p : ℕ → ℕ → Prop)
    (h : ∀ m N, ∃ n > N, p m n) : ℕ → ℕ :=
  fun m => Nat.rec (h 0 0).choose
    (fun m prev => (h (m + 1) prev).choose) m

private theorem selectAbove_spec (p : ℕ → ℕ → Prop) (h : ∀ m N, ∃ n > N, p m n) :
    ∀ m, p m (selectAbove p h m) := by
  intro m
  induction m with
  | zero => exact (h 0 0).choose_spec.2
  | succ m ih => exact (h (m + 1) (selectAbove p h m)).choose_spec.2

private theorem selectAbove_strictMono (p : ℕ → ℕ → Prop) (h : ∀ m N, ∃ n > N, p m n) :
    StrictMono (selectAbove p h) := by
  apply strictMono_nat_of_lt_succ
  intro m
  exact (h (m + 1) (selectAbove p h m)).choose_spec.1

private theorem infinite_color_set
    {k : ℕ} (c : ℕ → Fin k) {s : Set ℕ} (hs : s.Infinite) :
    ∃ i : Fin k, {n | n ∈ s ∧ c n = i}.Infinite := by
  by_contra h
  have hfin : ∀ i : Fin k, {n | n ∈ s ∧ c n = i}.Finite := by
    intro i
    apply Set.not_infinite.mp
    intro hi
    exact h ⟨i, hi⟩
  have hufin : (⋃ i : Fin k, {n | n ∈ s ∧ c n = i}).Finite :=
    Set.finite_iUnion hfin
  have hsub : s ⊆ ⋃ i : Fin k, {n | n ∈ s ∧ c n = i} := by
    intro n hn
    simp only [mem_iUnion]
    exact ⟨c n, hn, rfl⟩
  exact hs (hufin.subset hsub)

theorem eventually_of_finite_color_strictMono_subsequences
    {k : ℕ} (c : ℕ → Fin k) (p : ℕ → Prop)
    (hsub : ∀ i : Fin k, ∀ u : ℕ → ℕ, StrictMono u →
      (∀ m, c (u m) = i) → ∀ᶠ m in atTop, p (u m)) :
    ∀ᶠ n in atTop, p n := by
  by_contra hnot
  have hbad : ∀ N, ∃ n > N, ¬ p n := by
    intro N
    by_contra hn
    have htail : ∀ n, N < n → p n := by
      intro n hnN
      by_contra hpn
      exact hn ⟨n, hnN, hpn⟩
    apply hnot
    filter_upwards [eventually_ge_atTop (N + 1)] with n hnN
    exact htail n (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hnN)
  have hs : {n | ¬ p n}.Infinite :=
    Set.infinite_of_forall_exists_gt (fun N => by
      obtain ⟨n, hn, hpn⟩ := hbad N
      exact ⟨n, hpn, hn⟩)
  obtain ⟨i, hi⟩ := infinite_color_set c hs
  obtain ⟨u, hu, hu_bad⟩ := Nat.exists_strictMono_subsequence (fun N => by
    obtain ⟨n, hmem, hn⟩ := hi.exists_gt N
    exact ⟨n, hn, hmem⟩)
  have hcolor : ∀ m, c (u m) = i := fun m => (hu_bad m).2
  have hlim := hsub i u hu hcolor
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlim
  exact (hu_bad M).1 (hM M le_rfl)

theorem tendsto_of_finite_color_strictMono_subsequences
    {α : Type*} [TopologicalSpace α]
    {k : ℕ} (c : ℕ → Fin k) (f : ℕ → α) (a : α)
    (hsub : ∀ i : Fin k, ∀ u : ℕ → ℕ, StrictMono u →
      (∀ m, c (u m) = i) → Tendsto (fun m => f (u m)) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 a) := by
  intro V hV
  apply eventually_of_finite_color_strictMono_subsequences c (fun n => f n ∈ V)
  intro i u hu hcolor
  exact (hsub i u hu hcolor).eventually hV

private theorem eventually_color_bounded_real
    {k : ℕ} (c : ℕ → Fin k) (f : ℕ → ℝ) (i : Fin k)
    (hsub : ∀ u : ℕ → ℕ, StrictMono u → (∀ m, c (u m) = i) →
      ∃ C : ℝ, ∀ᶠ m in atTop, f (u m) ≤ C) :
    ∃ C : ℝ, ∀ᶠ n in atTop, c n = i → f n ≤ C := by
  by_contra h
  push Not at h
  have hbad : ∀ (C : ℝ) (N : ℕ), ∃ n > N, c n = i ∧ C < f n := by
    intro C N
    obtain ⟨n, hn, hpn⟩ := frequently_atTop.mp (h C) (N + 1)
    exact ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hn, hpn⟩
  have hbadNat : ∀ (m N : ℕ), ∃ n > N, c n = i ∧ (m : ℝ) < f n := by
    intro m N
    simpa using hbad (m : ℝ) N
  let u : ℕ → ℕ := selectAbove (fun m n => c n = i ∧ (m : ℝ) < f n) hbadNat
  have hu : StrictMono u := selectAbove_strictMono _ hbadNat
  have huc : ∀ m, c (u m) = i := fun m => (selectAbove_spec _ hbadNat m).1
  obtain ⟨C, hC⟩ := hsub u hu huc
  obtain ⟨m, hm⟩ := eventually_atTop.mp hC
  obtain ⟨r, hr⟩ := exists_nat_gt C
  let j := max m r
  have hjC : C < (j : ℝ) := hr.trans_le (by exact_mod_cast Nat.le_max_right m r)
  have hlarge := (selectAbove_spec _ hbadNat j).2
  have hlarge' : (j : ℝ) < f (u j) := by simpa [u] using hlarge
  have hle := hm j (le_max_left _ _)
  linarith

private theorem eventually_color_bounded_ennreal
    {k : ℕ} (c : ℕ → Fin k) (f : ℕ → ℝ≥0∞) (i : Fin k)
    (hsub : ∀ u : ℕ → ℕ, StrictMono u → (∀ m, c (u m) = i) →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ m in atTop, f (u m) ≤ C) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ n in atTop, c n = i → f n ≤ C := by
  by_contra h
  push Not at h
  have hbad : ∀ (C : ℝ≥0∞) (hC : C ≠ ∞) (N : ℕ),
      ∃ n > N, c n = i ∧ C < f n := by
    intro C hC N
    obtain ⟨n, hn, hpn⟩ := frequently_atTop.mp (h C hC) (N + 1)
    exact ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hn, hpn⟩
  have hbadNat : ∀ (m N : ℕ), ∃ n > N, c n = i ∧ (m : ℝ≥0∞) < f n := by
    intro m N
    have hm : (m : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    simpa using hbad (m : ℝ≥0∞) hm N
  let u : ℕ → ℕ := selectAbove (fun m n => c n = i ∧ (m : ℝ≥0∞) < f n) hbadNat
  have hu : StrictMono u := selectAbove_strictMono _ hbadNat
  have huc : ∀ m, c (u m) = i := fun m => (selectAbove_spec _ hbadNat m).1
  obtain ⟨C, hCtop, hC⟩ := hsub u hu huc
  obtain ⟨m, hm⟩ := exists_nat_gt C.toReal
  have hmC : C < (m : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hCtop]
    exact ENNReal.coe_lt_coe.mpr hm
  obtain ⟨M, hM⟩ := eventually_atTop.mp hC
  let j := max M m
  have hjC : C < (j : ℝ≥0∞) := hmC.trans_le (by exact_mod_cast Nat.le_max_right M m)
  have hlarge := (selectAbove_spec _ hbadNat j).2
  have hlarge' : (j : ℝ≥0∞) < f (u j) := by simpa [u] using hlarge
  have hle := hM j (le_max_left _ _)
  exact (not_lt_of_ge hle) (hjC.trans hlarge')

theorem eventually_le_of_finite_color_strictMono_subsequences_real
    {k : ℕ} (c : ℕ → Fin k) (f : ℕ → ℝ)
    (hsub : ∀ i : Fin k, ∀ u : ℕ → ℕ, StrictMono u →
      (∀ m, c (u m) = i) → ∃ C : ℝ, ∀ᶠ m in atTop, f (u m) ≤ C) :
    ∃ C : ℝ, ∀ᶠ n in atTop, f n ≤ C := by
  let B : Fin k → ℝ := fun i => Classical.choose (eventually_color_bounded_real c f i (hsub i))
  have hB : ∀ i, ∀ᶠ n in atTop, c n = i → f n ≤ B i := by
    intro i
    exact Classical.choose_spec (eventually_color_bounded_real c f i (hsub i))
  let S := (Finset.univ : Finset (Fin k))
  have hS : S.Nonempty := ⟨c 0, Finset.mem_univ _⟩
  have hall : ∀ᶠ n in atTop, ∀ i ∈ S, c n = i → f n ≤ B i := by
    rw [eventually_all_finset]
    intro i hi
    exact hB i
  refine ⟨S.sup' hS B, ?_⟩
  filter_upwards [hall] with n hn
  have hni := hn (c n) (Finset.mem_univ _)
  exact (hni rfl).trans (Finset.le_sup' B (Finset.mem_univ _))

theorem eventually_le_of_finite_color_strictMono_subsequences_ennreal
    {k : ℕ} (c : ℕ → Fin k) (f : ℕ → ℝ≥0∞)
    (hsub : ∀ i : Fin k, ∀ u : ℕ → ℕ, StrictMono u →
      (∀ m, c (u m) = i) → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ m in atTop, f (u m) ≤ C) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ n in atTop, f n ≤ C := by
  let B : Fin k → ℝ≥0∞ := fun i => Classical.choose (eventually_color_bounded_ennreal c f i (hsub i))
  have hB : ∀ i, B i ≠ ∞ ∧ ∀ᶠ n in atTop, c n = i → f n ≤ B i := by
    intro i
    exact Classical.choose_spec (eventually_color_bounded_ennreal c f i (hsub i))
  let S := (Finset.univ : Finset (Fin k))
  have hS : S.Nonempty := ⟨c 0, Finset.mem_univ _⟩
  have hC : (∑ i ∈ S, B i) ≠ ∞ := by
    apply ENNReal.sum_ne_top.2
    intro i hi
    exact (hB i).1
  have hall : ∀ᶠ n in atTop, ∀ i ∈ S, c n = i → f n ≤ B i := by
    rw [eventually_all_finset]
    intro i hi
    exact (hB i).2
  refine ⟨∑ i ∈ S, B i, hC, ?_⟩
  filter_upwards [hall] with n hn
  have hni := hn (c n) (Finset.mem_univ _)
  exact (hni rfl).trans (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ _))

end FormalDP
end

end

section

/-! Exponential localization errors on the manuscript's target scale. -/
noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-- Super-logarithmic resources make exponential error negligible on the a²
scale, with no restriction on a finite initial segment. -/
theorem localization_exponential_decay (a b : ℕ → ℝ)
    (ha : Tendsto a atTop atTop)
    (hb : Tendsto (fun n => b n / Real.log (a n)) atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (a n)^2 * Real.exp (-c * b n)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n => Real.log (a n)) atTop atTop := Real.tendsto_log_atTop.comp ha
  have hbound : ∀ᶠ n in atTop, (a n)^2 * Real.exp (-c * b n) ≤ (a n)⁻¹ := by
    filter_upwards [ha.eventually_gt_atTop 0, hlog.eventually_gt_atTop 0,
      hb.eventually_ge_atTop (3 / c)] with n han hln hbn
    have hb' : 3 / c * Real.log (a n) ≤ b n := (le_div_iff₀ hln).mp hbn
    have hcb := mul_le_mul_of_nonneg_left hb' hc.le
    have h3 : 3 * Real.log (a n) ≤ c * b n := by
      have he : c * (3 / c * Real.log (a n)) = 3 * Real.log (a n) := by field_simp
      rwa [he] at hcb
    calc
      (a n)^2 * Real.exp (-c * b n) = Real.exp (2 * Real.log (a n) - c * b n) := by
        rw [show 2 * Real.log (a n) - c * b n =
          (Real.log (a n) + Real.log (a n)) + (-c * b n) by ring,
          Real.exp_add, Real.exp_add, Real.exp_log han]
        ring
      _ ≤ Real.exp (-Real.log (a n)) := Real.exp_le_exp.mpr (by linarith)
      _ = (a n)⁻¹ := by rw [Real.exp_neg, Real.exp_log han]
  exact squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    hbound (tendsto_inv_atTop_zero.comp ha)

end FormalDP
end

end

section

/-! A sequence criterion for uniform convergence on shrinking parameter sets. -/
noncomputable section
open Filter Set
open scoped Topology
namespace FormalDP

/-- Convergence along every approaching parameter sequence is uniform on any
shrinking window. Empty windows and unattained suprema cause no exception. -/
theorem shrinkingWindows_uniform_of_sequences
    {Θ : Type*} [PseudoMetricSpace Θ] (a : Θ) (A : ℕ → Set Θ)
    (hA : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t ∈ A n, dist t a < δ)
    (f : ℕ → Θ → ℝ)
    (hf : ∀ t : ℕ → Θ, Tendsto t atTop (𝓝 a) →
      Tendsto (fun n => f n (t n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A n, |f n t| < ε := by
  classical
  intro ε hε
  let bad := fun n => ∃ t ∈ A n, ε ≤ |f n t|
  let t : ℕ → Θ := fun n => if h : bad n then h.choose else a
  have ht : Tendsto t atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hA δ hδ] with n hn
    dsimp [t]
    split_ifs with h
    · exact hn h.choose h.choose_spec.1
    · simpa using hδ
  have hlim := (hf t ht).eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
  filter_upwards [hlim] with n hn x hx
  have hh : |f n (t n)| < ε := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hn
  by_contra hb
  have hbad : bad n := ⟨x, hx, not_lt.mp hb⟩
  have he : t n = hbad.choose := dite_eq_left hbad
  rw [he] at hh
  exact (not_lt.mpr hbad.choose_spec.2) hh

/-- A vanishing bound on window radii yields the neighborhood formulation of
shrinking windows. The bound is only required eventually. -/
theorem shrinkingWindows_of_radius_bound
    {Θ : Type*} [PseudoMetricSpace Θ] (a : Θ) (A : ℕ → Set Θ)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ∀ t ∈ A n, dist t a ≤ r n) :
    ∀ V ∈ 𝓝 a, ∀ᶠ n in atTop, ∀ t ∈ A n, t ∈ V := by
  intro V hV
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [hbound, hr.eventually (gt_mem_nhds hδ)] with n hn hnr t ht
  exact hb ((hn t ht).trans_lt hnr)
end FormalDP
end

end

section

/-! Slow deterministic diagonalization of extended risk limsup upper bounds. -/
noncomputable section
open Filter
open scoped ENNReal Topology
namespace FormalDP

/-- Fixed-accuracy limsup bounds produce one sequence attaining the limiting
bound. The selected accuracy index diverges; no finiteness of initial risks is needed. -/
theorem exists_diagonal_limsup_le (r : ℕ → ℕ → ℝ≥0∞) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ k, limsup (r k) atTop ≤ ENNReal.ofReal (C + 1 / ((k : ℝ) + 1))) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      limsup (fun n => r (k n) n) atTop ≤ ENNReal.ofReal C := by
  have he (k : ℕ) : ∀ᶠ n in atTop, r k n ≤ ENNReal.ofReal (C + 2 / ((k : ℝ) + 1)) := by
    have hlt : ENNReal.ofReal (C + 1 / ((k : ℝ) + 1)) <
        ENNReal.ofReal (C + 2 / ((k : ℝ) + 1)) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      have hh : (1 : ℝ) / ((k : ℝ) + 1) < 2 / ((k : ℝ) + 1) := by
        apply div_lt_div_of_pos_right (by norm_num) (by positivity)
      linarith
    exact (eventually_lt_of_limsup_lt ((hr k).trans_lt hlt)).mono fun _ h => h.le
  obtain ⟨k, hk, he⟩ := exists_eventual_diagonal
    (fun k n => r k n ≤ ENNReal.ofReal (C + 2 / ((k : ℝ) + 1))) he
  refine ⟨k, hk, ?_⟩
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (C + 2 / ((k : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal C)) := by
    apply ENNReal.continuous_ofReal.tendsto C |>.comp
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa only [mul_one_div, mul_zero, add_zero] using hh.const_add C
  exact (limsup_le_limsup he).trans_eq (ht.comp hk).limsup_eq
end FormalDP
end

end

section

/-! Slowly expanding local coordinates with shrinking physical radius. -/
noncomputable section
open Filter Set
open scoped Topology NNReal
namespace FormalDP
/-- Any vanishing nonnegative scale admits expanding nonnegative local radii
whose physical radii still vanish. -/
theorem exists_expanding_shrinking_radii (σ : ℕ → ℝ)
    (hσ : ∀ n, 0 ≤ σ n) (hlim : Tendsto σ atTop (𝓝 0)) :
    ∃ R : ℕ → ℝ≥0, Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (R n : ℝ) * σ n) atTop (𝓝 0) := by
  have he (k : ℕ) : ∀ᶠ n in atTop, (k : ℝ) * σ n < 1 / ((k : ℝ) + 1) := by
    have h := hlim.const_mul (k : ℝ)
    simp only [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk, he⟩ := exists_eventual_diagonal
    (fun k n => (k : ℝ) * σ n < 1 / ((k : ℝ) + 1)) he
  refine ⟨fun n => (k n : ℝ≥0), ?_, ?_⟩
  · exact tendsto_natCast_atTop_atTop.comp hk
  · have hr : Tendsto (fun n => 1 / ((k n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hk
    apply squeeze_zero' _ (he.mono fun n hn => hn.le) hr
    exact Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (hσ n)
/-- Every neighborhood contains the whole affine local window eventually. -/
theorem affineWindow_eventually_subset {p : ℕ} (θ₀ : E p)
    (R : ℕ → ℝ) (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n)
    (hr : Tendsto (fun n => R n * σ n) atTop (𝓝 0))
    {V : Set (E p)} (hV : V ∈ 𝓝 θ₀) :
    ∀ᶠ n in atTop, {θ | ∃ u : E p, ‖u‖ ≤ R n ∧
      θ = θ₀ + σ n • u} ⊆ V := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn θ hθ
  obtain ⟨u, hu, rfl⟩ := hθ
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (hσ n)]
  exact (mul_le_mul_of_nonneg_left hu (hσ n)).trans_lt (by simpa [mul_comm] using hn)
end FormalDP
end

end

section
open Filter
open scoped Topology
namespace FormalDP

/-- With positive weights and componentwise lower bounds, convergence of a
weighted sum to the sum of the bounds forces both components to converge. -/
theorem tendsto_components_of_weighted_sum {ι : Type*} {f : Filter ι}
    {u v : ι → ℝ} {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hu : ∀ i, a ≤ u i) (hv : ∀ i, b ≤ v i)
    (h : Tendsto (fun i => c * u i + d * v i) f (𝓝 (c * a + d * b))) :
    Tendsto u f (𝓝 a) ∧ Tendsto v f (𝓝 b) := by
  have first {u v : ι → ℝ} {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
      (hu : ∀ i, a ≤ u i) (hv : ∀ i, b ≤ v i)
      (h : Tendsto (fun i => c * u i + d * v i) f (𝓝 (c * a + d * b))) :
      Tendsto u f (𝓝 a) := by
    have ht : Tendsto (fun i => a + ((c * u i + d * v i) - (c * a + d * b)) / c)
        f (𝓝 a) := by
      simpa using ((h.sub_const (c * a + d * b)).div_const c).const_add a
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hu
    intro i
    have hi : u i - a ≤ ((c * u i + d * v i) - (c * a + d * b)) / c := by
      apply (le_div_iff₀ hc).mpr
      nlinarith [hv i]
    linarith
  exact ⟨first hc hd hu hv h, first hd hc hv hu (by simpa only [add_comm] using h)⟩

end FormalDP
end

noncomputable section
open Filter
open scoped Topology NNReal
namespace FormalDP

/-- Differentiability controls the scaled remainder uniformly on every fixed-radius window. -/
theorem HasFDerivAt.fixedRadius_remainder {p m : ℕ} {ψ : E p → E m} {a : E p}
    {B : E p →L[ℝ] E m} (hd : HasFDerivAt ψ B a)
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (hlim : Tendsto σ atTop (𝓝 0))
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : E p, ‖u‖ ≤ R →
      ‖ψ (a+σ n • u)-ψ a-σ n • B u‖ ≤ ε*σ n := by
  have hc : 0 < ε/(R+1) := div_pos hε (by linarith)
  have hh := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).def hc
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hh
  have hscale : Tendsto (fun n => σ n*R) atTop (𝓝 0) := by simpa using hlim.mul_const R
  filter_upwards [hscale.eventually (gt_mem_nhds hδ)] with n hn
  intro u hu
  have hnorm : ‖σ n • u‖ ≤ σ n*R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hσ n)]
    exact mul_le_mul_of_nonneg_left hu (hσ n)
  have hsmall := hb (show σ n • u ∈ Metric.ball (0 : E p) δ by
    simpa only [Metric.mem_ball, dist_zero_right] using hnorm.trans_lt hn)
  change ‖ψ (a+σ n • u)-ψ a-B (σ n • u)‖ ≤ (ε/(R+1))*‖σ n • u‖ at hsmall
  rw [map_smul] at hsmall
  calc
    _ ≤ (ε/(R+1))*‖σ n • u‖ := hsmall
    _ ≤ (ε/(R+1))*(σ n*(R+1)) := mul_le_mul_of_nonneg_left
      (hnorm.trans (mul_le_mul_of_nonneg_left (by linarith) (hσ n))) hc.le
    _ = ε*σ n := by field_simp

/-- A slowly expanding window makes the unscaled differentiability remainder
uniformly negligible relative to the statistical scale. The choice is deterministic. -/
theorem HasFDerivAt.exists_slowWindow_remainder {p m : ℕ} {ψ : E p → E m} {a : E p}
    {B : E p →L[ℝ] E m} (hd : HasFDerivAt ψ B a)
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (hlim : Tendsto σ atTop (𝓝 0)) :
    ∃ R : ℕ → ℝ≥0, Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (R n : ℝ)*σ n) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E p, ‖u‖ ≤ (R n : ℝ) →
        ‖ψ (a+σ n • u)-ψ a-σ n • B u‖ ≤ ε*σ n := by
  let Q := fun j n : ℕ => ((j : ℝ)+1)*σ n ≤ 1/((j : ℝ)+1) ∧
    ∀ u : E p, ‖u‖ ≤ (j : ℝ)+1 →
      ‖ψ (a+σ n • u)-ψ a-σ n • B u‖ ≤ (1/((j : ℝ)+1))*σ n
  have hQ : ∀ j, ∀ᶠ n in atTop, Q j n := by
    intro j
    have hp : 0 < (j : ℝ)+1 := by positivity
    have hl : Tendsto (fun n => ((j : ℝ)+1)*σ n) atTop (𝓝 0) := by
      simpa using hlim.const_mul ((j : ℝ)+1)
    filter_upwards [hl.eventually (gt_mem_nhds (one_div_pos.mpr hp)),
      HasFDerivAt.fixedRadius_remainder hd σ hσ hlim hp.le (one_div_pos.mpr hp)] with n hn hr
    exact ⟨hn.le, hr⟩
  obtain ⟨k, hk, hdiag⟩ := exists_eventual_diagonal Q hQ
  let R := fun n => (⟨(k n : ℝ)+1, by positivity⟩ : ℝ≥0)
  have hR : Tendsto (fun n => (R n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun n => 1/(R n : ℝ)) atTop (𝓝 0) := by
    convert! tendsto_inv_atTop_zero.comp hR using 1
    simp only [Function.comp_def, one_div]
  refine ⟨R, hR, ?_, ?_⟩
  · apply squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (R n).property (hσ n))) _ hinv
    exact hdiag.mono (fun n hn => hn.1)
  · intro ε hε
    filter_upwards [hdiag, hinv.eventually (gt_mem_nhds hε)] with n hn he
    intro u hu
    exact (hn.2 u hu).trans (mul_le_mul_of_nonneg_right he.le (hσ n))

end FormalDP
end


noncomputable section
open Filter
open scoped ENNReal Topology
namespace FormalDP

/-- Two extended nonnegative sequences have the same limit if they bound each
other up to a multiplier tending to one and an additive error tending to zero. -/
theorem tendsto_of_mutual_ennreal_bounds {x y a b : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hy : Tendsto y atTop (𝓝 C)) (ha : Tendsto a atTop (𝓝 1))
    (hb : Tendsto b atTop (𝓝 0))
    (hxy : ∀ᶠ n in atTop, x n ≤ a n*y n+b n)
    (hyx : ∀ᶠ n in atTop, y n ≤ a n*x n+b n) :
    Tendsto x atTop (𝓝 C) := by
  apply tendsto_of_le_liminf_of_limsup_le
  · have h := liminf_le_liminf hyx
    rw [hy.liminf_eq] at h
    have he := ENNReal.liminf_add_of_right_tendsto_zero hb (fun n => a n*x n)
    change atTop.liminf (fun n => a n*x n+b n) = _ at he
    rw [he] at h
    have hm := ENNReal.liminf_mul_le (u := a) (v := x) (f := atTop)
      (Or.inl (by rw [ha.limsup_eq]; exact one_ne_zero))
      (Or.inl (by rw [ha.limsup_eq]; exact ENNReal.one_ne_top))
    rw [ha.limsup_eq, one_mul] at hm
    exact h.trans hm
  · have ht := (ENNReal.Tendsto.mul ha (Or.inl one_ne_zero) hy
      (Or.inr ENNReal.one_ne_top)).add hb
    simp only [one_mul, add_zero] at ht
    exact (limsup_le_limsup hxy).trans_eq ht.limsup_eq
  all_goals isBoundedDefault

/-- Eventual comparisons at every positive accuracy transfer an extended risk
limit without assuming that any initial risk is finite. -/
theorem tendsto_of_mutual_ennreal_approx {x y : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hy : Tendsto y atTop (𝓝 C))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      x n ≤ ENNReal.ofReal (1+ε)*y n+ENNReal.ofReal (ε^2+ε) ∧
      y n ≤ ENNReal.ofReal (1+ε)*x n+ENNReal.ofReal (ε^2+ε)) :
    Tendsto x atTop (𝓝 C) := by
  obtain ⟨k, hk, hdiag⟩ := exists_eventual_diagonal
    (fun j n => x n ≤ ENNReal.ofReal (1+1/((j : ℝ)+1))*y n+
        ENNReal.ofReal ((1/((j : ℝ)+1))^2+1/((j : ℝ)+1)) ∧
      y n ≤ ENNReal.ofReal (1+1/((j : ℝ)+1))*x n+
        ENNReal.ofReal ((1/((j : ℝ)+1))^2+1/((j : ℝ)+1)))
    (fun j => h _ (by positivity))
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  have ha : Tendsto (fun n => ENNReal.ofReal (1+1/((k n : ℝ)+1))) atTop (𝓝 1) := by
    convert! ENNReal.continuous_ofReal.continuousAt.tendsto.comp (he.const_add 1) using 1
    simp
  have hb : Tendsto (fun n => ENNReal.ofReal ((1/((k n : ℝ)+1))^2+1/((k n : ℝ)+1)))
      atTop (𝓝 0) := by
    convert! ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((he.pow 2).add he) using 1
    simp
  exact tendsto_of_mutual_ennreal_bounds hy ha hb (hdiag.mono fun _ hn => hn.1)
    (hdiag.mono fun _ hn => hn.2)

end FormalDP
end

noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-- Transfer a first-order ratio limit through `log (1 + u)`, including zeros of `u`. -/
theorem log_one_add_div_tendsto (u g : ℕ → ℝ) {a : ℝ}
    (hu : Tendsto u atTop (𝓝 0))
    (hr : Tendsto (fun n => u n / g n) atTop (𝓝 a)) :
    Tendsto (fun n => Real.log (1 + u n) / g n) atTop (𝓝 a) := by
  let f : ℝ → ℝ := Function.update
    (fun x => (Real.log x - Real.log 1) / (x - 1)) 1 1
  have hf : ContinuousAt f 1 := by
    simpa [f] using (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).continuousAt_div
  have hy : Tendsto (fun n => 1 + u n) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add hu
  have hlim : Tendsto (fun n => f (1 + u n) * (u n / g n)) atTop (𝓝 a) := by
    simpa [f] using (hf.tendsto.comp hy).mul hr
  convert hlim using 1
  funext n
  by_cases hu0 : u n = 0
  · simp [hu0]
  · have hy1 : 1 + u n ≠ 1 := by simpa using hu0
    simp only [f, Function.update_of_ne hy1, Real.log_one, sub_zero,
      add_sub_cancel_left]
    field_simp

end FormalDP
end

noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-- Differentiability supplies an actual vanishing scalar error bound for the
normalized target on a fixed ball. Eventual positivity permits zero scales at
finitely many initial indices. -/
theorem HasFDerivAt.exists_fixedRadius_normalized_error
    {p m : ℕ} {ψ : E p → E m} {a : E p} {J : E p →L[ℝ] E m}
    (hψ : HasFDerivAt ψ J a) (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n)
    (hσpos : ∀ᶠ n in atTop, 0 < σ n) (hlim : Tendsto σ atTop (𝓝 0))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ h : E p, ‖h‖ ≤ R →
        ‖(σ n)⁻¹ • (ψ (a + σ n • h) - ψ a) - J h‖ ≤ e n := by
  have he : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ h : E p, ‖h‖ ≤ R →
      ‖(σ n)⁻¹ • (ψ (a + σ n • h) - ψ a) - J h‖ ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    have hp : 0 < 1 / ((j : ℝ) + 1) := by positivity
    filter_upwards [HasFDerivAt.fixedRadius_remainder hψ σ hσ hlim hR hp, hσpos] with n hn hs h hh
    have hid : (σ n)⁻¹ • (ψ (a + σ n • h) - ψ a) - J h =
        (σ n)⁻¹ • (ψ (a + σ n • h) - ψ a - σ n • J h) := by
      symm
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    calc
      _ ≤ (σ n)⁻¹ * ((1 / ((j : ℝ) + 1)) * σ n) :=
        mul_le_mul_of_nonneg_left (hn h hh) (inv_nonneg.mpr hs.le)
      _ = 1 / ((j : ℝ) + 1) := by field_simp
  obtain ⟨k, hk, hbound⟩ := exists_eventual_diagonal
    (fun j n => ∀ h : E p, ‖h‖ ≤ R →
      ‖(σ n)⁻¹ • (ψ (a + σ n • h) - ψ a) - J h‖ ≤ 1 / ((j : ℝ) + 1)) he
  refine ⟨fun n => 1 / ((k n : ℝ) + 1), fun n => by positivity, ?_, hbound⟩
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hk

end FormalDP
end

noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-- A continuous quantity converges uniformly on bounded affine local windows. -/
theorem ContinuousAt.affineWindow_tendstoUniformlyOn
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoMetricSpace G]
    {g : F → G} {a : F} (hg : ContinuousAt g a) (σ : ℕ → ℝ)
    (hσ : Tendsto σ atTop (𝓝 0)) {H : Set F}
    (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    TendstoUniformlyOn (fun n h => g (a + σ n • h)) (fun _ => g a) atTop H := by
  obtain ⟨R, hR⟩ := hH
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  obtain ⟨d, hd, hgd⟩ := Metric.continuousAt_iff.mp hg e he
  have ht : Tendsto (fun n => ‖σ n‖ * max R 0) atTop (𝓝 0) := by
    simpa using hσ.norm.mul_const (max R 0)
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn h hh
  rw [dist_comm]
  apply hgd
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact (mul_le_mul_of_nonneg_left ((hR h hh).trans (le_max_left _ _))
    (norm_nonneg _)).trans_lt hn

/-- The center derivative controls the normalized displacement uniformly on
any bounded window, allowing a finite prefix of zero scales. -/
theorem HasFDerivAt.normalized_affineWindow_tendstoUniformlyOn
    {p m : ℕ} {ψ : E p → E m} {a : E p} {J : E p →L[ℝ] E m}
    (hψ : HasFDerivAt ψ J a) (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n)
    (hσpos : ∀ᶠ n in atTop, 0 < σ n) (hlim : Tendsto σ atTop (𝓝 0))
    {H : Set (E p)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    TendstoUniformlyOn (fun n h => (σ n)⁻¹ • (ψ (a + σ n • h) - ψ a))
      (fun h => J h) atTop H := by
  obtain ⟨R, hR⟩ := hH
  obtain ⟨e, _, he, hb⟩ := HasFDerivAt.exists_fixedRadius_normalized_error hψ σ hσ hσpos hlim
    (le_max_right R 0)
  rw [Metric.tendstoUniformlyOn_iff]
  intro d hd
  filter_upwards [hb, he.eventually (gt_mem_nhds hd)] with n hn hnd h hh
  rw [dist_eq_norm, norm_sub_rev]
  exact (hn h ((hR h hh).trans (le_max_left _ _))).trans_lt hnd

end FormalDP

namespace FormalDP
/-- Continuous maps preserve uniform convergence to a constant family. -/
theorem tendstoUniformlyOn_comp_of_continuousAt
    {A B D : Type*} [PseudoMetricSpace B] [PseudoMetricSpace D]
    {q : ℕ → A → B} {b : B} {H : Set A}
    (hq : TendstoUniformlyOn q (fun _ => b) atTop H)
    {F : B → D} (hF : ContinuousAt F b) :
    TendstoUniformlyOn (fun n h => F (q n h)) (fun _ => F b) atTop H := by
  rw [Metric.tendstoUniformlyOn_iff] at hq ⊢
  intro e he
  obtain ⟨d, hd, hmod⟩ := Metric.continuousAt_iff.mp hF e he
  filter_upwards [hq d hd] with n hn h hh
  rw [dist_comm]
  exact hmod ((dist_comm _ _).trans_lt (hn h hh))

/-- Pair two uniform limits on the same sample-size sequence and window. -/
theorem tendstoUniformlyOn_pair
    {A B D : Type*} [PseudoMetricSpace B] [PseudoMetricSpace D]
    {q : ℕ → A → B} {r : ℕ → A → D} {b : A → B} {d : A → D} {H : Set A}
    (hq : TendstoUniformlyOn q b atTop H) (hr : TendstoUniformlyOn r d atTop H) :
    TendstoUniformlyOn (fun n h => (q n h, r n h)) (fun h => (b h, d h)) atTop H := by
  rw [Metric.tendstoUniformlyOn_iff] at hq hr ⊢
  intro e he
  filter_upwards [hq e he, hr e he] with n hn hm h hh
  exact max_lt (hn h hh) (hm h hh)
end FormalDP

section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace FormalDP

/-- A lower bound valid on every diverging diagonal is already visible as
the supremum of the fixed-index liminfs. No exchange of a pointwise infimum
with the sample limit is assumed, and infinite values are allowed. -/
theorem le_iSup_liminf_of_diverging_diagonal_lower
    (r : ℕ → ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hlower : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      C ≤ liminf (fun n => r (k n) n) atTop) :
    C ≤ ⨆ j, liminf (r j) atTop := by
  classical
  by_contra hnot
  obtain ⟨b, hb, hbC⟩ := exists_between (lt_of_not_ge hnot)
  have hfreq (j : ℕ) : ∃ᶠ n in atTop, r j n < b :=
    frequently_lt_of_liminf_lt (by isBoundedDefault)
      ((le_iSup (fun j => liminf (r j) atTop) j).trans_lt hb)
  obtain ⟨v, hv, hbad⟩ := extraction_forall_of_frequently hfreq
  let k : ℕ → ℕ := fun n => if h : ∃ j, v j = n then h.choose else n
  have hkv (j : ℕ) : k (v j) = j := by
    have he : ∃ i, v i = v j := ⟨j, rfl⟩
    simp only [k, dite_eq_left he]
    exact hv.injective he.choose_spec
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (max j (v j + 1))] with n hn
    by_cases he : ∃ i, v i = n
    · simp only [k, dite_eq_left he]
      by_contra hlt
      have hle := hv.monotone (le_of_lt (lt_of_not_ge hlt))
      rw [he.choose_spec] at hle
      have hvn := (le_max_right j (v j + 1)).trans hn
      omega
    · simpa only [k, dite_eq_right he] using (le_max_left j (v j + 1)).trans hn
  have hsub : liminf (fun n => r (k n) n) atTop ≤
      liminf (fun j => r (k (v j)) (v j)) atTop :=
    hv.tendsto_atTop.liminf_le_liminf_comp
  have hup : liminf (fun j => r (k (v j)) (v j)) atTop ≤ b := by
    apply (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    apply limsup_le_of_le (by isBoundedDefault)
    exact Eventually.of_forall fun j => by simpa only [hkv] using (hbad j).le
  exact (not_le_of_gt hbC) ((hlower k hk).trans (hsub.trans hup))

end FormalDP
end
end


section
noncomputable section
open Filter Asymptotics
open scoped Topology
namespace FormalDP

set_option maxHeartbeats 4000000 in
/-- The exponential limit with an arbitrary diverging integer exponent.
This permits triangular arrays whose row length differs from their index. -/
theorem complex_one_add_pow_tendsto_of_rowSize
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (g : ℕ → ℂ) {t : ℂ}
    (hg : Tendsto (fun n => (m n : ℂ) * g n) atTop (𝓝 t)) :
    Tendsto (fun n => (1 + g n) ^ m n) atTop (𝓝 (Complex.exp t)) := by
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hg0 : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_of_isBoundedUnder_smul_of_tendsto_cobounded hg.norm.isBoundedUnder_le
      ((RCLike.tendsto_ofReal_atTop_cobounded ℂ).comp hmR)
  have hlog : Tendsto (fun n => (m n : ℂ) * Complex.log (1 + g n)) atTop (𝓝 t) := by
    apply hg.congr_dist
    refine IsBigO.trans_tendsto ?_ (tendsto_inv_atTop_zero.comp hmR).ofReal
    simp_rw [dist_comm (_ * g _), dist_eq_norm, ← mul_sub, isBigO_norm_left]
    calc
      _ =O[atTop] fun n => (m n : ℂ) * g n ^ 2 :=
        (isBigO_refl _ _).mul (Complex.log_sub_self_isBigO.comp_tendsto hg0)
      _ =ᶠ[atTop] fun n => ((m n : ℂ) * g n)^2 * (m n : ℂ)⁻¹ := by
        filter_upwards [hm.eventually (eventually_ne_atTop 0)] with n hn
        field_simp
      _ =O[atTop] _ := by
        simpa using isBigO_const_of_tendsto hg (one_ne_zero (α := ℂ))
          |>.pow 2 |>.mul (isBigO_refl _ _)
  apply ((Complex.continuous_exp.tendsto _).comp hlog).congr'
  filter_upwards [hg0.eventually_ne (show (0 : ℂ) ≠ -1 by norm_num)] with n hn
  have hne : 1 + g n ≠ 0 := by
    intro h
    apply hn
    linear_combination h
  simp only [Function.comp_def, Complex.exp_nat_mul, Complex.exp_log hne]

/-- Sequential compactness upgrades convergence along every converging
parameter subsequence to uniform convergence. No continuity of the finite
stage functions is required. -/
theorem tendstoUniformlyOn_zero_of_compact_subsequences
    {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {S : Set α} (hS : IsCompact S) (f : ℕ → α → ℝ)
    (hseq : ∀ u : ℕ → ℕ, StrictMono u → ∀ x : ℕ → α, ∀ x₀ ∈ S,
      (∀ n, x n ∈ S) → Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun n => f (u n) (x n)) atTop (𝓝 0)) :
    TendstoUniformlyOn f (fun _ => 0) atTop S := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hnot
  have hbad : ∀ N, ∃ n > N, ∃ x ∈ S, ¬ dist (0 : ℝ) (f n x) < ε := by
    intro N
    by_contra hn
    push Not at hn
    apply hnot
    filter_upwards [eventually_gt_atTop N] with n hnN
    exact hn n hnN
  obtain ⟨u, hu, hbad⟩ := Nat.exists_strictMono_subsequence hbad
  choose x hx hfx using hbad
  obtain ⟨x₀, hx₀, v, hv, hlim⟩ := hS.tendsto_subseq hx
  have hf := hseq (u ∘ v) (hu.comp hv) (x ∘ v) x₀ hx₀ (fun n => hx (v n)) hlim
  have he := hf.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
  obtain ⟨n, hn⟩ := he.exists
  exact hfx (v n) (by simpa [Function.comp_def, Metric.mem_ball, dist_comm] using hn)

set_option maxHeartbeats 800000 in
/-- Strict differentiability controls increments about moving centers after
an arbitrary rescaling. The normalization itself need not converge. -/
theorem strictFDerivAt_scaled_moving_increment_tendsto
    {p d : ℕ} {F : E p → E d} {D : E p →L[ℝ] E d} {x₀ : E p}
    (hF : HasStrictFDerivAt F D x₀)
    (x h : ℕ → E p) (h₀ : E p) (hx : Tendsto x atTop (𝓝 x₀))
    (hh : Tendsto h atTop (𝓝 h₀)) (s a : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 0)) {L : ℝ}
    (ha : Tendsto (fun n => a n * s n) atTop (𝓝 L)) :
    Tendsto (fun n => a n • (F (x n + s n • h n) - F (x n)))
      atTop (𝓝 (L • D h₀)) := by
  have harg : Tendsto (fun n => x n + s n • h n) atTop (𝓝 x₀) := by
    simpa using hx.add (hs.smul hh)
  have ho : (fun n => F (x n + s n • h n) - F (x n) - D (s n • h n)) =o[atTop]
      (fun n => s n • h n) := by
    have hp : Tendsto (fun n => (x n + s n • h n, x n)) atTop (𝓝 (x₀, x₀)) := by
      rw [nhds_prod_eq]
      exact harg.prodMk hx
    have he := hF.isLittleO.comp_tendsto hp
    change (fun n => F (x n + s n • h n) - F (x n) - D (x n + s n • h n - x n))
      =o[atTop] (fun n => x n + s n • h n - x n) at he
    simpa only [add_sub_cancel_left] using he
  have hscaled : Tendsto (fun n => a n • (s n • h n)) atTop (𝓝 (L • h₀)) := by
    simpa only [smul_smul] using ha.smul hh
  have herr := (isLittleO_one_iff ℝ).mp
    (((isBigO_refl a atTop).smul_isLittleO ho).trans_isBigO (hscaled.isBigO_one ℝ))
  have hmain := ha.smul (D.continuous.tendsto h₀ |>.comp hh)
  have hsum := herr.add hmain
  simp only [zero_add] at hsum
  convert hsum using 1
  funext n
  simp only [Function.comp_def, map_smul, smul_sub, smul_smul, sub_add_cancel]

end FormalDP
end

noncomputable section
open Filter Set
open scoped Topology
namespace FormalDP

/-- A central little-o remainder has a nonnegative monotone local modulus,
without continuity of the remainder away from zero. -/
theorem exists_monotone_littleO_norm_modulus
    {V F : Type*} [NormedAddCommGroup V] [NormedAddCommGroup F]
    (f : V → F) (hzero : f 0 = 0)
    (hsmall : f =o[𝓝 0] (fun t : V => t)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ ω : ℝ → ℝ, Monotone ω ∧ (∀ u, 0 ≤ ω u) ∧
      Tendsto ω (𝓝 0) (𝓝 0) ∧ ∀ t, ‖t‖ ≤ ρ → ‖f t‖ ≤ ‖t‖ * ω ‖t‖ := by
  obtain ⟨δ, hδ, hbound⟩ := Metric.mem_nhds_iff.mp (hsmall.bound (by norm_num : (0 : ℝ) < 1))
  let ρ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hb (t : V) (ht : ‖t‖ ≤ ρ) : ‖f t‖ ≤ ‖t‖ := by
    have hlt : ‖t‖ < δ := lt_of_le_of_lt ht (half_lt_self hδ)
    simpa using hbound (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
  let Q : ℝ → Set ℝ := fun u => {c | ∃ t : V, 0 < ‖t‖ ∧
    ‖t‖ ≤ min u ρ ∧ c = ‖f t‖ / ‖t‖}
  have hQ (u : ℝ) : BddAbove (Q u) := by
    refine ⟨1, ?_⟩
    rintro c ⟨t, ht, htu, rfl⟩
    exact (div_le_iff₀ ht).mpr (by simpa using hb t (htu.trans (min_le_right _ _)))
  let ω : ℝ → ℝ := fun u => sSup (Q u)
  have hωnn (u : ℝ) : 0 ≤ ω u := by
    rcases eq_empty_or_nonempty (Q u) with he | hn
    · simp [ω, he]
    · obtain ⟨c, t, ht, htu, rfl⟩ := hn
      exact (div_nonneg (norm_nonneg _) ht.le).trans
        (le_csSup (hQ u) ⟨t, ht, htu, rfl⟩)
  have hωmono : Monotone ω := by
    intro u v huv
    rcases eq_empty_or_nonempty (Q u) with he | hn
    · simpa only [ω, he, Real.sSup_empty] using hωnn v
    · apply csSup_le_csSup (hQ v) hn
      rintro c ⟨t, ht, htu, rfl⟩
      exact ⟨t, ht, htu.trans (min_le_min huv le_rfl), rfl⟩
  have hωlim : Tendsto ω (𝓝 0) (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · exact Eventually.of_forall fun u => lt_of_lt_of_le hb (hωnn u)
    · obtain ⟨η, hη, hηb⟩ := Metric.mem_nhds_iff.mp (hsmall.bound (half_pos hb))
      filter_upwards [eventually_lt_nhds hη] with u hu
      have he : ω u ≤ b / 2 := by
        rcases eq_empty_or_nonempty (Q u) with he | hn
        · simpa only [ω, he, Real.sSup_empty] using (half_pos hb).le
        · apply csSup_le hn
          rintro c ⟨t, ht, htu, rfl⟩
          have hlt : ‖t‖ < η := lt_of_le_of_lt (htu.trans (min_le_left _ _)) hu
          have hh := hηb (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
          exact (div_le_iff₀ ht).mpr hh
      exact he.trans_lt (half_lt_self hb)
  refine ⟨ρ, hρ, ω, hωmono, hωnn, hωlim, ?_⟩
  intro t ht
  by_cases ht0 : t = 0
  · simp [ht0, hzero]
  · have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have hle : ‖f t‖ / ‖t‖ ≤ ω ‖t‖ :=
      le_csSup (hQ _) ⟨t, htn, by rw [min_eq_left ht], rfl⟩
    have hh := (div_le_iff₀ htn).mp hle
    simpa only [mul_comm] using hh


end FormalDP
end
