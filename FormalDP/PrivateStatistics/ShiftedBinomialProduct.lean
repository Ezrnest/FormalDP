import FormalDP.PrivateStatistics.ShiftedBinomialAffinity
import FormalDP.Statistics.Estimation.FiniteLikelihoodMLE

/-! Independent shifted binomial releases on their common finite support. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Classical

namespace FormalDP

universe u

/-- The feasible public shifts and bins for a count in `{0, ..., n}`. -/
abbrev FeasibleShiftedBin (n L : ℕ) :=
  {y : Fin L × Fin (n+1) // ∃ k : Fin (n+1), (k.val + y.1.val) / L = y.2.val}

/-- The normalized mass of a feasible output after including the uniform shift. -/
def feasibleShiftedBinMass {n L : ℕ} (p : ℝ) (y : FeasibleShiftedBin n L) : ℝ :=
  shiftedBinomialBinMass n p y.val.1 y.val.2 / L

theorem feasibleShiftedBinMass_pos {n L : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (y : FeasibleShiftedBin n L) : 0 < feasibleShiftedBinMass p y := by
  obtain ⟨k, hk⟩ := y.property
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.zero_lt_of_lt y.val.1.isLt
  unfold feasibleShiftedBinMass shiftedBinomialBinMass
  apply div_pos _ hL
  have h := Finset.single_le_sum
    (f := fun j : Fin (n+1) => if (j.val + y.val.1.val) / L = y.val.2.val then
      bernoulliCountMass n p j else 0)
    (fun j _ => by split_ifs <;> simp [bernoulliCountMass_nonneg n hp.le hp'.le])
    (Finset.mem_univ k)
  rw [ite_eq_left hk] at h
  exact (bernoulliCountMass_pos n hp hp' k (Nat.le_of_lt_succ k.isLt)).trans_le h

theorem feasibleShiftedBinMass_continuous {n L : ℕ} (y : FeasibleShiftedBin n L) :
    Continuous (fun p => feasibleShiftedBinMass p y) := by
  unfold feasibleShiftedBinMass shiftedBinomialBinMass
  apply Continuous.div_const
  apply continuous_finsetSum
  intro k _
  by_cases hk : (k.val + y.val.1.val) / L = y.val.2.val
  · simp only [ite_eq_left hk, bernoulliCountMass]
    fun_prop
  · simp only [ite_eq_right hk]
    exact continuous_const

private theorem shiftedBinomialBinMass_eq_zero_of_infeasible (n L : ℕ) (p : ℝ)
    (v : Fin L) (b : Fin (n+1)) (hb : ¬ ∃ k : Fin (n+1), (k.val + v.val) / L = b.val) :
    shiftedBinomialBinMass n p v b = 0 := by
  unfold shiftedBinomialBinMass
  apply Finset.sum_eq_zero
  intro k _
  exact ite_eq_right (fun hk => hb ⟨k,hk⟩)

theorem feasibleShiftedBinMass_total (n L : ℕ) (hL : 0 < L) (p : ℝ) :
    (∑ y : FeasibleShiftedBin n L, feasibleShiftedBinMass p y) = 1 := by
  let S := fun y : Fin L × Fin (n+1) => ∃ k : Fin (n+1), (k.val + y.1.val) / L = y.2.val
  let f := fun y : Fin L × Fin (n+1) => shiftedBinomialBinMass n p y.1 y.2 / L
  have hz : ∑ i : {y // ¬ S y}, f i.val = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [f, shiftedBinomialBinMass_eq_zero_of_infeasible n L p i.val.1 i.val.2 i.property]
  have he := Fintype.sum_subtype_add_sum_subtype S f
  rw [hz, add_zero] at he
  change (∑ i : {y // S y}, f i.val) = 1
  rw [he, Fintype.sum_prod_type]
  unfold f
  simp_rw [← Finset.sum_div, shiftedBinomialBinMass_total]
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  simp [hL₀.ne']

/-- The shared feasible support gives the same affinity as the quantizer's
conditional-bin formula. -/
theorem feasibleShiftedBinMass_affinity (n L : ℕ) (hL : 0 < L) {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (∑ y : FeasibleShiftedBin n L, Real.sqrt (feasibleShiftedBinMass p y * feasibleShiftedBinMass q y)) =
      shiftedBinomialAffinity n L p q := by
  let S := fun y : Fin L × Fin (n+1) => ∃ k : Fin (n+1), (k.val + y.1.val) / L = y.2.val
  let f := fun y : Fin L × Fin (n+1) =>
    Real.sqrt ((shiftedBinomialBinMass n p y.1 y.2 / L) * (shiftedBinomialBinMass n q y.1 y.2 / L))
  have hz : ∑ i : {y // ¬ S y}, f i.val = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [f, shiftedBinomialBinMass_eq_zero_of_infeasible n L p i.val.1 i.val.2 i.property]
  have he := Fintype.sum_subtype_add_sum_subtype S f
  rw [hz, add_zero] at he
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  change (∑ i : {y // S y}, f i.val) = _
  rw [he, Fintype.sum_prod_type]
  have hroot (v : Fin L) (b : Fin (n+1)) :
      f (v,b) = Real.sqrt (shiftedBinomialBinMass n p v b * shiftedBinomialBinMass n q v b) / L := by
    unfold f
    rw [div_mul_div_comm, ← pow_two, Real.sqrt_div
      (mul_nonneg (shiftedBinomialBinMass_nonneg n hp hp' v b)
        (shiftedBinomialBinMass_nonneg n hq hq' v b)), Real.sqrt_sq hL₀.le]
  simp_rw [hroot, ← Finset.sum_div]
  rfl

theorem feasibleShiftedBinMass_log_concave {n L : ℕ} (hn : 0 < n) (y : FeasibleShiftedBin n L) :
    ConcaveOn ℝ (Ioo (0:ℝ) 1) (fun p => Real.log (feasibleShiftedBinMass p y)) := by
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.zero_lt_of_lt y.val.1.isLt
  have h := shiftedBinomialBinMass_log_concave hn y.val.1 y.val.2 y.property
  apply (h.sub (convexOn_const (Real.log (L:ℝ)) (convex_Ioo _ _))).congr
  intro p hp
  have hm := (feasibleShiftedBinMass_pos hp.1 hp.2 y).ne'
  unfold feasibleShiftedBinMass at hm ⊢
  have hnum : shiftedBinomialBinMass n p y.val.1 y.val.2 ≠ 0 := by
    intro hz
    exact hm (by rw [hz, zero_div])
  exact (Real.log_div hnum hL.ne').symm

/-- The independent product likelihood on the Cartesian product of the
feasible supports. -/
def shiftedBinomialProductMass {ι : Type*} [Fintype ι] {n L : ι → ℕ}
    (p : ι → ℝ) (y : ∀ i, FeasibleShiftedBin (n i) (L i)) : ℝ :=
  ∏ i, feasibleShiftedBinMass (p i) (y i)

theorem shiftedBinomialProductMass_total {ι : Type*} [Fintype ι] (n L : ι → ℕ)
    (hL : ∀ i, 0 < L i) (p : ι → ℝ) :
    (∑ y, shiftedBinomialProductMass (n := n) (L := L) p y) = 1 := by
  unfold shiftedBinomialProductMass
  rw [← Fintype.prod_sum]
  simp [feasibleShiftedBinMass_total, hL]

/-- Exact multiplicativity of the affinity of independently shifted counts. -/
theorem shiftedBinomialProductMass_affinity {ι : Type*} [Fintype ι] (n L : ι → ℕ)
    (hL : ∀ i, 0 < L i) (p q : ι → Icc (0:ℝ) 1) :
    (∑ y, Real.sqrt (shiftedBinomialProductMass (n := n) (L := L) (fun i => p i) y *
      shiftedBinomialProductMass (n := n) (L := L) (fun i => q i) y)) =
    ∏ i, shiftedBinomialAffinity (n i) (L i) (p i) (q i) := by
  have hm (w : ι → Icc (0:ℝ) 1) (i : ι) (y : FeasibleShiftedBin (n i) (L i)) :
      0 ≤ feasibleShiftedBinMass (w i) y :=
    div_nonneg (shiftedBinomialBinMass_nonneg (n i) (w i).property.1 (w i).property.2 y.val.1 y.val.2)
      (Nat.cast_nonneg _)
  unfold shiftedBinomialProductMass
  simp_rw [← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun i _ => mul_nonneg (hm p i _) (hm q i _))]
  rw [← Fintype.prod_sum (fun (i : ι) (b : FeasibleShiftedBin (n i) (L i)) =>
    Real.sqrt (feasibleShiftedBinMass (p i) b * feasibleShiftedBinMass (q i) b))]
  apply Finset.prod_congr rfl
  intro i _
  exact feasibleShiftedBinMass_affinity (n i) (L i) (hL i)
    (p i).property.1 (p i).property.2 (q i).property.1 (q i).property.2

/-- The finite mass is the singleton probability of the independent product
of the actual joint, public-shift-and-bin release laws. -/
theorem shiftedBinomialProductMass_eq_measureReal {ι : Type*} [Fintype ι]
    {n L : ι → ℕ} (hL : ∀ i, 0 < L i) (p : ι → Icc (0:ℝ) 1)
    (y : ∀ i, FeasibleShiftedBin (n i) (L i)) :
    shiftedBinomialProductMass (fun i => p i) y =
      (Measure.pi (fun i => shiftedBinomialLaw (n i) (L i) (hL i) (p i))).real
        {fun i => ((y i).val.1, (y i).val.2.val)} := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  unfold shiftedBinomialProductMass feasibleShiftedBinMass
  apply Finset.prod_congr rfl
  intro i _
  rw [shiftedBinomialLaw_singleton, ENNReal.toReal_ofReal]
  exact div_nonneg (shiftedBinomialBinMass_nonneg (n i) (p i).property.1 (p i).property.2 _ _)
      (Nat.cast_nonneg _)

theorem shiftedBinomialProductMass_continuous {ι : Type*} [Fintype ι]
    {n L : ι → ℕ} (p : ι → ℝ → ℝ) (hp : ∀ i, Continuous (p i))
    (y : ∀ i, FeasibleShiftedBin (n i) (L i)) :
    Continuous (fun u => shiftedBinomialProductMass (fun i => p i u) y) :=
  continuous_finsetProd _ (fun i _ => (feasibleShiftedBinMass_continuous (y i)).comp (hp i))

theorem shiftedBinomialProductMass_pos {ι : Type*} [Fintype ι]
    {n L : ι → ℕ} (p : ι → ℝ) (hp : ∀ i, p i ∈ Ioo (0:ℝ) 1)
    (y : ∀ i, FeasibleShiftedBin (n i) (L i)) :
    0 < shiftedBinomialProductMass p y :=
  Finset.prod_pos (fun i _ => feasibleShiftedBinMass_pos (hp i).1 (hp i).2 (y i))

/-- Affine success probabilities preserve joint log-likelihood concavity. -/
theorem shiftedBinomialProductMass_log_concave {ι : Type*} [Fintype ι]
    {n L : ι → ℕ} (hn : ∀ i, 0 < n i) {I : Set ℝ} (hI : Convex ℝ I)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) (hp : ∀ u ∈ I, ∀ i, p i u ∈ Ioo (0:ℝ) 1)
    (y : ∀ i, FeasibleShiftedBin (n i) (L i)) :
    ConcaveOn ℝ I (fun u => Real.log (shiftedBinomialProductMass (fun i => p i u) y)) := by
  let f (i : ι) (u : ℝ) := Real.log (feasibleShiftedBinMass (p i u) (y i))
  have h (i : ι) : ConcaveOn ℝ I (f i) :=
    ((feasibleShiftedBinMass_log_concave (hn i) (y i)).comp_affineMap (p i)).subset
      (fun u hu => hp u hu i) hI
  have hs (s : Finset ι) : ConcaveOn ℝ I (fun u => ∑ i ∈ s, f i u) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using concaveOn_const (0:ℝ) hI
    | insert i s hi ih =>
      apply ((h i).add ih).congr
      intro u _
      simp only [Finset.sum_insert hi, Pi.add_apply]
  apply (hs Finset.univ).congr
  intro u hu
  symm
  unfold shiftedBinomialProductMass
  exact Real.log_prod (fun i _ => (feasibleShiftedBinMass_pos (hp u hu i).1 (hp u hu i).2 (y i)).ne')

/-- A finite sum of minima of nonnegative quadratic and linear terms. -/
def shiftedBinomialProductProfile {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (δ : ι → ℝ) (p : ι → ℝ →ᵃ[ℝ] ℝ) (t : ℝ) : ℝ :=
  ∑ i, min ((n i:ℝ)*min 1 (δ i*Real.sqrt (n i:ℝ))*(|((p i).linear 1)| * t)^2)
    ((n i:ℝ)*δ i*(|((p i).linear 1)| * t))

private theorem affine_abs_sub (p : ℝ →ᵃ[ℝ] ℝ) (u v : ℝ) :
    |p u - p v| = |p.linear 1| * |v-u| := by
  have he := p.linearMap_vsub u v
  change p.linear (u-v) = p u - p v at he
  rw [← he, show u-v = (u-v) • (1:ℝ) by simp, LinearMap.map_smul, smul_eq_mul, abs_mul,
    abs_sub_comm u v, mul_comm]

private theorem min_nonneg_linear_quadratic_grows {A B s t : ℝ} (hA : 0 ≤ A) (hs : 0 < s)
    (hst : s ≤ t) :
    (t/s) * min (A*s^2) (B*s) ≤ min (A*t^2) (B*t) := by
  have ht : 0 ≤ t := hs.le.trans hst
  have hfactor : 0 ≤ t/s := div_nonneg ht hs.le
  have he : (t/s)*s = t := div_mul_cancel₀ _ hs.ne'
  apply le_min
  · calc
      _ ≤ (t/s)*(A*s^2) := mul_le_mul_of_nonneg_left (min_le_left _ _) hfactor
      _ = A*t*s := by rw [pow_two]; calc
        _ = A*((t/s)*s)*s := by ring
        _ = _ := by rw [he]
      _ ≤ A*t^2 := by rw [pow_two, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hst (by positivity)
  · calc
      _ ≤ (t/s)*(B*s) := mul_le_mul_of_nonneg_left (min_le_right _ _) hfactor
      _ = B*((t/s)*s) := by ring
      _ = _ := by rw [he]

theorem shiftedBinomialProductProfile_grows {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (δ : ι → ℝ) (hδ : ∀ i, 0 ≤ δ i) (p : ι → ℝ →ᵃ[ℝ] ℝ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (t/s) * shiftedBinomialProductProfile n δ p s ≤ shiftedBinomialProductProfile n δ p t := by
  unfold shiftedBinomialProductProfile
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let A := (n i:ℝ)*min 1 (δ i*Real.sqrt (n i:ℝ)) * |((p i).linear 1)|^2
  let B := (n i:ℝ)*δ i* |((p i).linear 1)|
  have hmin : 0 ≤ min 1 (δ i*Real.sqrt (n i:ℝ)) :=
    le_min (by norm_num) (mul_nonneg (hδ i) (Real.sqrt_nonneg _))
  have h := min_nonneg_linear_quadratic_grows (A := A) (B := B) (by positivity) hs hst
  have eq (x : ℝ) : min ((n i:ℝ)*min 1 (δ i*Real.sqrt (n i:ℝ))*(|((p i).linear 1)| * x)^2)
      ((n i:ℝ)*δ i*(|((p i).linear 1)| * x)) = min (A*x^2) (B*x) := by
    congr 1 <;> dsimp [A,B] <;> ring
  rw [eq s, eq t]
  exact h

/-- The exact single-site affinity rates add across independent sites with
affine success probabilities, including slopes of either sign. -/
theorem shiftedBinomialProductMass_affinity_exp :
    ∃ c > (0:ℝ), ∀ {ι : Type u} [Fintype ι], ∀ (n : ι → ℕ), (∀ i, 0 < n i) →
      ∀ δ : ι → ℝ, (∀ i, 0 < δ i) → (∀ i, δ i ≤ 1/2) →
      ∀ (p : ι → ℝ →ᵃ[ℝ] ℝ) (u v : ℝ),
      (∀ i, p i u ∈ Icc (1/4:ℝ) (3/4)) → (∀ i, p i v ∈ Icc (1/4:ℝ) (3/4)) →
      (∑ y, Real.sqrt (shiftedBinomialProductMass (n := n) (L := fun i => shiftedBinomialCeilWidth (δ i))
          (fun i => p i u) y * shiftedBinomialProductMass (fun i => p i v) y)) ≤
      Real.exp (-c * shiftedBinomialProductProfile n δ p (|v-u|)) := by
  obtain ⟨c,hc,h⟩ := shiftedBinomialAffinity_neg_log
  refine ⟨c,hc,?_⟩
  intro ι _ n hn δ hδ hδ' p u v hu hv
  let L (i : ι) := shiftedBinomialCeilWidth (δ i)
  have hL (i : ι) : 0 < L i := shiftedBinomialCeilWidth_pos (hδ i)
  have hu' (i : ι) : p i u ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨h1,h2⟩ := hu i
    exact ⟨by linarith, by linarith⟩
  have hv' (i : ι) : p i v ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨h1,h2⟩ := hv i
    exact ⟨by linarith, by linarith⟩
  let pu (i : ι) : Icc (0:ℝ) 1 := ⟨p i u, (hu' i).1.le, (hu' i).2.le⟩
  let pv (i : ι) : Icc (0:ℝ) 1 := ⟨p i v, (hv' i).1.le, (hv' i).2.le⟩
  change (∑ y, Real.sqrt (shiftedBinomialProductMass (n := n) (L := L) (fun i => pu i) y *
    shiftedBinomialProductMass (fun i => pv i) y)) ≤ _
  rw [shiftedBinomialProductMass_affinity n L hL pu pv]
  have hA (i : ι) : 0 < shiftedBinomialAffinity (n i) (L i) (p i u) (p i v) :=
    shiftedBinomialAffinity_pos (n i) (L i) (hL i) (hu' i).1 (hu' i).2 (hv' i).1 (hv' i).2
  apply (Real.log_le_iff_le_exp (Finset.prod_pos (fun i _ => hA i))).mp
  rw [Real.log_prod (fun i _ => (hA i).ne')]
  unfold shiftedBinomialProductProfile
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := h (n i) (hn i) (δ i) (hδ i) (hδ' i) (p i u) (p i v) (hu i) (hv i)
  have hsq : (p i u - p i v)^2 = (|((p i).linear 1)| * |v-u|)^2 := by
    rw [← sq_abs (p i u-p i v), affine_abs_sub]
  rw [hsq, affine_abs_sub] at h₁
  linarith only [h₁]

/-- Uniform risk of the finite one-round shifted-count estimator on the full
parameter interval. The center is used if the profile reaches one too late. -/
theorem shiftedBinomialProduct_estimator_risk :
    ∃ C > (0:ℝ), ∀ {ι : Type u} [Fintype ι], ∀ (n : ι → ℕ), (∀ i, 0 < n i) →
      ∀ δ : ι → ℝ, (∀ i, 0 < δ i) → (∀ i, δ i ≤ 1/2) →
      ∀ (p : ι → ℝ →ᵃ[ℝ] ℝ) (u₀ h s : ℝ), 0 ≤ h → 0 < s →
      (∀ u ∈ Icc (u₀-h) (u₀+h), ∀ i, p i u ∈ Icc (1/4:ℝ) (3/4)) →
      1 ≤ shiftedBinomialProductProfile n δ p s →
      ∃ f : (∀ i, FeasibleShiftedBin (n i) (shiftedBinomialCeilWidth (δ i))) → ℝ,
      ∀ u ∈ Icc (u₀-h) (u₀+h),
        (∑ y, shiftedBinomialProductMass (fun i => p i u) y * (f y-u)^2) ≤ C * min (h^2) (s^2) := by
  obtain ⟨c,hc,haff⟩ := shiftedBinomialProductMass_affinity_exp
  let K := 4*Real.exp c / c^2
  let C := max 1 K
  have hC : 0 < C := (show (0:ℝ) < 1 by norm_num).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ι _ n hn δ hδ hδ' p u₀ h s hh hs hp hF
  let I := Icc (u₀-h) (u₀+h)
  let L (i : ι) := shiftedBinomialCeilWidth (δ i)
  let Y := ∀ i, FeasibleShiftedBin (n i) (L i)
  let P (u : ℝ) (y : Y) := shiftedBinomialProductMass (fun i => p i u) y
  have hI₀ : u₀ ∈ I := ⟨by linarith, by linarith⟩
  have hL (i : ι) : 0 < L i := shiftedBinomialCeilWidth_pos (hδ i)
  have htotal (u : ℝ) : ∑ y : Y, P u y = 1 :=
    shiftedBinomialProductMass_total n L hL (fun i => p i u)
  have hint (u : ℝ) (hu : u ∈ I) (i : ι) : p i u ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨h1,h2⟩ := hp u hu i
    exact ⟨by linarith, by linarith⟩
  have hP (u : ℝ) (hu : u ∈ I) (y : Y) : 0 < P u y :=
    shiftedBinomialProductMass_pos (fun i => p i u) (hint u hu) y
  by_cases hhs : h ≤ s
  · refine ⟨fun _ => u₀, ?_⟩
    intro u hu
    have habs : |u₀-u| ≤ h := by
      rw [abs_le]
      exact ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
    have herr : (u₀-u)^2 ≤ h^2 := by
      rw [← sq_abs (u₀-u)]
      exact (sq_le_sq₀ (abs_nonneg _) hh).mpr habs
    have hmin : min (h^2) (s^2) = h^2 := min_eq_left ((sq_le_sq₀ hh hs.le).mpr hhs)
    rw [hmin]
    change (∑ y : Y, P u y * (u₀-u)^2) ≤ _
    rw [← Finset.sum_mul, htotal, one_mul]
    exact herr.trans (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
  · have hcP (y : Y) : ContinuousOn (fun u => P u y) I :=
      (shiftedBinomialProductMass_continuous (fun i u => p i u)
        (fun i => (p i).continuous_of_finiteDimensional) y).continuousOn
    obtain ⟨f,hf,hm⟩ := exists_finiteMLE (Y := Y) isCompact_Icc ⟨u₀,hI₀⟩ P hcP
    refine ⟨f,?_⟩
    intro u hu
    have hlog (y : Y) : ConcaveOn ℝ I (fun u => Real.log (P u y)) :=
      shiftedBinomialProductMass_log_concave hn (convex_Icc _ _) p hint y
    let F := shiftedBinomialProductProfile n δ p
    have hgrowth (t : ℝ) (hst : s ≤ t) : t/s ≤ F t :=
      (le_mul_of_one_le_right (div_nonneg (hs.le.trans hst) hs.le) hF).trans
        (shiftedBinomialProductProfile_grows n δ (fun i => (hδ i).le) p hs hst)
    have hr := finiteMLE_secondMoment_le_profile P hP (fun u _ => htotal u) hlog f hf hm F hc hs hgrowth
      (fun u hu v hv => haff n hn δ hδ hδ' p u v (hp u hu) (hp v hv)) hu
    have hmin : min (h^2) (s^2) = s^2 := min_eq_right ((sq_le_sq₀ hs.le hh).mpr (le_of_not_ge hhs))
    rw [hmin]
    exact hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end FormalDP
end
