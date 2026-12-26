import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Function.L2Space
import FormalDP.Probability.RadialClipping

/-!
# Poisson moments and discrete integration by parts

All integrals use Mathlib's actual Poisson probability measure. The shift
identity includes rate zero; no integrability is inferred from a default integral.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace FormalDP

/-- The mass recurrence underlying Poisson integration by parts. -/
theorem poisson_mass_succ (r : ℝ≥0) (n : ℕ) :
    (Real.exp (-(r : ℝ)) * (r : ℝ)^(n+1) / ((n+1).factorial : ℝ)) * (n+1) =
      (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial : ℝ)) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp

/-- Lift a summable shifted test function using the Poisson mass recurrence. -/
theorem poisson_hasSum_mul_shift (r : ℝ≥0) (f : ℕ → ℝ) {a : ℝ}
    (hf : HasSum (fun n : ℕ => (Real.exp (-(r : ℝ))*(r : ℝ)^n/(n.factorial : ℝ))*f (n+1)) a) :
    HasSum (fun n : ℕ => (Real.exp (-(r : ℝ))*(r : ℝ)^n/(n.factorial : ℝ))*((n : ℝ)*f n))
      ((r : ℝ)*a) := by
  have hh := hf.mul_left (r : ℝ)
  have he (n : ℕ) :
      (Real.exp (-(r : ℝ))*(r : ℝ)^(n+1)/((n+1).factorial : ℝ))*((n+1 : ℕ)*f (n+1)) =
        (r : ℝ)*((Real.exp (-(r : ℝ))*(r : ℝ)^n/(n.factorial : ℝ))*f (n+1)) := by
    rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, poisson_mass_succ]
    ring
  have hs : HasSum (fun n : ℕ => (Real.exp (-(r : ℝ))*(r : ℝ)^(n+1)/((n+1).factorial : ℝ))*
      (((n+1 : ℕ) : ℝ)*f (n+1))) ((r : ℝ)*a) := by
    convert! hh using 1
    funext n
    exact he n
  have ht := (hasSum_nat_add_iff (f := fun n : ℕ =>
    (Real.exp (-(r : ℝ))*(r : ℝ)^n/(n.factorial : ℝ))*((n : ℝ)*f n)) 1).mp hs
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, add_zero] using ht

/-- Integrability of the shifted test function controls the size-biased one. -/
theorem poisson_integrable_mul_of_shift (r : ℝ≥0) {f : ℕ → ℝ}
    (hf : Integrable (fun n : ℕ => f (n+1)) (poissonMeasure r)) :
    Integrable (fun n : ℕ => (n : ℝ)*f n) (poissonMeasure r) := by
  apply integrable_poissonMeasure_iff.mpr
  have hs := (integrable_poissonMeasure_iff.mp hf).hasSum
  have hh := poisson_hasSum_mul_shift r (fun n : ℕ => ‖f n‖) hs
  simpa only [norm_mul, Real.norm_natCast] using hh.summable

/-- Poisson integration by parts, including the zero-rate distribution. -/
theorem poisson_integral_mul (r : ℝ≥0) {f : ℕ → ℝ}
    (hf : Integrable (fun n : ℕ => f (n+1)) (poissonMeasure r)) :
    (∫ n : ℕ, (n : ℝ)*f n ∂poissonMeasure r) =
      (r : ℝ)*(∫ n : ℕ, f (n+1) ∂poissonMeasure r) := by
  have hs := hasSum_integral_poissonMeasure hf
  simp only [smul_eq_mul] at hs
  exact (hasSum_integral_poissonMeasure (poisson_integrable_mul_of_shift r hf)).unique
    (poisson_hasSum_mul_shift r f hs)

theorem poisson_integrable_id (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  simpa using poisson_integrable_mul_of_shift r (f := fun _ => 1) (integrable_const 1)

theorem poisson_integral_id (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = r := by
  simpa using poisson_integral_mul r (f := fun _ => 1) (integrable_const 1)

theorem poisson_integrable_sq (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)^2) (poissonMeasure r) := by
  have hh : Integrable (fun n : ℕ => ((n+1 : ℕ) : ℝ)) (poissonMeasure r) := by
    simpa using (poisson_integrable_id r).add (integrable_const 1)
  simpa only [pow_two] using poisson_integrable_mul_of_shift r hh

theorem poisson_integral_sq (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ)^2 ∂poissonMeasure r) = (r : ℝ)^2+r := by
  have hh : Integrable (fun n : ℕ => ((n+1 : ℕ) : ℝ)) (poissonMeasure r) := by
    simpa using (poisson_integrable_id r).add (integrable_const 1)
  have he := poisson_integral_mul r hh
  simp only [Nat.cast_add, Nat.cast_one] at he
  rw [integral_add (poisson_integrable_id r) (integrable_const 1), poisson_integral_id] at he
  simpa [pow_two, mul_add] using he

theorem poisson_memLp_two (r : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr (poisson_integrable_sq r)

theorem poisson_integral_centered_sq (r : ℝ≥0) :
    (∫ n : ℕ, ((n : ℝ)-(r : ℝ))^2 ∂poissonMeasure r) = r := by
  have he (n : ℕ) : ((n : ℝ)-(r : ℝ))^2 = (n : ℝ)^2-2*(r : ℝ)*(n : ℝ)+(r : ℝ)^2 := by ring
  simp_rw [he]
  have hi : (∫ n : ℕ, (n : ℝ)^2-2*(r : ℝ)*(n : ℝ)+(r : ℝ)^2 ∂poissonMeasure r) =
      (∫ n : ℕ, (n : ℝ)^2-2*(r : ℝ)*(n : ℝ) ∂poissonMeasure r) + (r : ℝ)^2 := by
    convert! integral_add ((poisson_integrable_sq r).sub
      ((poisson_integrable_id r).const_mul (2*(r : ℝ))))
      (integrable_const ((r : ℝ)^2)) using 1
    simp
  rw [hi, integral_sub (poisson_integrable_sq r) ((poisson_integrable_id r).const_mul (2*(r : ℝ))),
    integral_const_mul, poisson_integral_sq, poisson_integral_id]
  ring

/-- Centered Stein identity, with the integrability obligations explicit. -/
theorem poisson_stein (r : ℝ≥0) {f : ℕ → ℝ}
    (hf : Integrable f (poissonMeasure r))
    (hs : Integrable (fun n : ℕ => f (n+1)) (poissonMeasure r)) :
    (∫ n : ℕ, ((n : ℝ)-(r : ℝ))*f n ∂poissonMeasure r) =
      (r : ℝ)*(∫ n : ℕ, f (n+1)-f n ∂poissonMeasure r) := by
  simp_rw [sub_mul]
  rw [integral_sub (poisson_integrable_mul_of_shift r hs) (hf.const_mul _),
    integral_const_mul, poisson_integral_mul r hs, integral_sub hs hf]
  ring

/-- The positive centered first moment is a single Poisson mass, including
integer rates (where the centered atom contributes zero). -/
theorem poisson_integral_centered_posPart (r : ℝ≥0) :
    (∫ n : ℕ, max ((n : ℝ)-(r : ℝ)) 0 ∂poissonMeasure r) =
      (r : ℝ)*(poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
  let m := ⌊(r : ℝ)⌋₊
  let f : ℕ → ℝ := fun n => if m < n then 1 else 0
  have hf : Integrable f (poissonMeasure r) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun n => by
      dsimp [f]; split_ifs <;> norm_num)
  have hs : Integrable (fun n => f (n+1)) (poissonMeasure r) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun n => by
      dsimp [f]; split_ifs <;> norm_num)
  have he (n : ℕ) : max ((n : ℝ)-(r : ℝ)) 0 = ((n : ℝ)-(r : ℝ))*f n := by
    dsimp [f]
    by_cases h : m < n
    · rw [ite_eq_left h, mul_one, max_eq_left]
      exact sub_nonneg.mpr ((Nat.floor_lt r.coe_nonneg).mp h).le
    · rw [ite_eq_right h, mul_zero, max_eq_right]
      have hn : n ≤ m := Nat.le_of_not_gt h
      have hh : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
      exact sub_nonpos.mpr (hh.trans (Nat.floor_le r.coe_nonneg))
  have hd (n : ℕ) : f (n+1)-f n = ({m} : Set ℕ).indicator (fun _ => (1 : ℝ)) n := by
    dsimp [f]
    by_cases h : n = m
    · subst n; simp
    · have hsame : (m < n+1) ↔ m < n := by omega
      simp [hsame, h]
  simp_rw [he]
  rw [poisson_stein r hf hs]
  simp_rw [hd]
  rw [integral_indicator_const 1 (measurableSet_singleton m)]
  simp [m]

/-- Exact absolute centered first moment for the actual Poisson law. -/
theorem poisson_integral_centered_abs (r : ℝ≥0) :
    (∫ n : ℕ, |(n : ℝ)-(r : ℝ)| ∂poissonMeasure r) =
      2*(r : ℝ)*(poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
  have hc : Integrable (fun n : ℕ => (n : ℝ)-(r : ℝ)) (poissonMeasure r) :=
    (poisson_integrable_id r).sub (integrable_const (r : ℝ))
  have hp : Integrable (fun n : ℕ => max ((n : ℝ)-(r : ℝ)) 0) (poissonMeasure r) :=
    hc.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have he (x : ℝ) : |x| = 2*max x 0-x := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx, max_eq_left hx]; ring
    · rw [abs_of_neg (lt_of_not_ge hx), max_eq_right (le_of_not_ge hx)]; ring
  simp_rw [he]
  rw [integral_sub (hp.const_mul 2) hc, integral_const_mul,
    poisson_integral_centered_posPart, integral_sub (poisson_integrable_id r) (integrable_const _),
    poisson_integral_id]
  simp
  ring

/-- A positive Poisson atom makes every nonnegative integrable test positive
as soon as it is positive at one count. -/
theorem poisson_integral_pos {r : ℝ≥0} (hr : 0 < r) {f : ℕ → ℝ}
    (hf : Integrable f (poissonMeasure r)) (hnon : ∀ n, 0 ≤ f n)
    {n : ℕ} (hn : 0 < f n) : 0 < ∫ k, f k ∂poissonMeasure r := by
  apply (integral_pos_iff_support_of_nonneg hnon hf).mpr
  have hm : 0 < poissonMeasure r {n} := by
    rw [poissonMeasure_singleton, ENNReal.ofReal_pos]
    positivity
  exact hm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hn.ne'))

/-- Lower stop-loss function E(a−X)₊. -/
def poissonLowerTail (r : ℝ≥0) (a : ℝ) : ℝ :=
  radialExcess (poissonMeasure r) (fun n : ℕ => -(n : ℝ)) (-a)

/-- Upper stop-loss function E(X−b)₊. -/
def poissonUpperTail (r : ℝ≥0) (b : ℝ) : ℝ :=
  radialExcess (poissonMeasure r) (fun n : ℕ => (n : ℝ)) b

theorem poissonLowerTail_eq_integral (r : ℝ≥0) (a : ℝ) :
    poissonLowerTail r a = ∫ n : ℕ, max (a-(n : ℝ)) 0 ∂poissonMeasure r := by
  unfold poissonLowerTail radialExcess
  congr 1
  funext n
  congr 1
  ring

theorem poissonLowerTail_integrable (r : ℝ≥0) (a : ℝ) :
    Integrable (fun n : ℕ => max (a-(n : ℝ)) 0) (poissonMeasure r) :=
  ((integrable_const a).sub (poisson_integrable_id r)).sup (integrable_const 0)

theorem poissonUpperTail_integrable (r : ℝ≥0) (b : ℝ) :
    Integrable (fun n : ℕ => max ((n : ℝ)-b) 0) (poissonMeasure r) :=
  radialExcess_integrable (poisson_integrable_id r) b

theorem continuous_poissonLowerTail (r : ℝ≥0) : Continuous (poissonLowerTail r) :=
  (continuous_radialExcess (poisson_integrable_id r).neg).comp continuous_neg

theorem continuous_poissonUpperTail (r : ℝ≥0) : Continuous (poissonUpperTail r) :=
  continuous_radialExcess (poisson_integrable_id r)

theorem poissonLowerTail_nonneg (r : ℝ≥0) (a : ℝ) : 0 ≤ poissonLowerTail r a :=
  radialExcess_nonneg _ _

theorem poissonUpperTail_pos {r : ℝ≥0} (hr : 0 < r) (b : ℝ) : 0 < poissonUpperTail r b := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact poisson_integral_pos hr (poissonUpperTail_integrable r b)
    (fun _ => le_max_right _ _) (lt_max_of_lt_left (sub_pos.mpr hn))

theorem poissonLowerTail_zero (r : ℝ≥0) : poissonLowerTail r 0 = 0 := by
  rw [poissonLowerTail_eq_integral]
  have he (n : ℕ) : max ((0 : ℝ)-(n : ℝ)) 0 = 0 := max_eq_right (sub_nonpos.mpr (Nat.cast_nonneg n))
  simp only [he, integral_zero]

theorem poissonUpperTail_zero (r : ℝ≥0) : poissonUpperTail r 0 = r := by
  rw [poissonUpperTail, radialExcess_zero (Filter.Eventually.of_forall fun n : ℕ => Nat.cast_nonneg n),
    poisson_integral_id]

/-- Strict increase of the lower tail on nonnegative thresholds, witnessed
by the atom at zero. -/
theorem poissonLowerTail_strictMonoOn {r : ℝ≥0} (hr : 0 < r) :
    StrictMonoOn (poissonLowerTail r) (Set.Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have hi := (poissonLowerTail_integrable r b).sub (poissonLowerTail_integrable r a)
  have hp : 0 < ∫ n : ℕ, max (b-(n : ℝ)) 0-max (a-(n : ℝ)) 0 ∂poissonMeasure r := by
    apply poisson_integral_pos hr hi (fun n => sub_nonneg.mpr (max_le_max (by linarith) le_rfl))
      (n := 0)
    simpa only [Pi.sub_apply, Nat.cast_zero, sub_zero, max_eq_left ha, max_eq_left hb] using sub_pos.mpr hab
  rw [integral_sub (poissonLowerTail_integrable r b) (poissonLowerTail_integrable r a),
    ← poissonLowerTail_eq_integral, ← poissonLowerTail_eq_integral] at hp
  exact sub_pos.mp hp

/-- Strict decrease of the upper tail at every finite threshold, witnessed
by an atom beyond both thresholds. -/
theorem poissonUpperTail_strictAnti {r : ℝ≥0} (hr : 0 < r) :
    StrictAnti (poissonUpperTail r) := by
  intro a b hab
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have hi := (poissonUpperTail_integrable r a).sub (poissonUpperTail_integrable r b)
  have hp : 0 < ∫ k : ℕ, max ((k : ℝ)-a) 0-max ((k : ℝ)-b) 0 ∂poissonMeasure r := by
    apply poisson_integral_pos hr hi (fun k => sub_nonneg.mpr (max_le_max (by linarith) le_rfl))
      (n := n)
    simp only [Pi.sub_apply]
    rw [max_eq_left (by linarith : 0 ≤ (n : ℝ)-a), max_eq_left (by linarith : 0 ≤ (n : ℝ)-b)]
    linarith
  rw [integral_sub (poissonUpperTail_integrable r a) (poissonUpperTail_integrable r b)] at hp
  exact sub_pos.mp hp

/-- Difference of the stop-loss functions retains the actual mean. -/
theorem poissonLowerTail_eq_upper_add (r : ℝ≥0) (a : ℝ) :
    poissonLowerTail r a = poissonUpperTail r a+a-(r : ℝ) := by
  rw [poissonLowerTail_eq_integral]
  have he (n : ℕ) : max (a-(n : ℝ)) 0 = max ((n : ℝ)-a) 0+a-(n : ℝ) := by
    by_cases hn : a ≤ (n : ℝ)
    · rw [max_eq_right (by linarith : a-(n : ℝ) ≤ 0), max_eq_left (by linarith : 0 ≤ (n : ℝ)-a)]; ring
    · rw [max_eq_left (by linarith : 0 ≤ a-(n : ℝ)), max_eq_right (by linarith : (n : ℝ)-a ≤ 0)]; ring
  simp_rw [he]
  have hi : Integrable (fun n : ℕ => max ((n : ℝ)-a) 0+a) (poissonMeasure r) :=
    (poissonUpperTail_integrable r a).add (integrable_const a)
  rw [integral_sub hi (poisson_integrable_id r),
    integral_add (poissonUpperTail_integrable r a) (integrable_const a), poisson_integral_id]
  simp [poissonUpperTail, radialExcess]

theorem poissonUpperTail_mean (r : ℝ≥0) :
    poissonUpperTail r r = (r : ℝ)*(poissonMeasure r).real {⌊(r : ℝ)⌋₊} :=
  poisson_integral_centered_posPart r

theorem poissonLowerTail_mean (r : ℝ≥0) :
    poissonLowerTail r r = (r : ℝ)*(poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
  rw [poissonLowerTail_eq_upper_add, add_sub_cancel_right, poissonUpperTail_mean]

/-- The actual count law identifies its mean, including the zero-mean boundary. -/
theorem poissonMeasure_injective : Function.Injective poissonMeasure := by
  intro r s h
  have he := congrArg (fun μ : Measure ℕ => ∫ n, (n : ℝ) ∂μ) h
  simp only [poisson_integral_id] at he
  exact NNReal.eq he

end FormalDP
