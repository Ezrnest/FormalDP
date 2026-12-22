import FormalDP.Privacy.Renyi
import FormalDP.Probability.Kernels

/-!
# Zero-concentrated differential privacy

Replacement zCDP is preserved by postprocessing and yields testing bounds for groups.
-/

section

/-! The exact replacement-adjacency definition `def:zcdp`, at every order greater than one.
Postprocessing uses the Rényi data-processing inequality. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}

/-- Privacy budgets are real; the nonnegative-budget condition is explicit where needed. -/
def IsZCDP (M : Mechanism X Z n) (ρ : ℝ) : Prop :=
  ∀ S T, Adjacent S T → ∀ a : RenyiOrder,
    renyiDivergence a (M.kernel S) (M.kernel T) ≤ ((a : ℝ) * ρ : ℝ)

theorem isZCDP_mono (M : Mechanism X Z n) {ρ σ : ℝ} (h : IsZCDP M ρ)
    (hρσ : ρ ≤ σ) : IsZCDP M σ := by
  intro S T hST a
  exact (h S T hST a).trans (EReal.coe_le_coe (mul_le_mul_of_nonneg_left hρσ
    (le_of_lt (lt_trans zero_lt_one a.property))))

/-- Increasing the privacy budget preserves the guarantee. -/
theorem IsZCDP.mono {M : Mechanism X Z n} {ρ σ : ℝ} (h : IsZCDP M ρ)
    (hρσ : ρ ≤ σ) : IsZCDP M σ :=
  isZCDP_mono M h hρσ

/-- With a nonnegative budget, allowing unchanged records gives the same definition. -/
theorem isZCDP_iff_atMostOneChange (M : Mechanism X Z n) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsZCDP M ρ ↔ ∀ S T, AtMostOneChange S T → ∀ a : RenyiOrder,
      renyiDivergence a (M.kernel S) (M.kernel T) ≤ ((a : ℝ) * ρ : ℝ) := by
  apply adjacent_forall_iff_atMostOneChange
  intro S a
  rw [renyiDivergence_self]
  exact EReal.coe_nonneg.mpr (mul_nonneg (le_of_lt (lt_trans zero_lt_one a.property)) hρ)

/-- Every finite zCDP bound forces absolute continuity for every adjacent ordered pair. -/
theorem IsZCDP.absolutelyContinuous (M : Mechanism X Z n) {ρ : ℝ} (h : IsZCDP M ρ)
    (S T : Dataset X n) (hST : Adjacent S T) : M.kernel S ≪ M.kernel T := by
  by_contra hac
  have hbound := h S T hST ⟨2, by norm_num⟩
  rw [renyiDivergence_of_not_ac _ _ _ hac] at hbound
  exact EReal.coe_ne_top _ (top_le_iff.mp hbound)

/-- Reverse absolute continuity follows from symmetry of replacement adjacency. -/
theorem IsZCDP.mutuallyAbsolutelyContinuous (M : Mechanism X Z n) {ρ : ℝ}
    (h : IsZCDP M ρ) (S T : Dataset X n) (hST : Adjacent S T) :
    M.kernel S ≪ M.kernel T ∧ M.kernel T ≪ M.kernel S :=
  ⟨h.absolutelyContinuous M S T hST, h.absolutelyContinuous M T S hST.symm⟩

theorem isZCDP_zero_sample (M : Mechanism X Z 0) (ρ : ℝ) : IsZCDP M ρ := by
  intro S T hST
  exact (not_adjacent_zero S T hST).elim
/-- All likelihood-ratio power moments of adjacent output laws are finite. -/
theorem IsZCDP.renyiMoment_ne_top (M : Mechanism X Z n) {ρ : ℝ} (h : IsZCDP M ρ)
    (S T : Dataset X n) (hST : Adjacent S T) (a : RenyiOrder) :
    renyiMoment a (M.kernel S) (M.kernel T) ≠ ⊤ := by
  intro htop
  have hd := (renyiDivergence_eq_top_iff a _ _).mpr htop
  have hb := h S T hST a
  rw [hd] at hb
  exact EReal.coe_ne_top _ (top_le_iff.mp hb)

/-- When an adjacent pair exists, a valid real privacy budget must be nonnegative.
For an empty adjacency relation the definition is vacuous, as in the manuscript. -/
theorem IsZCDP.budget_nonneg (M : Mechanism X Z n) {ρ : ℝ} (h : IsZCDP M ρ)
    (S T : Dataset X n) (hST : Adjacent S T) : 0 ≤ ρ := by
  have hb := (renyiDivergence_nonneg ⟨2, by norm_num⟩ (M.kernel S) (M.kernel T)).trans
    (h S T hST ⟨2, by norm_num⟩)
  have hr : 0 ≤ (2 : ℝ) * ρ := EReal.coe_nonneg.mp hb
  linarith
end FormalDP
end

end

section

/-! Deterministic and randomized zCDP postprocessing, and the privacy-preserving
estimator-kernel representation used by the minimax risk formulation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
  {n p : ℕ}

theorem IsZCDP.postprocess (M : Mechanism X Z n) {ρ : ℝ} (h : IsZCDP M ρ)
    (f : Z → Y) (hf : Measurable f) : IsZCDP (M.postprocess f hf) ρ := by
  intro S T hST a
  rw [Mechanism.postprocess_apply, Mechanism.postprocess_apply]
  exact (renyiDivergence_map_le a (M.kernel S) (M.kernel T) f hf).trans (h S T hST a)

theorem IsZCDP.postprocessKernel (M : Mechanism X Z n) {ρ : ℝ} (h : IsZCDP M ρ)
    (K : Kernel Z Y) [IsMarkovKernel K] : IsZCDP (M.postprocessKernel K) ρ := by
  intro S T hST a
  change renyiDivergence a ((K ∘ₖ M.kernel) S) ((K ∘ₖ M.kernel) T) ≤ _
  rw [Kernel.comp_apply, Kernel.comp_apply]
  exact (renyiDivergence_kernel_le a (M.kernel S) (M.kernel T) K).trans (h S T hST a)

end FormalDP
end

end

section

/-! Equivalent exponential-moment bounds for the adaptive-composition proof.
No finite-moment or absolute-continuity hypothesis is silently assumed. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {Z : Type*} [MeasurableSpace Z]

/-- A real Rényi upper bound is exactly an exponential power-moment bound. -/
theorem renyiDivergence_le_iff_moment (a : RenyiOrder) (P Q : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (b : ℝ) :
    renyiDivergence a P Q ≤ (b : EReal) ↔
      renyiMoment a P Q ≤ ENNReal.ofReal (Real.exp (((a : ℝ) - 1) * b)) := by
  by_cases ht : renyiMoment a P Q = ⊤
  · rw [(renyiDivergence_eq_top_iff a P Q).mpr ht, ht]
    simp
  have hz : renyiMoment a P Q ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_renyiMoment a P Q))
  rw [renyiDivergence_finite_formula a P Q hz ht, EReal.coe_le_coe_iff]
  rw [ENNReal.le_ofReal_iff_toReal_le ht (Real.exp_pos _).le]
  rw [← Real.log_le_iff_le_exp (ENNReal.toReal_pos hz ht)]
  have ha : 0 < (a : ℝ) - 1 := sub_pos.mpr a.property
  rw [← div_eq_inv_mul, div_le_iff₀ ha]
  rw [mul_comm b]

/-- The unguarded RN integral is sufficient only together with absolute continuity. -/
theorem renyiDivergence_le_iff_ac_integral (a : RenyiOrder) (P Q : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (b : ℝ) :
    renyiDivergence a P Q ≤ (b : EReal) ↔ P ≪ Q ∧
      (∫⁻ z, P.rnDeriv Q z ^ (a : ℝ) ∂Q) ≤ ENNReal.ofReal (Real.exp (((a : ℝ) - 1) * b)) := by
  rw [renyiDivergence_le_iff_moment]
  by_cases h : P ≪ Q <;> simp [renyiMoment, h]

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- All orders and all global adjacent inputs are retained in the moment formulation. -/
theorem isZCDP_iff_moment (M : Mechanism X Z n) (ρ : ℝ) :
    IsZCDP M ρ ↔ ∀ S T, Adjacent S T → ∀ a : RenyiOrder,
      renyiMoment a (M.kernel S) (M.kernel T) ≤
        ENNReal.ofReal (Real.exp ((a : ℝ) * ((a : ℝ) - 1) * ρ)) := by
  unfold IsZCDP
  simp_rw [renyiDivergence_le_iff_moment]
  have halg (a : RenyiOrder) : ((a : ℝ) - 1) * ((a : ℝ) * ρ) =
      (a : ℝ) * ((a : ℝ) - 1) * ρ := by ring
  simp_rw [halg]
end FormalDP
end

end

namespace FormalDP
open MeasureTheory
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}

/-- Finite zCDP implies absolute continuity between any two deterministic
input datasets, not only adjacent ones. This also covers zero samples. -/
theorem IsZCDP.absolutelyContinuous_all (M : Mechanism X Z n) {ρ : ℝ}
    (h : IsZCDP M ρ) (S T : Dataset X n) : M.kernel S ≪ M.kernel T := by
  exact relation_of_adjacent (fun S T => M.kernel S ≪ M.kernel T)
    (fun _ => Measure.AbsolutelyContinuous.refl _)
    (fun _ _ _ hST hTV => hST.trans hTV) (h.absolutelyContinuous M) S T
end FormalDP

namespace FormalDP
open MeasureTheory ProbabilityTheory
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}

/-- Any two nonzero input mixtures of a finite-zCDP mechanism have equivalent
output laws. In particular, no domination assumption on the statistical model
is required for this step of the general impossibility proof. -/
theorem IsZCDP.output_mutuallyAbsolutelyContinuous (M : Mechanism X Z n) {ρ : ℝ}
    (h : IsZCDP M ρ) (μ ν : Measure (Dataset X n)) [NeZero μ] [NeZero ν] :
    (M.kernel ∘ₘ μ ≪ M.kernel ∘ₘ ν) ∧ (M.kernel ∘ₘ ν ≪ M.kernel ∘ₘ μ) :=
  ⟨kernel_comp_absolutelyContinuous_of_all M.kernel (h.absolutelyContinuous_all M) μ ν,
   kernel_comp_absolutelyContinuous_of_all M.kernel (h.absolutelyContinuous_all M) ν μ⟩
end FormalDP

namespace FormalDP
open MeasureTheory
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
/-- A quantitative event bound using only the order-two privacy inequality. -/
theorem IsZCDP.event_sq_le (M : Mechanism X Z n) {ρ : ℝ}
    (h : IsZCDP M ρ) (S T : Dataset X n) (hST : AtMostOneChange S T)
    (hρ : 0 ≤ ρ) {s : Set Z} (hs : MeasurableSet s) :
    M.kernel S s ^ 2 ≤ ENNReal.ofReal (Real.exp (2 * ρ)) * M.kernel T s := by
  have hd := ((isZCDP_iff_atMostOneChange M ρ hρ).mp h) S T hST ⟨2, by norm_num⟩
  have hm := (renyiDivergence_le_iff_moment ⟨2, by norm_num⟩ _ _ (2 * ρ)).mp hd
  norm_num at hm
  have hm' : renyiMoment ⟨2, by norm_num⟩ (M.kernel S) (M.kernel T) ≤
      ENNReal.ofReal (Real.exp (2 * ρ)) := by simpa using hm
  exact (measure_sq_le_renyiMoment_two _ _ (h.absolutelyContinuous_all M S T) hs).trans
    (mul_le_mul_left hm' _)

/-- Iterating the order-two comparison yields a uniform event bound between
arbitrary deterministic datasets. This bound is not the sharp zCDP group bound. -/
theorem IsZCDP.event_pow_le_all (M : Mechanism X Z n) {ρ : ℝ}
    (h : IsZCDP M ρ) (hρ : 0 ≤ ρ) (S T : Dataset X n)
    {s : Set Z} (hs : MeasurableSet s) :
    M.kernel S s ^ (2 ^ n) ≤
      ENNReal.ofReal (Real.exp (2 * ρ)) ^ (2 ^ n - 1) * M.kernel T s := by
  let C := ENNReal.ofReal (Real.exp (2 * ρ))
  have hp (k : ℕ) : M.kernel S s ^ (2 ^ k) ≤
      C ^ (2 ^ k - 1) * M.kernel (replacementPath S T k) s := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := h.event_sq_le M _ _ (replacementPath_step S T k) hρ hs
      have hp := pow_le_pow_left' ih 2
      rw [mul_pow, ← pow_mul, ← pow_mul] at hp
      have hh := hp.trans (mul_le_mul_right hstep (C ^ ((2 ^ k - 1) * 2)))
      have he : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
        have hpos : 0 < 2 ^ k := pow_pos (by decide) _
        rw [pow_succ]
        omega
      change M.kernel S s ^ (2 ^ k * 2) ≤
        C ^ ((2 ^ k - 1) * 2) * (C * M.kernel (replacementPath S T (k + 1)) s) at hh
      rw [← mul_assoc, ← pow_succ C, he] at hh
      simpa only [pow_succ] using hh
  simpa using hp n
end FormalDP

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
/-- The same event comparison survives arbitrary probability mixtures of inputs. -/
theorem IsZCDP.output_event_pow_le (M : Mechanism X Z n) {ρ : ℝ}
    (h : IsZCDP M ρ) (hρ : 0 ≤ ρ)
    (μ ν : Measure (Dataset X n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Z} (hs : MeasurableSet s) :
    (M.kernel ∘ₘ μ) s ^ (2 ^ n) ≤
      ENNReal.ofReal (Real.exp (2 * ρ)) ^ (2 ^ n - 1) * (M.kernel ∘ₘ ν) s := by
  let C := ENNReal.ofReal (Real.exp (2 * ρ)) ^ (2 ^ n - 1)
  have hp : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hfixed (T : Dataset X n) : (M.kernel ∘ₘ μ) s ^ (2 ^ n) ≤ C * M.kernel T s := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.le_rpow_inv_iff hp]
    rw [Measure.bind_apply hs M.kernel.aemeasurable]
    apply lintegral_le_const
    apply Filter.Eventually.of_forall
    intro S
    rw [ENNReal.le_rpow_inv_iff hp, ENNReal.rpow_natCast]
    exact h.event_pow_le_all M hρ S T hs
  have hh := lintegral_mono (fun T => hfixed T) (μ := ν)
  simpa only [lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (M.kernel.measurable_coe hs),
    Measure.bind_apply hs M.kernel.aemeasurable] using hh
end FormalDP
namespace FormalDP
open MeasureTheory ProbabilityTheory
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
/-- An explicit positive testing constant from iterated order-two comparison. -/
noncomputable def groupTestingLowerBound (n : ℕ) (ρ : ℝ) : ℝ≥0∞ :=
  min (1 / 2 : ℝ≥0∞)
      ((1 / 2 : ℝ≥0∞) ^ (2 ^ n) /
        ENNReal.ofReal (Real.exp (2 * ρ)) ^ (2 ^ n - 1))

/-- A strictly positive uniform lower bound for testing two arbitrary input
mixtures. The constant depends only on dataset length and privacy budget. -/
theorem IsZCDP.output_testing_lower (M : Mechanism X Z n) {ρ : ℝ}
    (h : IsZCDP M ρ) (hρ : 0 ≤ ρ)
    (μ ν : Measure (Dataset X n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Z} (hs : MeasurableSet s) :
    groupTestingLowerBound n ρ ≤
      (M.kernel ∘ₘ ν) s + (M.kernel ∘ₘ μ) sᶜ := by
  unfold groupTestingLowerBound
  let C := ENNReal.ofReal (Real.exp (2 * ρ)) ^ (2 ^ n - 1)
  have hC0 : C ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
  have hCt : C ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  by_cases hh : (1 / 2 : ℝ≥0∞) ≤ (M.kernel ∘ₘ μ) s
  · have hl := (pow_le_pow_left' hh (2 ^ n)).trans (h.output_event_pow_le M hρ μ ν hs)
    have hdiv : (1 / 2 : ℝ≥0∞) ^ (2 ^ n) / C ≤ (M.kernel ∘ₘ ν) s :=
      (ENNReal.div_le_iff hC0 hCt).mpr (by simpa only [C, mul_comm] using hl)
    exact (min_le_right _ _).trans (hdiv.trans le_self_add)
  · have hc : (1 / 2 : ℝ≥0∞) ≤ (M.kernel ∘ₘ μ) sᶜ := by
      by_contra hn
      have hadd := ENNReal.add_lt_add (lt_of_not_ge hh) (lt_of_not_ge hn)
      rw [measure_add_measure_compl hs, measure_univ] at hadd
      rw [← ENNReal.add_div] at hadd
      norm_num [ENNReal.div_self] at hadd
    exact (min_le_left _ _).trans (hc.trans le_add_self)

theorem groupTestingLowerBound_pos (n : ℕ) (ρ : ℝ) :
    0 < groupTestingLowerBound n ρ := by
  unfold groupTestingLowerBound
  apply lt_min
  · norm_num
  · exact ENNReal.div_pos (pow_ne_zero _ (by norm_num))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
end FormalDP
