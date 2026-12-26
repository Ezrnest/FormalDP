import FormalDP.Statistics.Decision.Minimax
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Priors and sequences of decision problems

A prior may be specified on an auxiliary parameter space, with almost sure
support after mapping to the experiment. For sequences only eventual support
is required. The admissible type may depend on the sample size.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace FormalDP

/-- A lower bound valid for every choice sequence is exactly a lower bound on the liminf
of the pointwise infima. Nonempty classes are essential; minimizers need not exist. -/
theorem le_liminf_iInf_iff_forall_sequences {I : ℕ → Type*} [∀ n, Nonempty (I n)]
    (f : ∀ n, I n → ℝ≥0∞) (C : ℝ≥0∞) :
    C ≤ liminf (fun n => ⨅ i, f n i) atTop ↔
      ∀ a : ∀ n, I n, C ≤ liminf (fun n => f n (a n)) atTop := by
  classical
  constructor
  · intro h a
    exact h.trans (liminf_le_liminf (Eventually.of_forall fun n => iInf_le (f n) (a n)))
  · intro h
    by_contra hn
    obtain ⟨b, hb, hbC⟩ := exists_between (lt_of_not_ge hn)
    have hf : ∃ᶠ n in atTop, (⨅ i, f n i) < b := frequently_lt_of_liminf_lt (by isBoundedDefault) hb
    have hchoice : ∀ n, ∃ i : I n, ((⨅ j, f n j) < b → f n i < b) := by
      intro n
      by_cases hn : (⨅ j, f n j) < b
      · obtain ⟨i, hi⟩ := iInf_lt_iff.mp hn
        exact ⟨i, fun _ => hi⟩
      · exact ⟨Classical.choice (inferInstance : Nonempty (I n)), fun hh => (hn hh).elim⟩
    choose a ha using hchoice
    have hfa : ∃ᶠ n in atTop, f n (a n) ≤ b := hf.mono fun n hn => (ha n hn).le
    exact (not_le_of_gt hbC) ((h a).trans (liminf_le_of_frequently_le' hfa))

/-- Finite nonnegative scaling commutes with the mechanism infimum, also at scale zero. -/
theorem ofReal_mul_iInf {I : Type*} [Nonempty I] (c : ℝ) (f : I → ℝ≥0∞) :
    ENNReal.ofReal c * (⨅ i, f i) = ⨅ i, ENNReal.ofReal c * f i :=
  ENNReal.mul_iInf (fun h => (ENNReal.ofReal_ne_top h).elim)

namespace Minimax

variable {C Θ U : Type*}

/-- Pull back a risk along a family without assuming the parameter space is measurable. -/
theorem bayes_le_iSup (r : Θ → ℝ≥0∞) {S : Set Θ} [MeasurableSpace U]
    {π : Measure U} [IsProbabilityMeasure π] {f : U → Θ}
    (h : ∀ᵐ u ∂π, f u ∈ S) :
    (∫⁻ u, r (f u) ∂π) ≤ ⨆ θ ∈ S, r θ := by
  calc
    _ ≤ ∫⁻ _ : U, (⨆ θ ∈ S, r θ) ∂π :=
      lintegral_mono_ae (h.mono fun u hu => le_iSup₂_of_le (f u) hu le_rfl)
    _ = _ := by simp

theorem le_valueOn_of_bayes (r : C → Θ → ℝ≥0∞) {S : Set Θ} [MeasurableSpace U]
    {π : Measure U} [IsProbabilityMeasure π] {f : U → Θ}
    (h : ∀ᵐ u ∂π, f u ∈ S) {b : ℝ≥0∞} (hb : ∀ c, b ≤ ∫⁻ u, r c (f u) ∂π) :
    b ≤ valueOn r S :=
  le_iInf fun c => (hb c).trans (bayes_le_iSup (r c) h)

variable {D : ℕ → Type*} [∀ n, Nonempty (D n)]

/-- Choose a candidate for each sample size, still before the unknown parameter. -/
theorem le_liminf_iff_sequences {Ξ : ℕ → Type*} (r : ∀ n, D n → Ξ n → ℝ≥0∞)
    (a : ℕ → ℝ) (b : ℝ≥0∞) :
    b ≤ liminf (fun n => ENNReal.ofReal (a n) * value (r n)) atTop ↔
      ∀ c : ∀ n, D n, b ≤ liminf (fun n => ENNReal.ofReal (a n) * ⨆ θ, r n (c n) θ) atTop := by
  simp_rw [value, ofReal_mul_iInf]
  exact le_liminf_iInf_iff_forall_sequences _ b

/-- A sequence of priors supported on the risk sets eventually suffices. -/
theorem le_liminf_of_bayes_sequences [MeasurableSpace U] (r : ∀ n, D n → Θ → ℝ≥0∞)
    (S : ℕ → Set Θ) (a : ℕ → ℝ) (π : ℕ → Measure U) [∀ n, IsProbabilityMeasure (π n)]
    (f : ℕ → U → Θ) (hS : ∀ᶠ n in atTop, ∀ᵐ u ∂π n, f n u ∈ S n) (b : ℝ≥0∞)
    (hb : ∀ c : ∀ n, D n,
      b ≤ liminf (fun n => ENNReal.ofReal (a n) * ∫⁻ u, r n (c n) (f n u) ∂π n) atTop) :
    b ≤ liminf (fun n => ENNReal.ofReal (a n) * valueOn (r n) (S n)) atTop := by
  simp_rw [valueOn_eq]
  refine (le_liminf_iff_sequences _ a b).mpr fun c =>
    (hb c).trans (liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault))
  filter_upwards [hS] with n hn
  rw [iSup_subtype]
  exact mul_le_mul' le_rfl (bayes_le_iSup (r n (c n)) hn)

end Minimax

/-- Probability mass on a local set makes the Bayes risk no larger than its local supremum. -/
theorem lintegral_le_local_iSup {Θ : Type*} [MeasurableSpace Θ] {π : Measure Θ}
    [IsProbabilityMeasure π] (r : Θ → ℝ≥0∞) {T : Set Θ} (hT : ∀ᵐ θ ∂π, θ ∈ T) :
    (∫⁻ θ, r θ ∂π) ≤ ⨆ θ : T, r θ.val := by
  rw [iSup_subtype]
  exact Minimax.bayes_le_iSup r (f := id) hT

end FormalDP
end
