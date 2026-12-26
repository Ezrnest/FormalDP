import FormalDP.Privacy.KernelZCDP
import FormalDP.Privacy.GroupPrivacy
import FormalDP.Privacy.RenyiComposition
import FormalDP.Privacy.PureToZCDP
import FormalDP.Privacy.RenyiTesting

/-!
# Random completion and conversions for relation privacy

All inequalities use ordered pairs. Symmetry is needed for converting a
one-sided pure event bound to a two-sided likelihood-ratio bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace FormalDP

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {ρ ε δ : ℝ}
    {K : Kernel X Y} {R : X → X → Prop}

variable [IsMarkovKernel K]

/-- The auxiliary input is drawn independently of the data. -/
theorem IsZCDPKernel.average {L : Kernel (X × W) Y} [IsMarkovKernel L]
    (h : ∀ w : W, IsZCDPKernel (L.comap (fun x => (x,w)) (by fun_prop)) R ρ)
    (ν : Measure W) [IsProbabilityMeasure ν] : IsZCDPKernel (averagedKernel L ν) R ρ := by
  intro x y hxy a
  rw [averagedKernel_apply, averagedKernel_apply]
  exact renyiDivergence_mixture_le a ν _ _ _ (fun w => h w x y hxy a)

/-- Complete an input with independent randomness before applying a private kernel.
Coincident completed inputs are allowed even for an irreflexive relation. -/
theorem IsZCDPKernel.complete (h : IsZCDPKernel K R ρ) (hρ : 0 ≤ ρ)
    {S : Z → Z → Prop} (f : Z × W → X) (hf : Measurable f)
    (ν : Measure W) [IsProbabilityMeasure ν]
    (hs : ∀ u v, S u v → ∀ w, f (u,w) = f (v,w) ∨ R (f (u,w)) (f (v,w))) :
    IsZCDPKernel (averagedKernel (K.comap f hf) ν) S ρ := by
  apply IsZCDPKernel.average
  intro w
  exact h.comap_of_eq_or hρ (fun u => f (u, w)) (by fun_prop) (fun u v huv => hs u v huv w)

theorem averagedKernel_comap_law (f : Z × W → X) (hf : Measurable f)
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν] :
    μ.bind (averagedKernel (K.comap f hf) ν) = ((μ.prod ν).map f).bind K := by
  rw [averagedKernel_measure_comp, Measure.bind_map hf.aemeasurable K.aemeasurable]
  rfl

theorem IsZCDPKernel.zero_eq (h : IsZCDPKernel K R 0) {x y : X} (hxy : R x y) :
    K x = K y :=
  measure_eq_of_renyi_two_le_zero _ _ (by simpa using h x y hxy renyiOrderTwo)

theorem IsApproxDPKernel.toZCDP_of_zero_defect (h : IsApproxDPKernel K R ε 0)
    (hε : 0 ≤ ε) (hs : ∀ x y, R x y → R y x) : IsZCDPKernel K R (ε^2 / 2) :=
  fun x y hxy => h.renyi_le_of_zero_defect hε hxy (hs x y hxy)

/-- If the event has probability exceeding δ, optimize at the square root
of its negative log probability. The resulting multiplicative estimate
is valid at probability one and at ρ = 0. -/
theorem zcdp_event_ratio {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hρ : 0 ≤ ρ) (h : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hδ : 0 < δ) {S : Set Y} (hs : ENNReal.ofReal δ < P S) :
    P S ≤ ENNReal.ofReal (exp (ρ + 2 * √(ρ * log (1 / δ)))) * Q S := by
  have hd := (ENNReal.ofReal_lt_iff_lt_toReal hδ.le (measure_ne_top P S)).mp hs
  have hp := hδ.trans hd
  have h₁ : (P S).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := S))
  let b := √(-log (P S).toReal)
  have he : ENNReal.ofReal (exp (-b^2)) = P S := by
    rw [show b^2 = -log (P S).toReal from Real.sq_sqrt
      (neg_nonneg.mpr (Real.log_nonpos hp.le h₁)), neg_neg, Real.exp_log hp,
      ENNReal.ofReal_toReal (measure_ne_top P S)]
  have hb : b ≤ √(log (1 / δ)) := by
    rw [one_div, Real.log_inv]
    exact Real.sqrt_le_sqrt (neg_le_neg (Real.log_le_log hδ hd.le))
  have hq := zcdp_event_lower hρ h (show 0 ≤ b from Real.sqrt_nonneg _) he.le
  refine he.symm.le.trans (le_trans ?_ (mul_le_mul_right hq _))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp, Real.sqrt_mul hρ]
  nlinarith [Real.sq_sqrt hρ, mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg ρ)]

theorem IsZCDPKernel.toApproxDP (h : IsZCDPKernel K R ρ) (hρ : 0 ≤ ρ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    IsApproxDPKernel K R (ρ + 2 * √(ρ * log (1 / δ))) δ := by
  intro x y hxy s _
  rcases le_or_gt (K x s) (ENNReal.ofReal δ) with hs | hs
  · exact le_add_left hs
  · exact le_add_right (zcdp_event_ratio hρ (h x y hxy) hδ.1 hs)

theorem IsZCDP.toApproxDP {n : ℕ} {M : Mechanism X Y n} (h : IsZCDP M ρ) (hρ : 0 ≤ ρ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    IsApproxDP M (ρ + 2 * √(ρ * log (1 / δ))) δ :=
  ((isZCDPKernel_iff M).mpr h).toApproxDP hρ hδ

end FormalDP
end
