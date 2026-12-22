import FormalDP.Statistics.Models.GridSignals
import FormalDP.Statistics.Models.RandomCurve

/-!
# Rare random deviations at common observation times

The mean is prescribed at every point. A small spatial L² norm compensates
for a large random coefficient. Outside a rare event all grid values
vanish, even for nonzero means. With positive fluctuation radius
we can preserve continuity and smoothness of the mean on every path.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open TrigonometricSystem Sobolev RandomCurve

namespace GridSignals

def shock (m : ℕ) (u : Box 1) :=
  (strip 0 m).indicator (fun _ => (m : ℝ) + 1) u - 1

theorem shock_measurable (m : ℕ) : Measurable (shock m) :=
  (measurable_const.indicator (strip_measurable _ _)).sub measurable_const

theorem shock_integrable (m : ℕ) : Integrable (shock m) (uniform 1) :=
  ((integrable_const _).indicator (strip_measurable _ _)).sub (integrable_const _)

theorem shock_centered (m : ℕ) : ∫ u, shock m u ∂uniform 1 = 0 := by
  unfold shock
  rw [integral_sub ((integrable_const _).indicator (strip_measurable _ _)) (integrable_const _),
    integral_indicator (strip_measurable _ _),setIntegral_const,integral_const,
    Measure.real,strip_volume,ENNReal.toReal_ofReal (by positivity),probReal_univ,
    smul_eq_mul,one_smul,inv_mul_cancel₀ (by positivity),sub_self]

theorem shock_bound (m : ℕ) (u : Box 1) : |shock m u| ≤ (m : ℝ) + 1 := by
  by_cases hu : u ∈ strip 0 m
  · simp [shock,hu]
  · simp [shock,hu]

theorem shock_eventually (u : Box 1) : ∀ᶠ m in atTop, shock m u = -1 := by
  filter_upwards [strip_eventually 0 u] with m hm
  simp [shock,hm]

def perturb (f b : Signal) (a : ℝ) : Signal :=
  ⟨fun x => f.eval x + a * b.eval x, f.measurable.add (measurable_const.mul b.measurable),
    f.memLp.add (b.memLp.const_mul a)⟩

theorem perturb_diff (f b : Signal) (a : ℝ) :
    (perturb f b a).toLp - f.toLp = a • b.toLp := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (perturb f b a).toLp f.toLp,
    (perturb f b a).memLp.coeFn_toLp, f.memLp.coeFn_toLp,
    Lp.coeFn_smul a b.toLp,b.memLp.coeFn_toLp] with x hx h1 h2 h3 h4
  change (perturb f b a).toLp x = _ at h1
  change f.toLp x = _ at h2
  change b.toLp x = _ at h4
  rw [hx,h3,Pi.sub_apply,Pi.smul_apply,h1,h2,h4,smul_eq_mul]
  exact add_sub_cancel_left _ _

theorem Smooth.perturb {f b : Signal} (hf : Smooth f) (hb : Smooth b) (a : ℝ) :
    Smooth (GridSignals.perturb f b a) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hg⟩ := hb
  refine ⟨fun x => F x + a * G x,hF.add (contDiff_const.mul hG),fun x => ?_⟩
  simp only [GridSignals.perturb,he,hg]

/-- These paths have the prescribed mean in the pointwise sense,
including at every public observation time. -/
def variation (f b : Signal) (c : ℝ) (m : ℕ) : RandomCurve (uniform 1) where
  Ω := Box 1
  law := uniform 1
  path u := perturb f b (c * shock m u)
  joint := (f.measurable.comp measurable_snd).add
    ((measurable_const.mul ((shock_measurable m).comp measurable_fst)).mul
      (b.measurable.comp measurable_snd))
  mean := f
  integrable x := (integrable_const _).add
    (((shock_integrable m).const_mul c).mul_const (b.eval x))
  mean_eq x := by
    change (∫ u, f.eval x + c * shock m u * b.eval x ∂uniform 1) = _
    rw [integral_add (integrable_const _)
      (((shock_integrable m).const_mul c).mul_const (b.eval x)),
      integral_const,probReal_univ,one_smul,integral_mul_const,integral_const_mul,
      shock_centered,mul_zero,zero_mul,add_zero]

theorem variation_mem {f b : Signal} {S : Set Signal} {B c : ℝ} (m : ℕ) (hf : f ∈ S)
    (hb : |c| * (m + 1 : ℝ) * ‖b.toLp‖ ≤ B) :
    variation f b c m ∈ admissible S B := by
  refine ⟨hf,Eventually.of_forall fun u => ?_⟩
  change ‖(perturb f b _).toLp - f.toLp‖ ≤ B
  rw [perturb_diff,norm_smul,Real.norm_eq_abs,abs_mul]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shock_bound m u) (abs_nonneg _)) (norm_nonneg _)) hb

def SmoothPaths (P : RandomCurve (uniform 1)) := ∀ u, Smooth (P.path u)
def ContinuousPaths (P : RandomCurve (uniform 1)) := ∀ u, Continuous (P.path u).eval

theorem smooth_flat (c : ℝ) : Smooth (flat 1 c) :=
  ⟨fun _ => c,contDiff_const,by simp [flat_eval]⟩

def shift (b : Signal) (c a : ℝ) : Signal := perturb (flat 1 c) b a

theorem shift_diff (b : Signal) (c a : ℝ) :
    (shift b c a).toLp - (flat 1 c).toLp = a • b.toLp := perturb_diff _ _ _

theorem Smooth.shift {b : Signal} (hb : Smooth b) (c a : ℝ) :
    Smooth (GridSignals.shift b c a) := (smooth_flat c).perturb hb a

def curve (b : Signal) (c : ℝ) (m : ℕ) := variation (flat 1 c) b c m

theorem curve_mem {b : Signal} {S : Set Signal} {B c : ℝ} (m : ℕ) (hc : flat 1 c ∈ S)
    (hb : |c| * (m + 1 : ℝ) * ‖b.toLp‖ ≤ B) :
    curve b c m ∈ admissible S B := variation_mem m hc hb

theorem curve_smooth {b : Signal} (hb : Smooth b) (c : ℝ) (m : ℕ) :
    SmoothPaths (curve b c m) := fun _ => hb.shift _ _

variable {k : ℕ} (t : Fin k → Box 1)

/-- For each fixed mean there are admissible laws under which the
measurements converge by eventual equality to pure measurement noise. -/
theorem noise_limit {S : Set Signal} {B : ℝ} (hB : 0 ≤ B) {f : Signal} (hf : f ∈ S) :
    ∃ b : ℕ → Signal,
      (∀ m, variation f (b m) 1 m ∈ admissible S B ∧
        (0 < B → (Continuous f.eval → ContinuousPaths (variation f (b m) 1 m)) ∧
          (Smooth f → SmoothPaths (variation f (b m) 1 m)))) ∧
      ∀ z : Box 1 × Dataset (E 1) k, ∀ᶠ m in atTop,
        (variation f (b m) 1 m).gridRead t z = z.2 := by
  choose b hb hn hs using fun m : ℕ => exists_mask t f (C := m+1) hB
  refine ⟨b,fun m => ⟨variation_mem m hf (by simpa using hn m),fun hp => ?_⟩,fun z => ?_⟩
  · exact ⟨fun hc _ => hc.add (continuous_const.mul ((hs m hp).1 hc)),
      fun hf _ => hf.perturb ((hs m hp).2 hf) _⟩
  · filter_upwards [shock_eventually z.1] with m hm
    funext j
    simp [gridRead,variation,perturb,hm,hb,FeatureRegression.response]

theorem curve_grid {b : Signal} (hb : ∀ j, b.eval (t j) = 1) (c : ℝ) {m : ℕ}
    (u : Box 1) (hu : shock m u = -1) (j : Fin k) :
    ((curve b c m).path u).eval (t j) = 0 := by
  simp [curve,variation,perturb,flat_eval,hu,hb]

/-- The same spatial function and the same curve-level seed work for
both alternatives. The readouts also use identical measurement noise. -/
theorem curve_read {b : ℕ → Signal} (hb : ∀ m j, (b m).eval (t j) = 1)
    (c : ℝ) (z : Box 1 × Dataset (E 1) k) :
    ∀ᶠ m in atTop, (curve (b m) c m).gridRead t z = (curve (b m) (-c) m).gridRead t z := by
  filter_upwards [shock_eventually z.1] with m hm
  funext j
  simp only [gridRead,curve_grid t (hb m) c z.1 hm,curve_grid t (hb m) (-c) z.1 hm]

/-- The order of quantifiers is important. The grid is fixed first.
We then choose two sequences of admissible distributions, independently
of the number of curves and of the estimator. -/
theorem alternatives {S : Set Signal} {R B : ℝ} (hB : 0 ≤ B)
    (h₁ : flat 1 R ∈ S) (h₂ : flat 1 (-R) ∈ S) :
    ∃ b : ℕ → Signal,
      (∀ m, curve (b m) R m ∈ admissible S B ∧ curve (b m) (-R) m ∈ admissible S B ∧
        (0 < B → SmoothPaths (curve (b m) R m) ∧ SmoothPaths (curve (b m) (-R) m))) ∧
      ∀ z : Box 1 × Dataset (E 1) k, ∀ᶠ m in atTop,
        (curve (b m) R m).gridRead t z = (curve (b m) (-R) m).gridRead t z := by
  choose b hb hn hs using fun m : ℕ => exists_scaled_peak t hB
    (show 0 ≤ |R| * (m + 1 : ℝ) by positivity)
  refine ⟨b,fun m => ⟨curve_mem m h₁ (hn m),curve_mem m h₂ ?_,
    fun hp => ⟨curve_smooth (hs m hp) _ _,curve_smooth (hs m hp) _ _⟩⟩,
    curve_read t hb R⟩
  rw [abs_neg]
  exact hn m

end GridSignals
end FormalDP
end
