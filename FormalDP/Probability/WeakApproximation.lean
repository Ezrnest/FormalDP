import FormalDP.Probability.WeakConvergence

/-!
# Probability / WeakApproximation

A double approximation bridge: a sequence of laws is weakly approximated by
an eventually TV-close row, while the row limits themselves converge.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace FormalDP

/--
A sequence of probability laws inherits a weak limit from a two-index family.
For each fixed `j`, `Q j n` converges weakly to `ν j`; the laws `ν j` converge
weakly to `ν`; and the `n`-th law `P n` is eventually within `ε j` in event
(total variation) of the `j`-th row.  The errors are nonnegative and vanish
as `j` tends to infinity.
-/
theorem probabilityMeasure_tendsto_of_double_weak_approximation
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P : ℕ → ProbabilityMeasure Z)
    (Q : ℕ → ℕ → ProbabilityMeasure Z)
    (ν : ℕ → ProbabilityMeasure Z) (νlim : ProbabilityMeasure Z)
    (ε : ℕ → ℝ)
    (hε_nonneg : ∀ j, 0 ≤ ε j)
    (hε : Tendsto ε atTop (𝓝 0))
    (hν : Tendsto ν atTop (𝓝 νlim))
    (hQ : ∀ j, Tendsto (Q j) atTop (𝓝 (ν j)))
    (hTV : ∀ j, ∀ᶠ n in atTop,
      probabilityTV (P n : Measure Z) (Q j n : Measure Z) ≤ ENNReal.ofReal (ε j)) :
    Tendsto P atTop (𝓝 νlim) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hνf : Tendsto
      (fun j => ∫ x, f x ∂(ν j : Measure Z)) atTop
      (𝓝 (∫ x, f x ∂(νlim : Measure Z))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f
  have hQf (j : ℕ) : Tendsto
      (fun n => ∫ x, f x ∂(Q j n : Measure Z)) atTop
      (𝓝 (∫ x, f x ∂(ν j : Measure Z))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hQ j) f
  have hνerr : Tendsto
      (fun j => |(∫ x, f x ∂(ν j : Measure Z)) -
        ∫ x, f x ∂(νlim : Measure Z)|) atTop (𝓝 0) := by
    simpa using ((hνf.sub_const (∫ x, f x ∂(νlim : Measure Z))).abs)
  have hscaled : Tendsto (fun j => (2 * ‖f‖) * ε j) atTop (𝓝 0) := by
    simpa using hε.const_mul (2 * ‖f‖)
  have hTVabs (j n : ℕ) :
      |(∫ x, f x ∂(P n : Measure Z)) - ∫ x, f x ∂(Q j n : Measure Z)| ≤
        (2 * ‖f‖) * (probabilityTV (P n : Measure Z) (Q j n : Measure Z)).toReal := by
    have hbounds (x : Z) : -‖f‖ ≤ f x ∧ f x ≤ ‖f‖ :=
      abs_le.mp (f.norm_coe_le_norm x)
    have h1 := integral_sub_le_probabilityTV_of_bounds (P n : Measure Z)
      (Q j n : Measure Z) f f.continuous.measurable (-‖f‖) ‖f‖
      (fun x => (hbounds x).1) (fun x => (hbounds x).2)
    have h2 := integral_sub_le_probabilityTV_of_bounds (Q j n : Measure Z)
      (P n : Measure Z) f f.continuous.measurable (-‖f‖) ‖f‖
      (fun x => (hbounds x).1) (fun x => (hbounds x).2)
    rw [probabilityTV_symm] at h2
    rw [abs_le]
    constructor <;> linarith
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨j, hjscaled, hjν⟩ :=
    (hscaled.eventually (gt_mem_nhds hδ3)).and
      (hνerr.eventually (gt_mem_nhds hδ3)) |>.exists
  have hQj : ∀ᶠ n in atTop,
      |(∫ x, f x ∂(Q j n : Measure Z)) - ∫ x, f x ∂(ν j : Measure Z)| < δ / 3 := by
    have hQerr : Tendsto
        (fun n => |(∫ x, f x ∂(Q j n : Measure Z)) -
          ∫ x, f x ∂(ν j : Measure Z)|) atTop (𝓝 0) := by
      simpa using ((hQf j).sub_const (∫ x, f x ∂(ν j : Measure Z))).abs
    exact hQerr.eventually (gt_mem_nhds hδ3)
  have hTVj : ∀ᶠ n in atTop,
      |(∫ x, f x ∂(P n : Measure Z)) - ∫ x, f x ∂(Q j n : Measure Z)| < δ / 3 := by
    filter_upwards [hTV j] with n hn
    have htop : probabilityTV (P n : Measure Z) (Q j n : Measure Z) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (probabilityTV_le_one (P n : Measure Z) (Q j n : Measure Z))
    have htoReal :
        (probabilityTV (P n : Measure Z) (Q j n : Measure Z)).toReal ≤ ε j := by
      calc
        (probabilityTV (P n : Measure Z) (Q j n : Measure Z)).toReal ≤
            (ENNReal.ofReal (ε j)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
        _ = ε j := ENNReal.toReal_ofReal (hε_nonneg j)
    have hbound := hTVabs j n
    have hscaled' :
        (2 * ‖f‖) * (probabilityTV (P n : Measure Z) (Q j n : Measure Z)).toReal ≤
          (2 * ‖f‖) * ε j :=
      mul_le_mul_of_nonneg_left htoReal (by positivity)
    have htotal :
        |(∫ x, f x ∂(P n : Measure Z)) - ∫ x, f x ∂(Q j n : Measure Z)| ≤
          (2 * ‖f‖) * ε j := hbound.trans hscaled'
    linarith
  filter_upwards [hQj, hTVj] with n hnQ hnTV
  change |(∫ x, f x ∂(P n : Measure Z)) - ∫ x, f x ∂(νlim : Measure Z)| < δ
  have h1 := abs_sub_le
    (∫ x, f x ∂(P n : Measure Z))
    (∫ x, f x ∂(Q j n : Measure Z))
    (∫ x, f x ∂(νlim : Measure Z))
  have h2 := abs_sub_le
    (∫ x, f x ∂(Q j n : Measure Z))
    (∫ x, f x ∂(ν j : Measure Z))
    (∫ x, f x ∂(νlim : Measure Z))
  linarith

end FormalDP

namespace FormalDP

/--
The double approximation bridge with limsup TV control.  A fixed positive
slack `1 / (j + 1)` converts each limsup bound into an eventual bound, while
the slack itself vanishes in the outer approximation index.
-/
theorem probabilityMeasure_tendsto_of_double_weak_approximation_of_limsup
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P : ℕ → ProbabilityMeasure Z)
    (Q : ℕ → ℕ → ProbabilityMeasure Z)
    (ν : ℕ → ProbabilityMeasure Z) (νlim : ProbabilityMeasure Z)
    (ε : ℕ → ℝ)
    (hε_nonneg : ∀ j, 0 ≤ ε j)
    (hε : Tendsto ε atTop (𝓝 0))
    (hν : Tendsto ν atTop (𝓝 νlim))
    (hQ : ∀ j, Tendsto (Q j) atTop (𝓝 (ν j)))
    (hTV : ∀ j, limsup
      (fun n => probabilityTV (P n : Measure Z) (Q j n : Measure Z)) atTop
        ≤ ENNReal.ofReal (ε j)) :
    Tendsto P atTop (𝓝 νlim) := by
  let ε' : ℕ → ℝ := fun j => ε j + 1 / ((j : ℝ) + 1)
  have hslack : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hε'_nonneg : ∀ j, 0 ≤ ε' j := by
    intro j
    dsimp [ε']
    exact add_nonneg (hε_nonneg j) (by positivity)
  have hε' : Tendsto ε' atTop (𝓝 0) := by
    simpa [ε'] using hε.add hslack
  have hTV' : ∀ j, ∀ᶠ n in atTop,
      probabilityTV (P n : Measure Z) (Q j n : Measure Z) ≤ ENNReal.ofReal (ε' j) := by
    intro j
    have hslack_pos : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hpos : 0 < ε' j := by
      dsimp [ε']
      linarith [hε_nonneg j]
    have hlt : ENNReal.ofReal (ε j) < ENNReal.ofReal (ε' j) := by
      apply (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
      dsimp [ε']
      linarith
    exact (eventually_lt_of_limsup_lt ((hTV j).trans_lt hlt)).mono
      (fun _ h => h.le)
  exact probabilityMeasure_tendsto_of_double_weak_approximation
    P Q ν νlim ε' hε'_nonneg hε' hν hQ hTV'

/-- A TV-Lipschitz family of finite-sample laws that converges on a dense set
extends its weak convergence to every input. -/
theorem probabilityMeasure_tendsto_of_dense_weak_fiber_extension
    {X Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {D : Set X} (hD : Dense D)
    (law_n : X → ℕ → ProbabilityMeasure Z)
    (L : X → ProbabilityMeasure Z) (hL : Continuous L)
    (hweak : ∀ x, x ∈ D → Tendsto (law_n x) atTop (𝓝 (L x)))
    (C : ℝ) (hC : 0 ≤ C)
    (hTV : ∀ x y, limsup
      (fun n => probabilityTV (law_n x n : Measure Z)
        (law_n y n : Measure Z)) atTop ≤ ENNReal.ofReal (C * dist x y)) :
    ∀ x, Tendsto (law_n x) atTop (𝓝 (L x)) := by
  intro x
  obtain ⟨u, hu⟩ : ∃ u : ℕ → D,
      Tendsto (fun j => (u j : X)) atTop (𝓝 x) := by
    let r : ℕ → ℝ := fun j => ((j + 1 : ℕ) : ℝ)⁻¹
    have hrpos (j : ℕ) : 0 < r j := by
      dsimp [r]
      positivity
    choose u hu hdist using fun j => hD.exists_dist_lt x (hrpos j)
    refine ⟨fun j => ⟨u j, hu j⟩, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hr : Tendsto r atTop (𝓝 0) := by
      simpa only [r, Function.comp_def] using
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
    apply squeeze_zero' (Eventually.of_forall (fun j => dist_nonneg))
      (Eventually.of_forall (fun j => ?_)) hr
    simpa only [dist_comm] using (hdist j).le
  let ε : ℕ → ℝ := fun j =>
    C * dist (u j : X) x + 1 / ((j : ℝ) + 1)
  have hε_nonneg : ∀ j, 0 ≤ ε j := by
    intro j
    dsimp [ε]
    exact add_nonneg (mul_nonneg hC dist_nonneg) (by positivity)
  have hdist : Tendsto (fun j => dist (u j : X) x) atTop (𝓝 0) := by
    simpa using hu.dist (tendsto_const_nhds (x := x))
  have hslack : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (hdist.const_mul C).add hslack
  have hν : Tendsto (fun j => L (u j)) atTop (𝓝 (L x)) :=
    hL.continuousAt.tendsto.comp hu
  have hQ : ∀ j, Tendsto (fun n => law_n (u j) n) atTop (𝓝 (L (u j))) := by
    intro j
    exact hweak (u j) (u j).property
  have hTV' : ∀ j, limsup
      (fun n => probabilityTV (law_n x n : Measure Z)
        (law_n (u j) n : Measure Z)) atTop ≤ ENNReal.ofReal (ε j) := by
    intro j
    have hslack_pos : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hbound : C * dist x (u j) ≤ ε j := by
      dsimp [ε]
      rw [dist_comm]
      linarith
    exact (hTV x (u j)).trans (ENNReal.ofReal_le_ofReal hbound)
  exact probabilityMeasure_tendsto_of_double_weak_approximation_of_limsup
    (P := law_n x) (Q := fun j n => law_n (u j) n)
    (ν := fun j => L (u j)) (νlim := L x) ε
    hε_nonneg hε hν hQ hTV'

end FormalDP
