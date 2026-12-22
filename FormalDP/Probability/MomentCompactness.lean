import FormalDP.Probability.WeakConvergence
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Probability / norm-square moment compactness

This file provides the finite-dimensional/proper-space compactness interface
for probability laws with a uniformly bounded squared norm.  The moment is
kept as an extended integral so that the tail and weak-limit statements retain
correct infinity semantics.
-/

noncomputable section

open MeasureTheory Filter Metric Set BoundedContinuousFunction
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace FormalDP

/-- Extended squared-norm moment of a probability law. -/
def probabilityMeasureNormSecondMoment
    {E : Type*} [Norm E] [MeasurableSpace E] (P : ProbabilityMeasure E) : ℝ≥0∞ :=
  ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ 2) ∂(P : Measure E)

/-- The squared-norm moment is lower semicontinuous under weak convergence. -/
theorem norm_secondMoment_le_liminf_of_weak_tendsto
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (ν : ℕ → ProbabilityMeasure E) (νlim : ProbabilityMeasure E)
    (hν : Tendsto ν atTop (𝓝 νlim)) :
    probabilityMeasureNormSecondMoment νlim ≤
      liminf (fun n => probabilityMeasureNormSecondMoment (ν n)) atTop := by
  have hopen : ∀ G : Set E, IsOpen G →
      (νlim : Measure E) G ≤
        liminf (fun n => (ν n : Measure E) G) atTop := by
    intro G hG
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := fun z : E => ‖z‖ ^ 2)
    (by fun_prop)
    (by intro z; positivity)
    hopen
  exact h

/-- A uniform squared-norm bound persists along any weakly convergent
subsequence. -/
theorem limit_norm_secondMoment_le_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E) (u : ℕ → ℕ) (μlim : ProbabilityMeasure E)
    (C : ℝ) (_hC : 0 ≤ C)
    (h2 : ∀ n, probabilityMeasureNormSecondMoment (μ n) ≤ ENNReal.ofReal C)
    (hconv : Tendsto (μ ∘ u) atTop (𝓝 μlim)) :
    probabilityMeasureNormSecondMoment μlim ≤ ENNReal.ofReal C := by
  exact (norm_secondMoment_le_liminf_of_weak_tendsto (μ ∘ u) μlim hconv).trans
    (liminf_le_of_frequently_le' (Filter.Frequently.of_forall (fun n => h2 (u n))))

/-- A uniformly bounded squared-norm moment makes a family of probability laws
on a proper normed space tight. -/
theorem norm_secondMoment_tight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [ProperSpace E] [SecondCountableTopology E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E) (C : ℝ)
    (h2 : ∀ n, probabilityMeasureNormSecondMoment (μ n) ≤ ENNReal.ofReal C) :
    IsTightMeasureSet {x : Measure E | ∃ n, (μ n : Measure E) = x} := by
  apply isTightMeasureSet_of_tendsto_measure_norm_gt
  let F : ℝ → ℝ≥0∞ := fun R =>
    ⨆ ν ∈ {x : Measure E | ∃ n, (μ n : Measure E) = x}, ν {x | R < ‖x‖}
  let G : ℝ → ℝ≥0∞ := fun R => ENNReal.ofReal (C / R ^ 2)
  have hFG : ∀ᶠ R : ℝ in atTop, F R ≤ G R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp [F, G]
    refine iSup_le fun ν => iSup_le fun hν => ?_
    rcases hν with ⟨n, rfl⟩
    let g : E → ℝ≥0∞ := fun x => ENNReal.ofReal (‖x‖ ^ 2)
    have hg : Measurable g := by fun_prop
    have hmark := mul_meas_ge_le_lintegral (μ := (μ n : Measure E)) hg
      (ENNReal.ofReal (R ^ 2))
    have hsubset : {x : E | R < ‖x‖} ⊆
        {x : E | ENNReal.ofReal (R ^ 2) ≤ g x} := by
      intro x hx
      have hsquare : R ^ 2 ≤ ‖x‖ ^ 2 :=
        (sq_le_sq₀ (le_of_lt hR) (norm_nonneg x)).2 hx.le
      exact ENNReal.ofReal_le_ofReal hsquare
    have hmul : ENNReal.ofReal (R ^ 2) * (μ n : Measure E)
        {x | R < ‖x‖} ≤ ENNReal.ofReal C := by
      calc
        ENNReal.ofReal (R ^ 2) * (μ n : Measure E) {x | R < ‖x‖} ≤
            ENNReal.ofReal (R ^ 2) * (μ n : Measure E)
              {x | ENNReal.ofReal (R ^ 2) ≤ g x} := by gcongr
        _ ≤ ∫⁻ x, g x ∂(μ n : Measure E) := hmark
        _ ≤ ENNReal.ofReal C := h2 n
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR)]
    apply (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
    simpa [mul_comm] using hmul
  have hG : Tendsto G atTop (𝓝 0) := by
    have hp : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    have hd : Tendsto (fun R : ℝ => C / R ^ 2) atTop (𝓝 0) := hp.const_div_atTop C
    simpa using ENNReal.tendsto_ofReal hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    (Eventually.of_forall (fun _ => bot_le)) hFG

/-- A uniformly bounded squared-norm moment gives a weakly convergent
subsequence whose limit obeys the same bound. -/
theorem probabilityMeasure_exists_subseq_tendsto_of_uniform_normSecondMoment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [ProperSpace E] [SecondCountableTopology E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E) (C : ℝ) (hC : 0 ≤ C)
    (h2 : ∀ n, probabilityMeasureNormSecondMoment (μ n) ≤ ENNReal.ofReal C) :
    ∃ (u : ℕ → ℕ) (μlim : ProbabilityMeasure E), StrictMono u ∧
      Tendsto (μ ∘ u) atTop (𝓝 μlim) ∧
      probabilityMeasureNormSecondMoment μlim ≤ ENNReal.ofReal C := by
  have htight := norm_secondMoment_tight μ C h2
  have hcompact : IsCompact (closure (Set.range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    have hset : {x : Measure E | ∃ ν ∈ Set.range μ, (ν : Measure E) = x} =
        {x : Measure E | ∃ n, (μ n : Measure E) = x} := by
      ext x
      constructor
      · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨μ n, ⟨n, rfl⟩, rfl⟩
    rw [hset]
    exact htight
  obtain ⟨μlim, hμlim, u, hu, hconv⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨u, μlim, hu, hconv, ?_⟩
  exact limit_norm_secondMoment_le_of_tendsto μ u μlim C hC h2 hconv

/-- ENNReal formulation of the uniform squared-norm compactness result. -/
theorem probabilityMeasure_exists_subseq_tendsto_of_uniform_normSecondMoment_ennreal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [ProperSpace E] [SecondCountableTopology E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h2 : ∀ n, probabilityMeasureNormSecondMoment (μ n) ≤ C) :
    ∃ (u : ℕ → ℕ) (μlim : ProbabilityMeasure E), StrictMono u ∧
      Tendsto (μ ∘ u) atTop (𝓝 μlim) ∧
      probabilityMeasureNormSecondMoment μlim ≤ C := by
  obtain ⟨u, μlim, hu, hconv, hlim⟩ :=
    probabilityMeasure_exists_subseq_tendsto_of_uniform_normSecondMoment μ C.toReal
      ENNReal.toReal_nonneg (fun n => by
        simpa [probabilityMeasureNormSecondMoment, ENNReal.ofReal_toReal hC] using h2 n)
  refine ⟨u, μlim, hu, hconv, ?_⟩
  simpa [probabilityMeasureNormSecondMoment, ENNReal.ofReal_toReal hC] using hlim

/-- A finite extended squared-norm moment bound is preserved under weak
convergence. -/
theorem probabilityMeasure_normSecondMoment_le_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E) (μlim : ProbabilityMeasure E)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h2 : ∀ n, probabilityMeasureNormSecondMoment (μ n) ≤ C)
    (hconv : Tendsto μ atTop (𝓝 μlim)) :
    probabilityMeasureNormSecondMoment μlim ≤ C := by
  have h2' : ∀ n, probabilityMeasureNormSecondMoment (μ n) ≤
      ENNReal.ofReal C.toReal := by
    intro n
    simpa [ENNReal.ofReal_toReal hC] using h2 n
  have hconv' : Tendsto (μ ∘ id) atTop (𝓝 μlim) := by
    simpa only [Function.comp_id] using hconv
  have h := limit_norm_secondMoment_le_of_tendsto μ id μlim C.toReal
    ENNReal.toReal_nonneg h2' hconv'
  simpa [ENNReal.ofReal_toReal hC] using h

end FormalDP
