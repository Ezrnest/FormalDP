import FormalDP.Probability.WeakConvergence
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compactness from a uniform real second moment

A uniformly bounded second moment gives tightness of a family of real-valued
probability laws.  Prokhorov compactness then supplies an extracted weakly
convergent subsequence, and lower semicontinuity preserves the same second-moment bound at the limit.
-/

noncomputable section

open MeasureTheory Filter Metric Set BoundedContinuousFunction
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace FormalDP

/-- The extended quadratic moment is lower semicontinuous under weak convergence. -/
theorem real_secondMoment_le_liminf_of_weak_tendsto
    (ν : ℕ → ProbabilityMeasure ℝ) (νlim : ProbabilityMeasure ℝ)
    (hν : Tendsto ν atTop (𝓝 νlim)) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂(νlim : Measure ℝ)) ≤
      liminf (fun n => ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂(ν n : Measure ℝ)) atTop := by
  have hopen : ∀ G : Set ℝ, IsOpen G →
      (νlim : Measure ℝ) G ≤
        liminf (fun n => (ν n : Measure ℝ) G) atTop := by
    intro G hG
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := fun z : ℝ => z ^ 2)
    (by fun_prop)
    (by intro z; positivity)
    hopen
  exact h

/-- A uniform quadratic bound persists along any weakly convergent subsequence. -/
theorem limit_secondMoment_le_of_tendsto
    (μ : ℕ → ProbabilityMeasure ℝ) (u : ℕ → ℕ) (μlim : ProbabilityMeasure ℝ)
    (C : ℝ) (_hC : 0 ≤ C)
    (h2 : ∀ n, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ n : Measure ℝ) ≤ ENNReal.ofReal C)
    (hconv : Tendsto (μ ∘ u) atTop (𝓝 μlim)) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μlim : Measure ℝ) ≤ ENNReal.ofReal C := by
  exact (real_secondMoment_le_liminf_of_weak_tendsto (μ ∘ u) μlim hconv).trans
    (liminf_le_of_frequently_le' (Filter.Frequently.of_forall (fun n => h2 (u n))))

/-- A uniform quadratic bound makes a family of real probability laws tight. -/
theorem secondMoment_tight
    (μ : ℕ → ProbabilityMeasure ℝ) (C : ℝ)
    (h2 : ∀ n, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ n : Measure ℝ) ≤ ENNReal.ofReal C) :
    IsTightMeasureSet {x : Measure ℝ | ∃ n, (μ n : Measure ℝ) = x} := by
  apply isTightMeasureSet_of_tendsto_measure_norm_gt
  let F : ℝ → ℝ≥0∞ := fun R =>
    ⨆ ν ∈ {x : Measure ℝ | ∃ n, (μ n : Measure ℝ) = x}, ν {x | R < ‖x‖}
  let G : ℝ → ℝ≥0∞ := fun R => ENNReal.ofReal (C / R ^ 2)
  have hFG : ∀ᶠ R : ℝ in atTop, F R ≤ G R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp [F, G]
    refine iSup_le fun ν => iSup_le fun hν => ?_
    rcases hν with ⟨n, rfl⟩
    let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ 2)
    have hg : Measurable g := by fun_prop
    have hmark := mul_meas_ge_le_lintegral (μ := (μ n : Measure ℝ)) hg
      (ENNReal.ofReal (R ^ 2))
    have hsubset : {x : ℝ | R < ‖x‖} ⊆ {x : ℝ | ENNReal.ofReal (R ^ 2) ≤ g x} := by
      intro x hx
      have hx' : R < |x| := by simpa [Real.norm_eq_abs] using hx
      have hsquare_abs : R ^ 2 ≤ |x| ^ 2 :=
        (sq_le_sq₀ (le_of_lt hR) (abs_nonneg x)).2 hx'.le
      have hsquare : R ^ 2 ≤ x ^ 2 := by simpa [sq_abs] using hsquare_abs
      exact ENNReal.ofReal_le_ofReal hsquare
    have hmul : ENNReal.ofReal (R ^ 2) * (μ n : Measure ℝ) {x | R < ‖x‖} ≤
        ENNReal.ofReal C := by
      calc
        ENNReal.ofReal (R ^ 2) * (μ n : Measure ℝ) {x | R < ‖x‖} ≤
            ENNReal.ofReal (R ^ 2) * (μ n : Measure ℝ)
              {x | ENNReal.ofReal (R ^ 2) ≤ g x} := by gcongr
        _ ≤ ∫⁻ x, g x ∂(μ n : Measure ℝ) := hmark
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

/-- A uniformly bounded real second moment gives a weakly convergent subsequence
of probability laws whose limit obeys the same bound. -/
theorem probabilityMeasure_exists_subseq_tendsto_of_uniform_secondMoment
    (μ : ℕ → ProbabilityMeasure ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h2 : ∀ n, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ n : Measure ℝ) ≤ ENNReal.ofReal C) :
    ∃ (u : ℕ → ℕ) (μlim : ProbabilityMeasure ℝ), StrictMono u ∧
      Tendsto (μ ∘ u) atTop (𝓝 μlim) ∧
      (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μlim : Measure ℝ)) ≤ ENNReal.ofReal C := by
  have htight := secondMoment_tight μ C h2
  have hcompact : IsCompact (closure (Set.range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    have hset : {x : Measure ℝ | ∃ ν ∈ Set.range μ, (ν : Measure ℝ) = x} =
        {x : Measure ℝ | ∃ n, (μ n : Measure ℝ) = x} := by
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
  exact limit_secondMoment_le_of_tendsto μ u μlim C hC h2 hconv

/-- ENNReal formulation of the uniform-second-moment compactness result. -/
theorem probabilityMeasure_exists_subseq_tendsto_of_uniform_secondMoment_ennreal
    (μ : ℕ → ProbabilityMeasure ℝ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h2 : ∀ n, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ n : Measure ℝ) ≤ C) :
    ∃ (u : ℕ → ℕ) (μlim : ProbabilityMeasure ℝ), StrictMono u ∧
      Tendsto (μ ∘ u) atTop (𝓝 μlim) ∧
      (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μlim : Measure ℝ)) ≤ C := by
  obtain ⟨u, μlim, hu, hconv, hlim⟩ :=
    probabilityMeasure_exists_subseq_tendsto_of_uniform_secondMoment μ C.toReal
      ENNReal.toReal_nonneg (fun n => by
        simpa [ENNReal.ofReal_toReal hC] using h2 n)
  refine ⟨u, μlim, hu, hconv, ?_⟩
  simpa [ENNReal.ofReal_toReal hC] using hlim

/-- A finite extended second-moment bound is preserved under weak convergence. -/
theorem probabilityMeasure_secondMoment_le_of_tendsto
    (μ : ℕ → ProbabilityMeasure ℝ) (μlim : ProbabilityMeasure ℝ)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h2 : ∀ n, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ n : Measure ℝ) ≤ C)
    (hconv : Tendsto μ atTop (𝓝 μlim)) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μlim : Measure ℝ) ≤ C := by
  have h := limit_secondMoment_le_of_tendsto μ id μlim C.toReal
    ENNReal.toReal_nonneg (by simpa only [ENNReal.ofReal_toReal hC] using h2) hconv
  simpa only [ENNReal.ofReal_toReal hC] using h

end FormalDP
