import FormalDP.Probability.MomentCompactness
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Common subsequences for countably many probability laws

This file records the countable diagonal compactness step that is useful when
one has a whole countable family of tangent inputs.  Each coordinate is only
assumed to be a tight sequence of probability laws; the weak limit laws are
constructed by the theorem rather than supplied as hypotheses.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FormalDP

/-- A countable family of tight probability-law sequences has one common
strictly increasing weakly convergent subsequence.  The limit is a family of
actual probability measures, one for every coordinate. -/
theorem probabilityMeasure_exists_common_subseq_tendsto_of_tight
    {E : Type*} [PseudoMetricSpace E] [T2Space E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (μ : ℕ → ℕ → ProbabilityMeasure E)
    (hμ : ∀ i, IsTightMeasureSet {x : Measure E | ∃ n, (μ i n : Measure E) = x}) :
    ∃ (u : ℕ → ℕ) (μlim : ℕ → ProbabilityMeasure E), StrictMono u ∧
      ∀ i, Tendsto ((μ i) ∘ u) atTop (𝓝 (μlim i)) := by
  let K : ℕ → Set (ProbabilityMeasure E) :=
    fun i => closure (Set.range (μ i))
  have hK : ∀ i, IsCompact (K i) := by
    intro i
    apply isCompact_closure_of_isTightMeasureSet
    simpa [K] using hμ i
  have hKprod : IsCompact (Set.univ.pi K) := isCompact_univ_pi hK
  let ν : ℕ → (∀ i, ProbabilityMeasure E) := fun n i => μ i n
  have hν : ∀ n, ν n ∈ Set.univ.pi K := by
    intro n i hi
    exact subset_closure ⟨n, rfl⟩
  obtain ⟨νlim, hνlim, u, hu, hconv⟩ := hKprod.tendsto_subseq hν
  refine ⟨u, νlim, hu, ?_⟩
  intro i
  have hi := (continuous_apply i).tendsto νlim |>.comp hconv
  simpa [ν, Function.comp_def] using hi

/-- A countable subfamily of an arbitrary index type can be handled directly,
without choosing an enumeration or assuming that the subfamily is nonempty.
The returned family is defined on all indices; convergence is asserted on the
selected countable subset. -/
theorem probabilityMeasure_exists_common_subseq_tendsto_of_tight_on_countable
    {I E : Type*} [PseudoMetricSpace E] [T2Space E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (μ : I → ℕ → ProbabilityMeasure E) (D : Set I) (hD : D.Countable)
    (hμ : ∀ i ∈ D,
      IsTightMeasureSet {x : Measure E | ∃ n, (μ i n : Measure E) = x}) :
    ∃ (u : ℕ → ℕ) (μlim : I → ProbabilityMeasure E), StrictMono u ∧
      ∀ i ∈ D, Tendsto ((μ i) ∘ u) atTop (𝓝 (μlim i)) := by
  letI : Countable D := hD
  let K : D → Set (ProbabilityMeasure E) :=
    fun i => closure (Set.range (fun n => μ i.1 n))
  have hK : ∀ i, IsCompact (K i) := by
    intro i
    apply isCompact_closure_of_isTightMeasureSet
    simpa [K] using hμ i.1 i.2
  have hKprod : IsCompact (Set.univ.pi K) := isCompact_univ_pi hK
  let ν : ℕ → (∀ i : D, ProbabilityMeasure E) :=
    fun n i => μ i.1 n
  have hν : ∀ n, ν n ∈ Set.univ.pi K := by
    intro n i hi
    exact subset_closure ⟨n, rfl⟩
  obtain ⟨νlim, hνlim, u, hu, hconv⟩ := hKprod.tendsto_subseq hν
  classical
  let μlim : I → ProbabilityMeasure E := fun i =>
    if hi : i ∈ D then νlim ⟨i, hi⟩ else μ i 0
  refine ⟨u, μlim, hu, ?_⟩
  intro i hi
  have hcoord := (continuous_apply (⟨i, hi⟩ : D)).tendsto νlim |>.comp hconv
  simpa [μlim, hi, ν, Function.comp_def] using hcoord

/-- If the output space itself is compact, every probability-law family is
tight.  This gives the common-subsequence result for a countable index type,
including an empty index type. -/
theorem probabilityMeasure_exists_common_subseq_tendsto_of_compactSpace
    {I E : Type*} [Countable I] [PseudoMetricSpace E] [T2Space E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompactSpace E]
    (μ : I → ℕ → ProbabilityMeasure E) :
    ∃ (u : ℕ → ℕ) (μlim : I → ProbabilityMeasure E), StrictMono u ∧
      ∀ i, Tendsto ((μ i) ∘ u) atTop (𝓝 (μlim i)) := by
  obtain ⟨u, μlim, hu, hconv⟩ :=
    probabilityMeasure_exists_common_subseq_tendsto_of_tight_on_countable μ
      (Set.univ : Set I) (Set.countable_univ) (by
        intro i hi
        exact IsTightMeasureSet.of_compactSpace)
  refine ⟨u, μlim, hu, ?_⟩
  intro i
  exact hconv i (by simp)

/-- Uniform norm-square moment bounds give the tightness hypotheses in the
common-subsequence theorem. -/
theorem probabilityMeasure_exists_common_subseq_tendsto_of_uniform_normSecondMoment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [ProperSpace E] [SecondCountableTopology E] [BorelSpace E]
    (μ : ℕ → ℕ → ProbabilityMeasure E) (C : ℝ) (_hC : 0 ≤ C)
    (h2 : ∀ i n, probabilityMeasureNormSecondMoment (μ i n) ≤ ENNReal.ofReal C) :
    ∃ (u : ℕ → ℕ) (μlim : ℕ → ProbabilityMeasure E), StrictMono u ∧
      ∀ i, Tendsto ((μ i) ∘ u) atTop (𝓝 (μlim i)) := by
  apply probabilityMeasure_exists_common_subseq_tendsto_of_tight μ
  intro i
  exact norm_secondMoment_tight (μ i) C (fun n => h2 i n)

end FormalDP
