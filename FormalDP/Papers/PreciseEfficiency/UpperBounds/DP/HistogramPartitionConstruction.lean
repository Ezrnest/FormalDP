import FormalDP.Statistics.Experiments.FinitePartition
import FormalDP.PrivateStatistics.HistogramZeroMass
import FormalDP.Statistics.Models.Categorical.Model

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramPartitionConstruction

The finite partitions used by the histogram construction are selected here from
the model itself, instead of being supplied by the caller.  This is the partition
step of `lem:ambient-kernel-implementation`.

For the manuscript's `L¹`-C¹ density-score model and an interior center, every
positive accuracy admits a dimension `d`, a measurable partition
`f : X → Option (Fin d)` with positive mass in every cell, an interior
categorical parameter `q` whose law is exactly the pushforward of the center
model along `f`, and a center partition residual below the accuracy.  The
shrinking-window version controls the same residual uniformly on every window
whose parameter radius tends to zero.

The manuscript works with one sequence of such partitions, fixed before the
budget sequence and the radius schedule, whose residuals `a_m` tend to zero; the
sequence form is recorded below, together with the dimension sequence `d_m` that
the slow diagonal has to control.  Only the model, the center, and the accuracy
occur in the selection, so the partition does not depend on the release, on the
budget sequence, or on any near-optimal profile kernel — the manuscript's
requirement that the histogram and radii "may be selected independently of `K`".

Differences from the manuscript proof, recorded rather than silently dropped:

* the manuscript takes an *increasing* family of finite sigma-fields.  Nesting is
  not formalized here; it is used there only to obtain `a_m → 0`, which is
  assumed as a conclusion below.  The refinement monotonicity needed by the
  transition regime is a separate obligation.
* the residual here is the center `L¹` conditional-score error, matching
  `a_m = E_{θ₀}‖E_{θ₀}(s₀ ∣ F_m) − s₀‖₂`; the manuscript's bias bound
  `eq:ambient-histogram-bias` still has to combine it with the `L¹`-Fréchet
  remainder modulus on the moving window, and the manuscript window radius is
  `C₀R_n/τ_n` rather than an arbitrary `r_n`.

The constructions below are existence statements about the model.  They do not
identify a matching lower bound, do not select the sample-size schedule, and do
not claim the projective efficiency constant.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}

namespace C1DensityScoreModel

/-- The center model law of an `L¹`-C¹ density-score model, abbreviated for
readability.  It is the actual probability law carrying the center density. -/
abbrev centerLaw (M : C1DensityScoreModel μ U) (θ₀ : U) : Measure X :=
  μ.withDensity fun x => M.density θ₀.val x

/-- The model's finite partition is selected by the model itself.

For every positive accuracy at the center there are a dimension `d`, a measurable
partition `f : X → Option (Fin d)` whose every cell has positive center mass, an
interior categorical parameter `q` with `(centerLaw M θ₀).map f = categoricalLaw q`,
and a center partition residual below the accuracy.

The construction uses `M`, `θ₀`, and the accuracy only, so it is available before
any release, budget, or candidate kernel is chosen. -/
theorem exists_option_positive_partition_categorical_of_center
    (M : C1DensityScoreModel μ U) (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (f : X → Option (Fin d)) (hf : Measurable f),
      (∀ c, M.centerLaw θ₀ (f ⁻¹' {c}) ≠ 0) ∧
      (∃ q : CategoricalParameter d, (M.centerLaw θ₀).map f = categoricalLaw q) ∧
      M.partitionResidual (fun c => f ⁻¹' {c})
        (fun c => hf (measurableSet_singleton c)) θ₀ < ε := by
  classical
  haveI : IsProbabilityMeasure (M.centerLaw θ₀) := M.probability θ₀
  have hs : Integrable (M.score θ₀).toFun (M.centerLaw θ₀) :=
    (M.score θ₀).memLp.integrable (by norm_num)
  obtain ⟨d, f, hf, hpos, hres⟩ :=
    exists_option_positive_partition_L1 (P := M.centerLaw θ₀) (M.score θ₀).toFun hs hε
  refine ⟨d, f, hf, hpos, ?_, ?_⟩
  · exact exists_option_categoricalParameter_map_eq (P := M.centerLaw θ₀) f hf hpos
  · rw [M.partitionResidual_eq_conditional (μ := μ) f hf θ₀ hpos]
    exact hres

/-- The same partition controls the partition residual uniformly on every window
whose parameter radius tends to zero.

This is the window-uniform residual estimate used by the attainment step: the
residual is a single continuous function of the parameter, so one choice of
partition serves a whole shrinking window rather than one parameter at a time. -/
theorem exists_option_positive_partition_categorical_of_center_uniform
    (M : C1DensityScoreModel μ U) (θ₀ : U) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    ∃ (d : ℕ) (f : X → Option (Fin d)) (hf : Measurable f),
      (∀ c, M.centerLaw θ₀ (f ⁻¹' {c}) ≠ 0) ∧
      (∃ q : CategoricalParameter d, (M.centerLaw θ₀).map f = categoricalLaw q) ∧
      ∀ᶠ n in atTop, ∀ θ : U, dist θ θ₀ ≤ r n →
        M.partitionResidual (fun c => f ⁻¹' {c})
          (fun c => hf (measurableSet_singleton c)) θ < ε := by
  obtain ⟨d, f, hf, hpos, hq, hres⟩ :=
    M.exists_option_positive_partition_categorical_of_center θ₀ hε
  exact ⟨d, f, hf, hpos, hq,
    M.partitionResidual_uniform_shrinking (fun c => f ⁻¹' {c})
      (fun c => hf (measurableSet_singleton c)) θ₀ hpos hres r hr⟩

/-- The partition family of `lem:ambient-kernel-implementation`: one sequence of
positive-mass finite partitions, selected from the model before any budget,
release, or candidate kernel is fixed, whose center conditional-score residuals
(`a_m` in the manuscript) tend to zero.

Keeping the whole sequence — rather than one partition per accuracy — is what the
slow diagonal `eq:ambient-slow-diagonal` needs: it must choose `m = m_n` against
the dimension sequence `d_m` in `R_n²√(d_{m_n} n γ_n²) → 0`, and every `d_m` is
finite by construction. -/
theorem exists_positive_partition_categorical_sequence_of_center
    (M : C1DensityScoreModel μ U) (θ₀ : U) :
    ∃ (d : ℕ → ℕ) (f : ∀ m, X → Option (Fin (d m))) (hf : ∀ m, Measurable (f m)),
      (∀ m c, M.centerLaw θ₀ (f m ⁻¹' {c}) ≠ 0) ∧
      (∀ m, ∃ q : CategoricalParameter (d m),
        (M.centerLaw θ₀).map (f m) = categoricalLaw q) ∧
      Tendsto (fun m => M.partitionResidual (fun c => f m ⁻¹' {c})
        (fun c => hf m (measurableSet_singleton c)) θ₀) atTop (𝓝 0) := by
  classical
  choose d f hf hpos hq hres using fun m : ℕ =>
    M.exists_option_positive_partition_categorical_of_center θ₀
      (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  refine ⟨d, f, hf, hpos, hq, ?_⟩
  refine squeeze_zero (fun m => ?_) (fun m => (hres m).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [partitionResidual]
  exact Finset.sum_nonneg (fun c _ => norm_nonneg _)

/-- The constructed partition already has positive mass in every cell, so no
null-cell merging has to be performed before the categorical release is applied:
the categorical law is the exact pushforward of the center model along the
partition itself. -/
theorem exists_option_positive_partition_categorical_of_center_no_merge
    (M : C1DensityScoreModel μ U) (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (f : X → Option (Fin d)) (hf : Measurable f)
      (q : CategoricalParameter d) (c₀ : Option (Fin d)),
      (∀ c, M.centerLaw θ₀ (f ⁻¹' {c}) ≠ 0) ∧
      (M.centerLaw θ₀).map f = categoricalLaw q ∧
      (M.centerLaw θ₀) (f ⁻¹' {c₀}) ≠ 0 ∧
      (∀ c ∈ Set.range (mergeNullCells (P := M.centerLaw θ₀) f c₀),
        M.centerLaw θ₀ (mergeNullCells (P := M.centerLaw θ₀) f c₀ ⁻¹' {c}) ≠ 0) ∧
      M.partitionResidual (fun c => f ⁻¹' {c})
        (fun c => hf (measurableSet_singleton c)) θ₀ < ε := by
  classical
  obtain ⟨d, f, hf, hpos, ⟨q, hq⟩, hres⟩ :=
    M.exists_option_positive_partition_categorical_of_center θ₀ hε
  haveI : IsProbabilityMeasure (M.centerLaw θ₀) := M.probability θ₀
  obtain ⟨c₀, hc₀⟩ := finitePartition_exists_positive_fiber (P := M.centerLaw θ₀) f hf
  exact ⟨d, f, hf, q, c₀, hpos, hq, hc₀,
    mergeNullCells_positive_range (P := M.centerLaw θ₀) f c₀ hc₀, hres⟩

end C1DensityScoreModel

end FormalDP
