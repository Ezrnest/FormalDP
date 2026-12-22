import FormalDP.PrivateStatistics.DPExpandingWindowCountRisk
import FormalDP.Statistics.Decision.OnePointRisk

/-!
# The expanding-window value for the explicit one-point compactification

`FormalDP.PrivateStatistics.DPExpandingWindowCountRisk` proves
`lem:expanding-window-count-risk`
with the compactified action space left abstract: a compact metric space `W` with
maps `emb : Z → W`, `restore : W → Z`, a cemetery loss `loss : Θ → W → ℝ≥0∞` and a
cap exhaustion `hloss_caps`.

This file discharges those three obligations for the paper's actual model, the
one-point compactification of the action space:

* `W := OnePoint Z`, `emb := OnePoint.some`, `restore := onePointRestore fallback`,
  `loss h := onePointSquaredLoss (target h)` where `target : Θ → Z` is the paper's
  readout `J` and the action loss is `‖· − J h‖²`;
* the "cemetery" is `OnePoint.infty`, and `loss h` is `⊤` there.

Both pointwise loss comparisons (`hloss_emb`, `hloss_restore`) and the cap
exhaustion (`hloss_caps`) come from `FormalDP.Statistics.Decision.OnePointRisk`, whose
`onePointSquaredLoss` is definitionally `w.elim ⊤ (fun z => ofReal ‖z − target‖²)`.

The hypotheses on `Z` are the ones `OnePointRisk` itself uses: `ProperSpace Z` for
the continuity of the caps (`continuous_onePointSquaredLossCap`) and for the
measurability of `onePointSquaredLoss` (`measurable_onePointSquaredLoss`); the
finite-dimensional action spaces of the paper are proper.

The one instance the caller has to supply is `TopologicalSpace.MetrizableSpace
(OnePoint Z)`: `OnePoint` carries no metric instance, and the project's convention
is to pass the metric (and its topology alignment) explicitly.  For the paper's
`Z = Fin d → ℝ` it is free (`onePointFinPiRealMetrizable`).

Because the *conclusion* of the packaged theorem below never mentions `OnePoint Z`,
these instances stay internal to the proof.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace FormalDP

/-! ## 1. Cap exhaustion in the shape required by the abstract theorem -/

/-- `hloss_caps` of `dpExpandingWindow_iSup_window_eq_iInf`, assembled from an
explicitly given family of continuous caps.  This is the generic half of the
cap-exhaustion obligation; the concrete half for the paper's loss is
`dpExpandingWindow_onePointSquaredLoss_hasCaps`. -/
theorem dpExpandingWindow_hasCaps_of_capFamily {Θ W : Type*} [TopologicalSpace W]
    (loss : Θ → W → ℝ≥0∞)
    (cap : Θ → ℕ → W → ℝ)
    (hcont : ∀ h k, Continuous (cap h k))
    (hnn : ∀ h k w, 0 ≤ cap h k w)
    (hmono : ∀ h k w, cap h k w ≤ cap h (k + 1) w)
    (hsup : ∀ h w, loss h w = ⨆ k, ENNReal.ofReal (cap h k w)) :
    ∀ h, ∃ cap : ℕ → W → ℝ, (∀ k, Continuous (cap k)) ∧ (∀ k w, 0 ≤ cap k w) ∧
      (∀ k w, cap k w ≤ cap (k + 1) w) ∧
      (∀ w, loss h w = ⨆ k, ENNReal.ofReal (cap k w)) :=
  fun h => ⟨cap h, hcont h, hnn h, hmono h, hsup h⟩

/-! ## 2. Cap exhaustion for the cemetery-extended quadratic loss -/

/-- Measurability of the finite-action quadratic loss `z ↦ ‖z − target‖²`. -/
theorem dpExpandingWindow_squaredLoss_measurable {Z : Type*} [NormedAddCommGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] (target : Z) :
    Measurable (fun z : Z => ENNReal.ofReal (‖z - target‖ ^ 2)) :=
  ENNReal.measurable_ofReal.comp
    (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable)

/-- The cap `onePointSquaredLossCap target k` is monotone in `k`. -/
theorem dpExpandingWindow_onePointSquaredLossCap_mono {Z : Type*} [NormedAddCommGroup Z]
    (target : Z) (k : ℕ) (w : OnePoint Z) :
    onePointSquaredLossCap target (k : ℝ) w ≤
      onePointSquaredLossCap target ((k + 1 : ℕ) : ℝ) w := by
  have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le (α := ℝ).mpr (Nat.le_succ k)
  induction w using OnePoint.rec with
  | infty => simp
  | coe z => exact min_le_min_left _ hk

/-- Cap exhaustion for the cemetery-extended quadratic loss: the four properties
demanded by `hloss_caps`, taken from `OnePointRisk`. -/
theorem dpExpandingWindow_onePointSquaredLoss_hasCaps {Z : Type*} [NormedAddCommGroup Z]
    [ProperSpace Z] (target : Z) :
    ∃ cap : ℕ → OnePoint Z → ℝ, (∀ k, Continuous (cap k)) ∧ (∀ k w, 0 ≤ cap k w) ∧
      (∀ k w, cap k w ≤ cap (k + 1) w) ∧
      (∀ w, onePointSquaredLoss target w = ⨆ k, ENNReal.ofReal (cap k w)) :=
  ⟨fun k => onePointSquaredLossCap target k,
    fun k => continuous_onePointSquaredLossCap target k,
    fun k w => onePointSquaredLossCap_nonneg target (Nat.cast_nonneg k) w,
    fun k w => dpExpandingWindow_onePointSquaredLossCap_mono target k w,
    fun w => onePointSquaredLoss_eq_iSup_cap target w⟩

/-! ## 3. The two pointwise loss comparisons

These are `hloss_emb` and `hloss_restore` of the abstract theorem for the
one-point model. -/

/-- `hloss_emb`: compactifying a finite action does not change the loss. -/
theorem dpExpandingWindow_onePointSquaredLoss_emb {Z : Type*} [NormedAddCommGroup Z]
    (target z : Z) :
    onePointSquaredLoss target (OnePoint.some z) = ENNReal.ofReal (‖z - target‖ ^ 2) :=
  onePointSquaredLoss_coe target z

/-- `hloss_restore`: sending the cemetery back to one fixed action never
increases the loss.  This is the pointwise form of the integrand comparison used
in `onePointRestore_squaredRisk_le`. -/
theorem dpExpandingWindow_onePointSquaredLoss_restore_le {Z : Type*} [NormedAddCommGroup Z]
    (fallback target : Z) (w : OnePoint Z) :
    ENNReal.ofReal (‖onePointRestore fallback w - target‖ ^ 2) ≤ onePointSquaredLoss target w := by
  induction w using OnePoint.rec with
  | infty => exact le_top
  | coe z => simp

/-! ## 4. The packaged concrete identity -/

/-- `lem:expanding-window-count-risk` for the explicit one-point compactification:
with the action space `Z` compactified by `OnePoint Z`, the readout `J = target`
and the action risk `h ↦ ‖· − J h‖²`, the windows `R K₀` exhaust the value.

`fallback : Z` is the single finite action to which the cemetery is restored; the
conclusion is independent of it (any choice gives a kernel with risk `≤ V`). -/
theorem dpExpandingWindow_iSup_window_eq_iInf_onePoint
    {Θ E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup Z] [ProperSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace.MetrizableSpace (OnePoint Z)]
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (target : Θ → Z) (fallback : Z) (input : Θ → ProbabilityMeasure E)
    (window : ℕ → Set Θ) (hwindow_mono : Monotone window)
    (hwindow_cover : (⋃ j, window j) = Set.univ) :
    (⨆ j : ℕ, dpExpandingWindowValue κ input
        (fun h z => ENNReal.ofReal (‖z - target h‖ ^ 2)) (window j)) =
      dpExpandingWindowValue κ input
        (fun h z => ENNReal.ofReal (‖z - target h‖ ^ 2)) Set.univ := by
  -- the project's recipe for a metric on `OnePoint Z` that is aligned with the
  -- canonical `OnePoint` topology
  let m : MetricSpace (OnePoint Z) := TopologicalSpace.metrizableSpaceMetric (OnePoint Z)
  have htop : (inferInstance : TopologicalSpace (OnePoint Z)) =
      @UniformSpace.toTopologicalSpace (OnePoint Z)
        (@PseudoMetricSpace.toUniformSpace (OnePoint Z) m.toPseudoMetricSpace) := rfl
  letI : MetricSpace (OnePoint Z) := m.replaceTopology htop
  exact dpExpandingWindow_iSup_window_eq_iInf κ hκ hκ1 OnePoint.some
    OnePoint.continuous_coe.measurable (onePointRestore fallback)
    (measurable_onePointRestore fallback)
    (fun h z => ENNReal.ofReal (‖z - target h‖ ^ 2))
    (fun h => dpExpandingWindow_squaredLoss_measurable (target h))
    (fun h => onePointSquaredLoss (target h))
    (fun h => measurable_onePointSquaredLoss (target h))
    (fun h z => dpExpandingWindow_onePointSquaredLoss_emb (target h) z)
    (fun h w => dpExpandingWindow_onePointSquaredLoss_restore_le fallback (target h) w)
    (dpExpandingWindow_hasCaps_of_capFamily
      (loss := fun h => onePointSquaredLoss (target h))
      (cap := fun h k => onePointSquaredLossCap (target h) k)
      (fun h k => continuous_onePointSquaredLossCap (target h) k)
      (fun h k w => onePointSquaredLossCap_nonneg (target h) (Nat.cast_nonneg k) w)
      (fun h k w => dpExpandingWindow_onePointSquaredLossCap_mono (target h) k w)
      (fun h w => onePointSquaredLoss_eq_iSup_cap (target h) w))
    input window hwindow_mono hwindow_cover

/-- Expanding-window equality for the manuscript's positive-definite weighted
quadratic loss. The same invertible Gram factor is used to compactify actions
and to restore them; no output moment or uniform-integrability hypothesis is
added. The input space may be infinite-dimensional. -/
theorem dpExpandingWindow_iSup_window_eq_iInf_quadratic
    {Θ E₀ : Type*} [PseudoMetricSpace E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    [SecondCountableTopology E₀] {m : ℕ}
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (target : Θ → E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (input : Θ → ProbabilityMeasure E₀) (window : ℕ → Set Θ)
    (hwindow_mono : Monotone window) (hwindow_cover : (⋃ j, window j) = Set.univ) :
    (⨆ j : ℕ, dpExpandingWindowValue κ input (fun h z => quadraticLoss W (target h) z)
      (window j)) =
      dpExpandingWindowValue κ input (fun h z => quadraticLoss W (target h) z) Set.univ := by
  obtain ⟨B, hB⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  letI : TopologicalSpace.MetrizableSpace (OnePoint (E m)) := by
    let e : OnePoint (E m) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
      onePointEquivSphereOfFinrankEq (V := E m) (ι := Fin (m + 1)) (by simp)
    exact e.isEmbedding.metrizableSpace
  let metr : MetricSpace (OnePoint (E m)) := TopologicalSpace.metrizableSpaceMetric _
  letI : MetricSpace (OnePoint (E m)) := metr
  have hq (h : Θ) (z : E m) : quadraticLoss W (target h) z =
      ENNReal.ofReal (‖B z - B (target h)‖ ^ 2) := by
    rw [← map_sub, hB]
    rfl
  refine dpExpandingWindow_iSup_window_eq_iInf κ hκ hκ1
    (fun z : E m => OnePoint.some (B z)) (OnePoint.continuous_coe.comp B.continuous).measurable
    (fun w : OnePoint (E m) => B.symm (onePointRestore 0 w))
    (B.symm.continuous.measurable.comp (measurable_onePointRestore 0))
    (fun h z => quadraticLoss W (target h) z) (fun h => measurable_quadraticLoss W (target h))
    (fun h => onePointSquaredLoss (B (target h)))
    (fun h => measurable_onePointSquaredLoss (B (target h))) ?_ ?_ ?_
    input window hwindow_mono hwindow_cover
  · intro h z
    rw [onePointSquaredLoss_coe, hq]
  · intro h w
    rw [hq, B.apply_symm_apply]
    exact dpExpandingWindow_onePointSquaredLoss_restore_le 0 (B (target h)) w
  · exact fun h => dpExpandingWindow_onePointSquaredLoss_hasCaps (B (target h))

/-- Positive-definite quadratic profile minimax values attain their finite
infimum on the whole parameter space, for arbitrary probability input laws. -/
theorem dpExpandingWindow_value_attained_quadratic
    {Θ E₀ : Type*} [PseudoMetricSpace E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    [SecondCountableTopology E₀] {m : ℕ}
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (target : Θ → E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (input : Θ → ProbabilityMeasure E₀)
    (hV : dpExpandingWindowValue κ input (fun h z => quadraticLoss W (target h) z) Set.univ ≠ ∞) :
    ∃ K : ProfileKernel κ E₀ (E m),
      dpExpandingWindowRisk κ K input (fun h z => quadraticLoss W (target h) z) Set.univ =
        dpExpandingWindowValue κ input (fun h z => quadraticLoss W (target h) z) Set.univ := by
  obtain ⟨B, hB⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  letI : TopologicalSpace.MetrizableSpace (OnePoint (E m)) := by
    let e : OnePoint (E m) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
      onePointEquivSphereOfFinrankEq (V := E m) (ι := Fin (m + 1)) (by simp)
    exact e.isEmbedding.metrizableSpace
  let metr : MetricSpace (OnePoint (E m)) := TopologicalSpace.metrizableSpaceMetric _
  letI : MetricSpace (OnePoint (E m)) := metr
  have hq (h : Θ) (z : E m) : quadraticLoss W (target h) z =
      ENNReal.ofReal (‖B z - B (target h)‖ ^ 2) := by
    rw [← map_sub, hB]
    rfl
  refine dpExpandingWindow_value_attained κ hκ hκ1
    (fun z : E m => OnePoint.some (B z)) (OnePoint.continuous_coe.comp B.continuous).measurable
    (fun w : OnePoint (E m) => B.symm (onePointRestore 0 w))
    (B.symm.continuous.measurable.comp (measurable_onePointRestore 0))
    (fun h z => quadraticLoss W (target h) z) (fun h => measurable_quadraticLoss W (target h))
    (fun h => onePointSquaredLoss (B (target h)))
    (fun h => measurable_onePointSquaredLoss (B (target h))) ?_ ?_ ?_
    input hV
  · intro h z
    rw [onePointSquaredLoss_coe, hq]
  · intro h w
    rw [hq, B.apply_symm_apply]
    exact dpExpandingWindow_onePointSquaredLoss_restore_le 0 (B (target h)) w
  · exact fun h => dpExpandingWindow_onePointSquaredLoss_hasCaps (B (target h))

/-- Every finite-valued radius function exhausts the parameter
space. This supplies the real-radius version without exchanging infimum and
supremum, and requires no rank or moment assumption on the input law. -/
theorem dpExpandingWindow_iSup_radius_eq_univ_quadratic
    {Θ E₀ : Type*} [PseudoMetricSpace E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    [SecondCountableTopology E₀] {m : ℕ}
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (target : Θ → E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (input : Θ → ProbabilityMeasure E₀) (radius : Θ → ℝ) :
    (⨆ R : ℝ≥0, dpExpandingWindowValue κ input
      (fun h z => quadraticLoss W (target h) z) {h | radius h ≤ (R : ℝ)}) =
      dpExpandingWindowValue κ input (fun h z => quadraticLoss W (target h) z) Set.univ := by
  have hm : Monotone (fun j : ℕ => {h : Θ | radius h ≤ (j : ℝ)}) := by
    intro i j hij h hh
    change radius h ≤ (j : ℝ)
    exact (show radius h ≤ (i : ℝ) from hh).trans (by exact_mod_cast hij)
  have hc : (⋃ j : ℕ, {h : Θ | radius h ≤ (j : ℝ)}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro h
    obtain ⟨j, hj⟩ := exists_nat_ge (radius h)
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  refine le_antisymm (iSup_le fun R => dpExpandingWindowValue_mono (Set.subset_univ _)) ?_
  rw [← dpExpandingWindow_iSup_window_eq_iInf_quadratic κ hκ hκ1 target W hW
    input _ hm hc]
  exact iSup_le fun j => le_iSup_of_le (j : ℝ≥0) le_rfl

end FormalDP
