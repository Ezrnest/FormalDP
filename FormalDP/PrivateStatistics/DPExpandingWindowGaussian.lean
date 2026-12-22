import FormalDP.PrivateStatistics.DPExpandingWindowConcrete
import FormalDP.Statistics.Models.Categorical.CountLimits

/-!
# The expanding-window value for the paper's Gaussian state law

`FormalDP.PrivateStatistics.DPExpandingWindowConcrete` proves
`lem:expanding-window-count-risk` for the one-point compactification of an
arbitrary action space with an arbitrary state mixture `input : Θ → ProbabilityMeasure E`.
Here the mixture is specialised to the paper's moving local alternative

  `input h = √(1 + λ) • B h + √λ • G_{π₀}`

represented as the translated Gaussian law of `CountLimits`:
`translatedCategoricalGaussianLaw (√λ • A) (√(1 + λ) • B h)`, where

* `A : E d →L[ℝ] E d` is the covariance factor of `G_{π₀}`, i.e. `A Aᵀ = Σ_{π₀}`
  (up to the `√λ` scaling made explicit here);
* `B : Θ → E d` is the linear part of the local alternative (`B h` is the
  paper's `B h`, the `√(1+λ)` factor is applied here);
* `target : Θ → E d` is the paper's readout `J`, so the action risk is
  `h ↦ ‖· − J h‖²`.

Identifying `A` with `Σ_{π₀}` and `B` with the score/`B_𝒫` map is a `Papers`-level
matter: those objects come from `E_k`, the prior and the partition profile, so
they are **parameters** here and no concrete value is constructed.

The resulting `upC` is
`upC(H) = dpExpandingWindowValue κ (dpExpandingWindowInputGaussian A lam B)
(fun h z => ENNReal.ofReal (‖z - target h‖ ^ 2)) H`
`= ⨅_{K : ProfileKernel κ (E d) (E d)} ⨆_{h ∈ H}
∫⁻ z, ENNReal.ofReal (‖z − target h‖ ^ 2) ∂(((dpExpandingWindowInputGaussian A lam B) h : Measure (E d)).bind K.kernel)`,

and `dpExpandingWindow_iSup_window_eq_iInf_gaussian` is exactly
`sup_{R<∞} upC(R K₀) = upC` for it, with the windows `R K₀` abstracted to a
monotone covering family, as in the abstract layer.

No hypothesis `0 ≤ λ` is needed: it belongs to the paper's parameter regime, not
to this identity.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction RealInnerProductSpace

namespace FormalDP

/-! ## 1. The Gaussian state law as a state mixture -/

/-- The paper's state law `√(1 + λ) • B h + √λ • G_{π₀}`, as a state mixture
`Θ → ProbabilityMeasure (E d)`: the translated Gaussian with covariance factor
`√λ • A` and mean `√(1 + λ) • B h`. -/
def dpExpandingWindowInputGaussian {d : ℕ} {Θ : Type*} (A : E d →L[ℝ] E d) (lam : ℝ)
    (B : Θ → E d) : Θ → ProbabilityMeasure (E d) :=
  fun h => translatedCategoricalGaussianLaw (Real.sqrt lam • A) (Real.sqrt (1 + lam) • B h)

@[simp] theorem dpExpandingWindowInputGaussian_coe {d : ℕ} {Θ : Type*}
    (A : E d →L[ℝ] E d) (lam : ℝ) (B : Θ → E d) (h : Θ) :
    (dpExpandingWindowInputGaussian A lam B h : Measure (E d)) =
      (((stdGaussian (E d)).map (Real.sqrt lam • A) : Measure (E d)).map
        (Real.sqrt (1 + lam) • B h + ·)) :=
  translatedCategoricalGaussianLaw_coe (Real.sqrt lam • A) (Real.sqrt (1 + lam) • B h)

/-! ## 2. Removing the restoration point from the interface

`dpExpandingWindow_iSup_window_eq_iInf_onePoint` asks for a `fallback : Z`, the
single finite action to which the cemetery is restored, although its conclusion
is independent of it.  The following variant removes the argument, which is
closer to the paper's "choose any fixed finite action". -/

/-- `dpExpandingWindow_iSup_window_eq_iInf_onePoint` without the restoration
point: any nonempty action space supplies one. -/
theorem dpExpandingWindow_iSup_window_eq_iInf_onePoint_nonempty
    {Θ E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup Z] [ProperSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace.MetrizableSpace (OnePoint Z)]
    [Nonempty Z]
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (target : Θ → Z) (input : Θ → ProbabilityMeasure E)
    (window : ℕ → Set Θ) (hwindow_mono : Monotone window)
    (hwindow_cover : (⋃ j, window j) = Set.univ) :
    (⨆ j : ℕ, dpExpandingWindowValue κ input
        (fun h z => ENNReal.ofReal (‖z - target h‖ ^ 2)) (window j)) =
      dpExpandingWindowValue κ input
        (fun h z => ENNReal.ofReal (‖z - target h‖ ^ 2)) Set.univ :=
  dpExpandingWindow_iSup_window_eq_iInf_onePoint κ hκ hκ1 target (Classical.choice ‹Nonempty Z›)
    input window hwindow_mono hwindow_cover

/-! ## 3. The paper-shaped identity -/

/-- `lem:expanding-window-count-risk` for the paper's Gaussian state law: with
the state mixture `√(1 + λ) • B h + √λ • G_{π₀}`, the readout `J = target` and
the action risk `h ↦ ‖· − J h‖²`, the windows `R K₀` exhaust the value.

No `MetrizableSpace (OnePoint (E d))` hypothesis is needed: `OnePoint (E d)` is
homeomorphic to a sphere (`onePointEquivSphereOfFinrankEq`), which is metrizable,
and that instance is installed inside the proof, exactly as in
`Papers/PreciseEfficiency/LowerBounds/DP/ActualTangentRisk.lean`. -/
theorem dpExpandingWindow_iSup_window_eq_iInf_gaussian {d : ℕ} {Θ : Type*}
    (A : E d →L[ℝ] E d) (lam : ℝ) (B : Θ → E d) (target : Θ → E d)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (window : ℕ → Set Θ) (hwindow_mono : Monotone window)
    (hwindow_cover : (⋃ j, window j) = Set.univ) :
    (⨆ j : ℕ, dpExpandingWindowValue κ (dpExpandingWindowInputGaussian A lam B)
        (fun h z => ENNReal.ofReal (‖z - target h‖ ^ 2)) (window j)) =
      dpExpandingWindowValue κ (dpExpandingWindowInputGaussian A lam B)
        (fun h z => ENNReal.ofReal (‖z - target h‖ ^ 2)) Set.univ := by
  letI : TopologicalSpace.MetrizableSpace (OnePoint (E d)) := by
    let e : OnePoint (E d) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      onePointEquivSphereOfFinrankEq (V := E d) (ι := Fin (d + 1)) (by simp)
    exact e.isEmbedding.metrizableSpace
  exact dpExpandingWindow_iSup_window_eq_iInf_onePoint_nonempty κ hκ hκ1 target
    (dpExpandingWindowInputGaussian A lam B) window hwindow_mono hwindow_cover

end FormalDP
