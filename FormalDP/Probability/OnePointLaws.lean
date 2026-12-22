import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Metrizable.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal Topology OnePoint
namespace FormalDP

/-- We use the Borel sigma-algebra on the one-point compactification. -/
noncomputable instance onePointMeasurableSpace (X : Type*) [TopologicalSpace X] :
    MeasurableSpace (OnePoint X) := borel (OnePoint X)

instance onePointBorelSpace (X : Type*) [TopologicalSpace X] :
    BorelSpace (OnePoint X) := ⟨rfl⟩

/-- The one-point compactification of a finite-dimensional real coordinate space is metrizable. -/
noncomputable instance onePointFinPiRealMetrizable (d : ℕ) :
    TopologicalSpace.MetrizableSpace (OnePoint (Fin d → ℝ)) := by
  let e : OnePoint (Fin d → ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (V := Fin d → ℝ) (ι := Fin (d + 1)) (by simp)
  exact e.isEmbedding.metrizableSpace

/-- Euclidean actions carry the same metrizable compactification without
changing their norm or topology to the coordinate sup norm. -/
noncomputable instance onePointEuclideanMetrizable (d : ℕ) :
    TopologicalSpace.MetrizableSpace (OnePoint (EuclideanSpace ℝ (Fin d))) := by
  let e : OnePoint (EuclideanSpace ℝ (Fin d)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (V := EuclideanSpace ℝ (Fin d))
      (ι := Fin (d + 1)) (by simp)
  exact e.isEmbedding.metrizableSpace

/-- Real actions admit a metrizable one-point compactification. -/
noncomputable instance onePointRealMetrizable :
    TopologicalSpace.MetrizableSpace (OnePoint ℝ) := by
  let e : OnePoint ℝ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    onePointEquivSphereOfFinrankEq (V := ℝ) (ι := Fin 2) (by simp)
  exact e.isEmbedding.metrizableSpace

/-- Push a probability law on `X` into its one-point compactification. -/
noncomputable def onePointMap
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) : ProbabilityMeasure (OnePoint X) :=
  μ.map OnePoint.continuous_coe.measurable.aemeasurable

@[simp] theorem onePointMap_apply
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) (A : Set (OnePoint X)) (hA : MeasurableSet A) :
    (onePointMap μ : Measure (OnePoint X)) A =
      (μ : Measure X) (((↑) : X → OnePoint X) ⁻¹' A) := by
  exact ProbabilityMeasure.map_apply' μ OnePoint.continuous_coe.measurable.aemeasurable hA

@[simp] theorem onePointMap_cemetery
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T1Space X]
    (μ : ProbabilityMeasure X) :
    (onePointMap μ : Measure (OnePoint X)) ({OnePoint.infty} : Set (OnePoint X)) = 0 := by
  rw [onePointMap_apply μ _ (measurableSet_singleton _)]
  simp [OnePoint.coe_preimage_infty]

/-- An affine event inequality transports through the finite-law embedding into the
one-point compactification, for every measurable compactified event. -/
theorem onePointMap_affine_le
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : ProbabilityMeasure X) (c b : ℝ≥0∞)
    (h : ∀ A : Set X, MeasurableSet A →
      (μ : Measure X) A ≤ c * (ν : Measure X) A + b) :
    ∀ B : Set (OnePoint X), MeasurableSet B →
      (onePointMap μ : Measure (OnePoint X)) B ≤
        c * (onePointMap ν : Measure (OnePoint X)) B + b := by
  intro B hB
  rw [onePointMap_apply μ B hB, onePointMap_apply ν B hB]
  exact h _ (hB.preimage OnePoint.continuous_coe.measurable)


/-- Pushforward by the canonical embedding preserves weak convergence. -/
theorem onePointMap_tendsto_of_tendsto
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ℕ → ProbabilityMeasure X) (μ_lim : ProbabilityMeasure X)
    (hμ : Tendsto μ atTop (𝓝 μ_lim)) :
    Tendsto (fun n => onePointMap (μ n)) atTop (𝓝 (onePointMap μ_lim)) := by
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ μ_lim hμ
    OnePoint.continuous_coe

end FormalDP
