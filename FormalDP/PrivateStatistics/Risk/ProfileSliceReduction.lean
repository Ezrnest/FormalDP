import FormalDP.PrivateStatistics.Risk.ProfileSliceAverage
import FormalDP.PrivateStatistics.ScalarProfileTightness
import FormalDP.PrivateStatistics.CompactProfileSelection
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Equivariant reduction on a scalar model slice

Under a full-support input law, a finite uniform quadratic risk bound supplies
pointwise tightness of the actual interval averages. A common weak limit is an
actual full-input profile kernel, retains the risk bound, and is equivariant
along the model direction. This is the complete-class step used by the
Binomial transition example; auxiliary input directions are never discarded.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace FormalDP
namespace ProfileKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
/-- Pointwise weak convergence of the full kernel fibres preserves the
quadratic location-risk lower bound, including infinite risks. -/
theorem sliceQuadraticRisk_le_liminf
    (K : ℕ → ProfileKernel κ E ℝ) (A : ProfileKernel κ E ℝ)
    (B : ℝ →L[ℝ] E) (P : Measure E) (t : ℝ)
    (hweak : ∀ x : E, Tendsto (β := ProbabilityMeasure ℝ)
      (fun n => (⟨(K n).kernel x, inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (𝓝 (⟨A.kernel x, inferInstance⟩ : ProbabilityMeasure ℝ))) :
    sliceLocationRisk A B P t (fun z => ENNReal.ofReal (z^2)) ≤
      liminf (fun n => sliceLocationRisk (K n) B P t
        (fun z => ENNReal.ofReal (z^2))) atTop := by
  have hpoint (x : E) :
      (∫⁻ z, ENNReal.ofReal ((z-t)^2) ∂A.kernel (B t+x)) ≤
        liminf (fun n => ∫⁻ z, ENNReal.ofReal ((z-t)^2) ∂(K n).kernel (B t+x)) atTop := by
    apply lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (f := fun z : ℝ => (z-t)^2) (by fun_prop) (fun z => sq_nonneg (z-t))
    intro G hG
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hweak (B t+x)) hG
  have hmeas (n : ℕ) : Measurable
      (fun x : E => ∫⁻ z, ENNReal.ofReal ((z-t)^2) ∂(K n).kernel (B t+x)) :=
    (Measurable.lintegral_kernel
      (show Measurable (fun z : ℝ => ENNReal.ofReal ((z-t)^2)) by fun_prop)).comp
        (show Measurable (fun x : E => B t+x) by fun_prop)
  exact (lintegral_mono hpoint).trans (lintegral_liminf_le hmeas)

/-- Every finite-risk profile kernel in a scalar location experiment with a
full-support input law admits an equivariant profile kernel with no greater
worst-case quadratic risk. Both the limit and its equivariance are constructed.

The privacy comparison still ranges over the entire original input space;
there is no injectivity, isometry, or surjectivity assumption on the slice. -/
theorem exists_equivariant_of_finite_sliceRisk
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E)
    (P : ProbabilityMeasure E) [Measure.IsOpenPosMeasure (P : Measure E)]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hRisk : (⨆ t : ℝ, sliceLocationRisk K B (P : Measure E) t
      (fun z => ENNReal.ofReal (z^2))) ≤ C) :
    ∃ A : ProfileKernel κ E ℝ,
      (∀ (x : E) (a : ℝ), A.kernel (x+B a) = (A.kernel x).map (fun z : ℝ => a+z)) ∧
      (⨆ t : ℝ, sliceLocationRisk A B (P : Measure E) t
        (fun z => ENNReal.ofReal (z^2))) ≤ C := by
  let seq : ℕ → ProfileKernel κ E ℝ := fun n =>
    sliceFolnerAverage K B ((n+1 : ℕ) : ℝ) hκ hκ1
  have hrisk (n : ℕ) : (⨆ t : ℝ, sliceLocationRisk (seq n) B (P : Measure E) t
      (fun z => ENNReal.ofReal (z^2))) ≤ C :=
    (sliceLocationRisk_average_iSup_le K B _ (P : Measure E) hκ hκ1
      (fun z => ENNReal.ofReal (z^2)) (by fun_prop)).trans hRisk
  have hm (n : ℕ) : probabilityMeasureNormSecondMoment
      (profileKernelBindProbabilityMeasure (seq n) P) ≤ ENNReal.ofReal C.toReal := by
    have hz := (le_iSup (fun t => sliceLocationRisk (seq n) B (P : Measure E) t
      (fun z => ENNReal.ofReal (z^2))) 0).trans (hrisk n)
    rw [ENNReal.ofReal_toReal hC]
    unfold probabilityMeasureNormSecondMoment
    rw [profileKernelBindProbabilityMeasure_coe,
      Measure.lintegral_bind (seq n).kernel.aemeasurable (by fun_prop)]
    simpa only [sliceLocationRisk, map_zero, zero_add, sub_zero,
      Real.norm_eq_abs, sq_abs] using hz
  have hout : IsTightMeasureSet {μ : Measure ℝ | ∃ n,
      (P : Measure E).bind (seq n).kernel = μ} := by
    simpa only [profileKernelBindProbabilityMeasure_coe] using
      norm_secondMoment_tight (fun n => profileKernelBindProbabilityMeasure (seq n) P)
        C.toReal hm
  have htight (x : E) : IsTightMeasureSet {μ : Measure ℝ | ∃ n, (seq n).kernel x = μ} := by
    apply profileKernel_fiber_isTight_of_bind_isTight seq P x hκ hκ1 _ hout
    intro r hr
    simpa only [Metric.closedBall, dist_comm] using
      Metric.measure_closedBall_pos (P : Measure E) x hr
  obtain ⟨u, hu, A, hweak⟩ := ProfileKernel.exists_common_subseq_of_tight seq hκ hκ1 htight
  have hT : Tendsto (fun n => ((u n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hu.tendsto_atTop)
  refine ⟨A, sliceFolnerAverage_limit_equivariant K A B hκ hκ1
    (fun n => ((u n+1 : ℕ) : ℝ)) hT hweak, ?_⟩
  apply iSup_le
  intro t
  apply (sliceQuadraticRisk_le_liminf (fun n => seq (u n)) A B (P : Measure E) t hweak).trans
  apply liminf_le_of_frequently_le'
  exact Filter.Frequently.of_forall fun n =>
    (le_iSup (fun t => sliceLocationRisk (seq (u n)) B (P : Measure E) t
      (fun z => ENNReal.ofReal (z^2))) t).trans (hrisk (u n))

end ProfileKernel
end FormalDP
