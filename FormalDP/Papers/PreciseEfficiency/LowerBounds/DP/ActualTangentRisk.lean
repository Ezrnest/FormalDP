import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.ActualTangentProfile
import FormalDP.Statistics.Decision.OnePointRisk

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP

/-- The actual central-model compactification supplies one common restored
profile kernel and transfers its quadratic risk to the original local-line
risks. Whenever this liminf is finite, the same laws converge on the original
Euclidean action space to that same kernel. The subsequence is common to all
score directions, as required by `prop:ambient-local-limit-restriction`. -/
theorem exists_actual_normalized_tangent_profile_kernel_limit_risk_along
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)]
    [BorelSpace (TangentL1 M₀.centerLaw)]
    (M : ∀ n : ℕ, EstimatorKernel X n d)
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (fallback : E d)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ (TangentL1 M₀.centerLaw) (E d),
        ∀ h : E p,
          (∫⁻ z, quadraticLoss W (J h) z ∂
            K.kernel (M₀.scoreHalfTangentCoordinate h)) ≤
          liminf (fun n =>
            ENNReal.ofReal ((dpTau (v (u n)) (ε (v (u n)))
              (δ (v (u n)))) ^ 2) *
              quadraticRisk (M (v (u n)))
                (iidLaw
                  (M₀.localLineLaw h
                    (dpTau (v (u n)) (ε (v (u n)))
                      (δ (v (u n))))⁻¹)
                  (v (u n))) W
                (ψ ((localParameterLine
                  ⟨M₀.center, M₀.center_mem⟩ h
                  (dpTau (v (u n)) (ε (v (u n)))
                    (δ (v (u n))))⁻¹).val))) atTop ∧
          ((liminf (fun n =>
            ENNReal.ofReal ((dpTau (v (u n)) (ε (v (u n)))
              (δ (v (u n)))) ^ 2) *
              quadraticRisk (M (v (u n)))
                (iidLaw
                  (M₀.localLineLaw h
                    (dpTau (v (u n)) (ε (v (u n)))
                      (δ (v (u n))))⁻¹)
                  (v (u n))) W
                (ψ ((localParameterLine
                  ⟨M₀.center, M₀.center_mem⟩ h
                  (dpTau (v (u n)) (ε (v (u n)))
                    (δ (v (u n))))⁻¹).val))) atTop) ≠ ⊤ →
            let τ : ℕ → ℝ := fun n => dpTau n (ε n) (δ n)
            let N : ℕ → ℕ := fun n => v (u n)
            @Tendsto ℕ (ProbabilityMeasure (E d)) (fun n =>
              (⟨iidOutputLaw ((M (N n)).postprocess
                  (centeredScaledReadout (ψ M₀.center) (τ (N n)))
                  (centeredScaledReadout_measurable (ψ M₀.center) (τ (N n))))
                (M₀.localLineLaw h (τ (N n))⁻¹), inferInstance⟩ :
                ProbabilityMeasure (E d))) atTop
              (𝓝 (⟨K.kernel (M₀.scoreHalfTangentCoordinate h), K.markov.isProbabilityMeasure _⟩ :
                ProbabilityMeasure (E d)))) := by
  let τ : ℕ → ℝ := fun n => dpTau n (ε n) (δ n)
  let r : ∀ n : ℕ, E d → OnePoint (E d) := fun n z =>
    (centeredScaledReadout (ψ M₀.center) (τ n) z : OnePoint (E d))
  letI : TopologicalSpace.MetrizableSpace (OnePoint (E d)) := by
    let e : OnePoint (E d) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      onePointEquivSphereOfFinrankEq (V := E d) (ι := Fin (d + 1)) (by simp)
    exact e.isEmbedding.metrizableSpace
  let m : MetricSpace (OnePoint (E d)) :=
    TopologicalSpace.metrizableSpaceMetric (OnePoint (E d))
  let htop : (inferInstance : TopologicalSpace (OnePoint (E d))) =
      @UniformSpace.toTopologicalSpace
        (OnePoint (E d))
        (@PseudoMetricSpace.toUniformSpace
          (OnePoint (E d)) m.toPseudoMetricSpace) := by
    rfl
  letI : MetricSpace (OnePoint (E d)) := m.replaceTopology htop
  have hr : ∀ n, Measurable (r n) := by
    intro n
    exact OnePoint.continuous_coe.measurable.comp
      (centeredScaledReadout_measurable (ψ M₀.center) (τ n))
  obtain ⟨u, hu, Kc, hall⟩ :=
    exists_common_actual_tangent_profile_kernel_along_of_centralL1
      M₀ M r hr ε δ hM hε hδ hτ hκ hκ0 hκ1 v hv
  let K : ProfileKernel κ (TangentL1 M₀.centerLaw) (E d) :=
    Kc.postprocess (onePointRestore fallback)
      (measurable_onePointRestore fallback)
  let N : ℕ → ℕ := fun n => v (u n)
  have hN : Tendsto N atTop atTop := by
    exact (hv.comp hu).tendsto_atTop
  have hτN : Tendsto (fun n => τ (N n)) atTop atTop :=
    hτ.comp hN
  refine ⟨u, hu, K, ?_⟩
  intro h
  let P : ℕ → ProbabilityMeasure X := fun n =>
    ⟨M₀.localLineLaw h (τ (N n))⁻¹,
      M₀.localLineLaw_isProbability h (τ (N n))⁻¹⟩
  have hweak : Tendsto (fun n => onePointMap
      (⟨iidOutputLaw ((M (N n)).postprocess
        (centeredScaledReadout (ψ M₀.center) (τ (N n)))
        (centeredScaledReadout_measurable (ψ M₀.center) (τ (N n))))
        (P n : Measure X), inferInstance⟩ : ProbabilityMeasure (E d))) atTop
      (𝓝 (⟨Kc.kernel (M₀.scoreHalfTangentCoordinate h), Kc.markov.isProbabilityMeasure _⟩ :
        ProbabilityMeasure (OnePoint (E d)))) := by
    have hh := hall h
    apply hh.congr'
    filter_upwards [] with n
    apply Subtype.ext
    change iidOutputLaw ((M (N n)).postprocess (r (N n)) (hr (N n)))
        (P n : Measure X) =
      (iidOutputLaw ((M (N n)).postprocess
        (centeredScaledReadout (ψ M₀.center) (τ (N n)))
        (centeredScaledReadout_measurable (ψ M₀.center) (τ (N n))))
        (P n : Measure X)).map
          ((↑) : E d → OnePoint (E d))
    unfold iidOutputLaw Mechanism.postprocess
    rw [Measure.map_comp (iidLaw (P n : Measure X) (N n))
      ((M (N n)).kernel.map
        (centeredScaledReadout (ψ M₀.center) (τ (N n))))
      OnePoint.continuous_coe.measurable]
    rw [← Kernel.map_comp_right (M (N n)).kernel
      (centeredScaledReadout_measurable (ψ M₀.center) (τ (N n)))
      OnePoint.continuous_coe.measurable]
    rfl
  have hraw :=
    normalized_iid_quadraticRisk_liminf_of_compactified_output_indexed
      N (fun n => M (N n)) P ψ J M₀.center h hψ
      (fun n => τ (N n)) hτN hW
      (⟨Kc.kernel (M₀.scoreHalfTangentCoordinate h), Kc.markov.isProbabilityMeasure _⟩ :
        ProbabilityMeasure (OnePoint (E d)))
      fallback hweak
  have htarget : ∀ᶠ n in atTop,
      ψ ((localParameterLine
        ⟨M₀.center, M₀.center_mem⟩ h (τ (N n))⁻¹).val) =
        ψ (M₀.center + (τ (N n))⁻¹ • h) := by
    have hinv : Tendsto (fun n => (τ (N n))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hτN
    have hline := hinv.eventually (M₀.parameterLine_eventually_eq h)
    exact hline.mono (fun n hn => congrArg ψ hn)
  have hraw' :
      (∫⁻ z, quadraticLoss W (J h) z ∂
        (Kc.kernel (M₀.scoreHalfTangentCoordinate h) :
          Measure (OnePoint (E d))).map (onePointRestore fallback)) ≤
      liminf (fun n => ENNReal.ofReal ((τ (N n)) ^ 2) *
        quadraticRisk (M (N n))
          (iidLaw (P n : Measure X) (N n)) W
          (ψ (M₀.center + (τ (N n))⁻¹ • h))) atTop := by
    exact hraw
  have hliminf :
      liminf (fun n => ENNReal.ofReal ((τ (N n)) ^ 2) *
        quadraticRisk (M (N n))
          (iidLaw (P n : Measure X) (N n)) W
          (ψ (M₀.center + (τ (N n))⁻¹ • h))) atTop =
      liminf (fun n => ENNReal.ofReal ((τ (N n)) ^ 2) *
        quadraticRisk (M (N n))
          (iidLaw (P n : Measure X) (N n)) W
          (ψ ((localParameterLine
            ⟨M₀.center, M₀.center_mem⟩ h (τ (N n))⁻¹).val))) atTop := by
    apply liminf_congr
    exact htarget.mono (fun n hn => by rw [hn])
  have hK :
      (∫⁻ z, quadraticLoss W (J h) z ∂ K.kernel
        (M₀.scoreHalfTangentCoordinate h)) =
      (∫⁻ z, quadraticLoss W (J h) z ∂
        (Kc.kernel (M₀.scoreHalfTangentCoordinate h) :
          Measure (OnePoint (E d))).map (onePointRestore fallback)) := by
    rw [show K.kernel (M₀.scoreHalfTangentCoordinate h) = _ from
      Kc.postprocess_kernel _ (measurable_onePointRestore fallback) (M₀.scoreHalfTangentCoordinate h)]
  rw [hK]
  rw [hliminf] at hraw'
  refine ⟨hraw', ?_⟩
  intro hfinite
  have hfinite' :
      liminf (fun n => ENNReal.ofReal ((τ (N n)) ^ 2) *
        quadraticRisk (M (N n))
          (iidLaw (P n : Measure X) (N n)) W
          (ψ (M₀.center + (τ (N n))⁻¹ • h))) atTop ≠ ⊤ := by
    rwa [hliminf]
  have hz := normalized_iid_cemetery_eq_zero_of_risk_liminf_ne_top
    N (fun n => M (N n)) P ψ J M₀.center h hψ
    (fun n => τ (N n)) hτN hW
    (⟨Kc.kernel (M₀.scoreHalfTangentCoordinate h), Kc.markov.isProbabilityMeasure _⟩ :
      ProbabilityMeasure (OnePoint (E d))) hweak hfinite'
  have hw := onePointRestore_tendsto_of_cemetery_eq_zero
    (fun n => (⟨iidOutputLaw ((M (N n)).postprocess
        (centeredScaledReadout (ψ M₀.center) (τ (N n)))
        (centeredScaledReadout_measurable (ψ M₀.center) (τ (N n))))
        (P n : Measure X), inferInstance⟩ : ProbabilityMeasure (E d)))
    (⟨Kc.kernel (M₀.scoreHalfTangentCoordinate h), Kc.markov.isProbabilityMeasure _⟩ :
      ProbabilityMeasure (OnePoint (E d))) hweak fallback hz
  have heq :
      ProbabilityMeasure.map
        (⟨Kc.kernel (M₀.scoreHalfTangentCoordinate h), Kc.markov.isProbabilityMeasure _⟩ :
          ProbabilityMeasure (OnePoint (E d)))
        (onePointRestore fallback) =
      (⟨K.kernel (M₀.scoreHalfTangentCoordinate h), K.markov.isProbabilityMeasure _⟩ :
        ProbabilityMeasure (E d)) := by
    apply Subtype.ext
    exact (Kc.postprocess_kernel _ (measurable_onePointRestore fallback)
      (M₀.scoreHalfTangentCoordinate h)).symm
  rw [heq] at hw
  exact hw



/-- Risk-only specialization of the joint common-kernel limit.  Infinite
liminf risks remain allowed, as required by the minimax lower-bound proof. -/
theorem exists_actual_normalized_tangent_profile_kernel_risk_along
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)]
    [BorelSpace (TangentL1 M₀.centerLaw)]
    (M : ∀ n : ℕ, EstimatorKernel X n d)
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (fallback : E d)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ (TangentL1 M₀.centerLaw) (E d),
        ∀ h : E p,
          (∫⁻ z, quadraticLoss W (J h) z ∂
            K.kernel (M₀.scoreHalfTangentCoordinate h)) ≤
          liminf (fun n =>
            ENNReal.ofReal ((dpTau (v (u n)) (ε (v (u n)))
              (δ (v (u n)))) ^ 2) *
              quadraticRisk (M (v (u n)))
                (iidLaw
                  (M₀.localLineLaw h
                    (dpTau (v (u n)) (ε (v (u n)))
                      (δ (v (u n))))⁻¹)
                  (v (u n))) W
                (ψ ((localParameterLine
                  ⟨M₀.center, M₀.center_mem⟩ h
                  (dpTau (v (u n)) (ε (v (u n)))
                    (δ (v (u n))))⁻¹).val))) atTop := by
  obtain ⟨u, hu, K, hK⟩ :=
    exists_actual_normalized_tangent_profile_kernel_limit_risk_along
      M₀ M ψ J hψ W hW fallback ε δ hM hε hδ hτ hκ hκ0 hκ1 v hv
  exact ⟨u, hu, K, fun h => (hK h).1⟩

end FormalDP
