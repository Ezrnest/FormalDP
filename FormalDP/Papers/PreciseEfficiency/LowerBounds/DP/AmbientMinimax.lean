import FormalDP.Papers.PreciseEfficiency.Setup.DPWindows
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.ActualTangentRisk
import FormalDP.PrivateStatistics.Risk.AmbientProfileConstant
import FormalDP.PrivateStatistics.Risk.ApproximateDP
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP
namespace CentralL1DensityModel

/-- Full ambient local-limit restriction, `prop:ambient-local-limit-restriction`.
One subsequence and one full ambient kernel retain both Euclidean weak limits
for every score direction and the supremum risk bound. The windows need only
eventually contain each fixed local direction; their risk liminf is finite. -/
theorem exists_ambient_local_limit_of_finite_risk
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)] [BorelSpace (TangentL1 M₀.centerLaw)]
    (M : ∀ n, EstimatorKernel X n d) (ψ : E p → E d)
    (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (T : ℕ → Set U)
    (hT : ∀ h : E p, ∀ᶠ n in atTop,
      localParameterLine ⟨M₀.center, M₀.center_mem⟩ h
        (dpTau n (ε n) (δ n))⁻¹ ∈ T n)
    (hfinite : liminf (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n))^2) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W (T n)) atTop ≠ ⊤) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      ∃ K : ProfileKernel κ (TangentL1 M₀.centerLaw) (E d),
        (∀ h : E p,
          let τ : ℕ → ℝ := fun n => dpTau n (ε n) (δ n)
          @Tendsto ℕ (ProbabilityMeasure (E d)) (fun n =>
            (⟨iidOutputLaw ((M (v n)).postprocess
                (centeredScaledReadout (ψ M₀.center) (τ (v n)))
                (centeredScaledReadout_measurable (ψ M₀.center) (τ (v n))))
              (M₀.localLineLaw h (τ (v n))⁻¹), inferInstance⟩ :
              ProbabilityMeasure (E d))) atTop
            (𝓝 (⟨K.kernel (M₀.scoreHalfTangentCoordinate h), K.markov.isProbabilityMeasure _⟩ :
              ProbabilityMeasure (E d)))) ∧
        (⨆ h : E p, ∫⁻ z, quadraticLoss W (J h) z ∂
          K.kernel (M₀.scoreHalfTangentCoordinate h)) ≤
      liminf (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n))^2) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W (T n)) atTop := by
  let risk : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n))^2) *
    worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W (T n)
  obtain ⟨v₀, hvlim₀, hv₀⟩ := exists_seq_tendsto_liminf
    (u := risk) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)
  obtain ⟨w, hw, hvw⟩ := strictMono_subseq_of_tendsto_atTop hv₀
  let v := v₀ ∘ w
  have hv : StrictMono v := hvw
  have hvlim : Tendsto (risk ∘ v) atTop (𝓝 (liminf risk atTop)) :=
    hvlim₀.comp hw.tendsto_atTop
  obtain ⟨u, hu, K, hK⟩ := exists_actual_normalized_tangent_profile_kernel_limit_risk_along
    M₀ M ψ J hψ W hW 0 ε δ hM hε hδ hτ hκ hκ0 hκ1 v hv
  have hslice (h : E p) :
      liminf (fun n =>
        ENNReal.ofReal ((dpTau (v (u n)) (ε (v (u n))) (δ (v (u n))))^2) *
        quadraticRisk (M (v (u n)))
          (iidLaw (M₀.localLineLaw h
            (dpTau (v (u n)) (ε (v (u n))) (δ (v (u n))))⁻¹) (v (u n))) W
          (ψ (localParameterLine ⟨M₀.center, M₀.center_mem⟩ h
            (dpTau (v (u n)) (ε (v (u n))) (δ (v (u n))))⁻¹).val)) atTop ≤
        liminf risk atTop := by
    have hmem := (hv.comp hu).tendsto_atTop.eventually (hT h)
    have hle : ∀ᶠ n in atTop,
        ENNReal.ofReal ((dpTau (v (u n)) (ε (v (u n))) (δ (v (u n))))^2) *
          quadraticRisk (M (v (u n)))
            (iidLaw (M₀.localLineLaw h (dpTau (v (u n)) (ε (v (u n))) (δ (v (u n))))⁻¹) (v (u n))) W
            (ψ (localParameterLine ⟨M₀.center, M₀.center_mem⟩ h
              (dpTau (v (u n)) (ε (v (u n))) (δ (v (u n))))⁻¹).val) ≤ risk (v (u n)) := by
      filter_upwards [hmem] with n hn
      apply mul_le_mul_right
      exact le_worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val)
        (M (v (u n))) W (T (v (u n))) _ hn
    have hl := liminf_le_liminf hle (by isBoundedDefault) (by isBoundedDefault)
    have hlim := hvlim.comp hu.tendsto_atTop
    exact hl.trans_eq hlim.liminf_eq
  refine ⟨v ∘ u, hv.comp hu, K, ?_, ?_⟩
  · intro h
    exact (hK h).2 (ne_top_of_le_ne_top hfinite (hslice h))
  · exact iSup_le (fun h => ((hK h).1).trans (hslice h))

/-- The original q₀-window form of `prop:ambient-local-limit-restriction`.
The same subsequence gives every real-action weak limit, and the full score-slice
supremum is bounded by the original normalized worst-risk liminf. -/
theorem exists_privacy_q0_ambient_local_limit
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)] [BorelSpace (TangentL1 M₀.centerLaw)]
    (M : ∀ n, EstimatorKernel X n d) (ψ : E p → E d)
    (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hfinite : liminf (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n))^2) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W (M₀.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop ≠ ⊤) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      ∃ K : ProfileKernel κ (TangentL1 M₀.centerLaw) (E d),
        (∀ h : E p,
          let τ : ℕ → ℝ := fun n => dpTau n (ε n) (δ n)
          @Tendsto ℕ (ProbabilityMeasure (E d)) (fun n =>
            (⟨iidOutputLaw ((M (v n)).postprocess
                (centeredScaledReadout (ψ M₀.center) (τ (v n)))
                (centeredScaledReadout_measurable (ψ M₀.center) (τ (v n))))
              (M₀.localLineLaw h (τ (v n))⁻¹), inferInstance⟩ :
              ProbabilityMeasure (E d))) atTop
            (𝓝 (⟨K.kernel (M₀.scoreHalfTangentCoordinate h), K.markov.isProbabilityMeasure _⟩ :
              ProbabilityMeasure (E d)))) ∧
        (⨆ h : E p, ∫⁻ z, quadraticLoss W (J h) z ∂
          K.kernel (M₀.scoreHalfTangentCoordinate h)) ≤
      liminf (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n))^2) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W (M₀.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop := by
  apply M₀.exists_ambient_local_limit_of_finite_risk
    M ψ J hψ W hW ε δ hM hε hδ hτ hκ hκ0 hκ1
    (fun n => M₀.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)
  · intro h
    exact M₀.eventually_localLine_mem_scoreHalfTangentWindow h R
      (fun n => dpTau n (ε n) (δ n)) hR hτ
  · exact hfinite

theorem ambientProfileConstant_le_sequence_liminf
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)] [BorelSpace (TangentL1 M₀.centerLaw)]
    (M : ∀ n, EstimatorKernel X n d) (ψ : E p → E d)
    (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (T : ℕ → Set U)
    (hT : ∀ h : E p, ∀ᶠ n in atTop,
      localParameterLine ⟨M₀.center, M₀.center_mem⟩ h
        (dpTau n (ε n) (δ n))⁻¹ ∈ T n) :
    ambientProfileConstant κ (V := TangentL1 M₀.centerLaw) M₀.scoreHalfTangentCoordinate (fun h => J h) W ≤
      liminf (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n))^2) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W (T n)) atTop := by
  let risk : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n))^2) *
    worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W (T n)
  obtain ⟨v₀, hvlim₀, hv₀⟩ := exists_seq_tendsto_liminf
    (u := risk) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)
  obtain ⟨w, hw, hvw⟩ := strictMono_subseq_of_tendsto_atTop hv₀
  let v := v₀ ∘ w
  have hv : StrictMono v := hvw
  have hvlim : Tendsto (risk ∘ v) atTop (𝓝 (liminf risk atTop)) :=
    hvlim₀.comp hw.tendsto_atTop
  obtain ⟨u, hu, K, hK⟩ := exists_actual_normalized_tangent_profile_kernel_risk_along
    M₀ M ψ J hψ W hW 0 ε δ hM hε hδ hτ hκ hκ0 hκ1 v hv
  apply ambientProfileConstant_le_of_kernel_risk _ _ W K
  intro h
  apply (hK h).trans
  have hmem := (hv.comp hu).tendsto_atTop.eventually (hT h)
  have hle : ∀ᶠ n in atTop,
      ENNReal.ofReal ((dpTau (v (u n)) (ε (v (u n))) (δ (v (u n))))^2) *
        quadraticRisk (M (v (u n)))
          (iidLaw (M₀.localLineLaw h (dpTau (v (u n)) (ε (v (u n))) (δ (v (u n))))⁻¹) (v (u n))) W
          (ψ (localParameterLine ⟨M₀.center, M₀.center_mem⟩ h
            (dpTau (v (u n)) (ε (v (u n))) (δ (v (u n))))⁻¹).val) ≤ risk (v (u n)) := by
    filter_upwards [hmem] with n hn
    apply mul_le_mul_right
    exact le_worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val)
      (M (v (u n))) W (T (v (u n))) _ hn
  have hl := liminf_le_liminf hle (by isBoundedDefault) (by isBoundedDefault)
  have hlim := hvlim.comp hu.tendsto_atTop
  exact hl.trans_eq hlim.liminf_eq
end CentralL1DensityModel
end FormalDP

namespace FormalDP
namespace CentralL1DensityModel
/-- q₀-window privacy-regime lower bound.  The τ² normalization is the one
used by the privacy-regime theorem; `dpSigmaSq` is a variance scale and is
therefore intentionally absent here. -/
theorem ambientProfileConstant_le_privacy_q0_minimax_liminf
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)]
    [BorelSpace (TangentL1 M₀.centerLaw)]
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    {κ : ℝ}
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ambientProfileConstant κ
        (V := TangentL1 M₀.centerLaw)
        M₀.scoreHalfTangentCoordinate (fun h => J h) W ≤
      liminf (fun n => ENNReal.ofReal
          ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val)
          n (ε n) (δ n) W
          (M₀.scoreHalfTangentWindow R
            (fun n => dpTau n (ε n) (δ n)) n)) atTop := by
  let τ : ℕ → ℝ := fun n => dpTau n (ε n) (δ n)
  let T : ℕ → Set U := fun n => M₀.scoreHalfTangentWindow R τ n
  let a : ℕ → ℝ := fun n => (τ n)^2
  let C : ℝ≥0∞ := ambientProfileConstant κ
      (V := TangentL1 M₀.centerLaw)
      M₀.scoreHalfTangentCoordinate (fun h => J h) W
  have hT : ∀ h : E p, ∀ᶠ n in atTop,
      localParameterLine ⟨M₀.center, M₀.center_mem⟩ h (τ n)⁻¹ ∈ T n := by
    intro h
    simpa [T, τ] using
      (M₀.eventually_localLine_mem_scoreHalfTangentWindow h R τ hR hτ)
  apply (approxDPMinimax_liminf_iff_sequences M₀.modelLaw
      (fun θ : U => ψ θ.val) ε δ hε hδ W T a C).mpr
  intro K
  exact M₀.ambientProfileConstant_le_sequence_liminf
    (fun n => (K n).val) ψ J hψ W hW ε δ
    (fun n => (K n).property) hε hδ hτ hκ hκ0 hκ1 T hT

end CentralL1DensityModel
end FormalDP
