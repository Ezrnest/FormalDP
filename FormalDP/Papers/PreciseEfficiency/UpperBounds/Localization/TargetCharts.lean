import FormalDP.Papers.PreciseEfficiency.UpperBounds.Localization.Charts

/-! # Near-optimal charts for a varying target loss
The inverse image is confined to a prescribed open neighborhood N. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

structure VaryingWeightChart (K : Set (E p)) (W : U → Matrix (Fin p) (Fin p) ℝ) (N : Set (E p))
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (ε : ℝ) where
  statistic : UnitDiameterStatistic X (E p)
  mean_contDiffOn : ContDiffOn ℝ 1 (M.statisticMeanMap statistic) U
  geometry : ClosedBallInverseChart (M.statisticMeanMap statistic) (U ∩ N)
  score_nonsingular : ∀ θ : U, θ.val ∈ closure geometry.source ∩ K →
    (statisticScoreMatrix (M.score θ) statistic).det ≠ 0
  covariance_posDef : ∀ θ : U, θ.val ∈ closure geometry.source ∩ K →
    (mixedCovariance (statisticCovarianceMatrix statistic
      (μ.withDensity (fun x => M.density θ.val x))) β).PosDef
  relative_risk_le : ∀ θ : U, θ.val ∈ closure geometry.source ∩ K →
    M.statisticInverseRisk statistic (W θ) β θ /
      (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal ≤ 1 + ε

/-- Local assembly: the relative-risk neighborhood is shrunk in the ambient space,
then equipped with a genuine C¹ inverse and a projected compact readout. -/
theorem exists_varyingWeight_chart_at
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set (E p)} (θ : U) (hθK : θ.val ∈ K)
    (W : U → Matrix (Fin p) (Fin p) ℝ) (hW : ∀ t, (W t).PosSemidef)
    (N : Set (E p)) (hN : IsOpen N) (hKN : K ⊆ N)
    (hW0 : ∀ t : U, t.val ∈ K → W t ≠ 0)
    (hcW : ∀ t : U, t.val ∈ K → ContinuousAt W t)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hC : ContinuousWithinAt (fun t : U => (unifiedEfficiencyConstant (M.score t) (W t) hβ).toReal)
      (Subtype.val ⁻¹' K) θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : M.VaryingWeightChart K W N hβ ε, θ.val ∈ c.geometry.source ∧
      c.geometry.center = M.statisticMeanMap c.statistic θ.val := by
  obtain ⟨Φ, O, hOo, hθO, hc, hr⟩ := M.exists_varyingWeight_relative_risk_neighborhood
    hC1 θ W (hW θ) (hW0 θ hθK) (hcW θ hθK) hβ hI hC hε
  let V : Set (E p) := (Subtype.val '' O) ∩ N
  have hVo : IsOpen V := (M.open_domain.isOpenMap_subtype_val O hOo).inter hN
  have hθV : θ.val ∈ V := ⟨⟨θ, hθO, rfl⟩, hKN hθK⟩
  have hVU : V ⊆ U ∩ N := by
    rintro _ ⟨⟨t, _, rfl⟩, ht⟩
    exact ⟨t.property,ht⟩
  have hA := (hr θ ⟨subset_closure hθO, hθK⟩).1
  obtain ⟨c, hθc, hcenter⟩ := exists_closedBallInverseChart hVo hθV
    (hc.contDiffAt (M.open_domain.mem_nhds θ.property))
    (scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2))
    (M.statisticMeanMap_hasFDerivAt Φ θ) hA
  have hb (t : U) (ht : t.val ∈ closure c.source ∩ K) :
      (statisticScoreMatrix (M.score t) Φ).det ≠ 0 ∧
      (mixedCovariance (statisticCovarianceMatrix Φ
        (μ.withDensity (fun x => M.density t.val x))) β).PosDef ∧
      M.statisticInverseRisk Φ (W t) β t /
        (unifiedEfficiencyConstant (M.score t) (W t) hβ).toReal ≤ 1 + ε := by
    obtain ⟨u, hu, he⟩ := (c.closure_subset ht.1).1
    have hut : u = t := Subtype.ext he
    subst u
    exact hr t ⟨subset_closure hu, ht.2⟩
  let chart : M.VaryingWeightChart K W N hβ ε := {
    statistic := Φ
    mean_contDiffOn := hc
    geometry := c.enlarge hVU
    score_nonsingular := fun t ht => (hb t ht).1
    covariance_posDef := fun t ht => (hb t ht).2.1
    relative_risk_le := fun t ht => (hb t ht).2.2 }
  exact ⟨chart, hθc, hcenter⟩

/-- Complete finite near-optimal charts from the original model assumptions.
Only β=1 requires Fisher continuity. All source closures are ambient Euclidean
closures contained in U; every chart has a compact globally Lipschitz readout. -/
theorem exists_finite_varyingWeight_charts
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set (E p)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U)
    (W : U → Matrix (Fin p) (Fin p) ℝ) (hW : ∀ t, (W t).PosSemidef)
    (N : Set (E p)) (hN : IsOpen N) (hKN : K ⊆ N)
    (hW0 : ∀ t : U, t.val ∈ K → W t ≠ 0)
    (hcW : ∀ t : U, t.val ∈ K → ContinuousAt W t)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset K) (c : K → M.VaryingWeightChart K W N hβ ε),
      s.Nonempty ∧ (∀ j, j.val ∈ (c j).geometry.source) ∧
      K ⊆ ⋃ j ∈ s, (c j).geometry.source := by
  classical
  have hc := M.unifiedEfficiencyConstant_varyingWeight_continuousOn hC1 W hW hcW hβ hI hF
  have hex (j : K) := M.exists_varyingWeight_chart_at hC1 ⟨j.val, hKU j.property⟩ j.property
    W hW N hN hKN hW0 hcW hβ (hI ⟨j.val, hKU j.property⟩ j.property)
    (hc ⟨j.val, hKU j.property⟩ j.property) hε
  choose c hbase hcenter using hex
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun j => (c j).geometry.source)
    (fun j => (c j).geometry.open_source)
    (by intro x hx; exact mem_iUnion.mpr ⟨⟨x, hx⟩, hbase ⟨x, hx⟩⟩)
  have hsn : s.Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    obtain ⟨j, hj, _⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨j, hj⟩
  exact ⟨s, c, hsn, hbase, hs⟩


/-- Finite target charts under exactly the C¹-neighborhood condition: both the
source closure and the entire inverse image lie inside that neighborhood. -/
theorem exists_finite_target_charts {d : ℕ}
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K N : Set (E p)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U)
    (hN : IsOpen N) (hKN : K ⊆ N) (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (hD : ∀ θ ∈ K, fderiv ℝ ψ θ ≠ 0)
    {W : E d →L[ℝ] E d} (hW : PositiveDefinite W)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset K) (c : K → M.VaryingWeightChart K
      (fun θ : U => operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) W)) N hβ ε),
      s.Nonempty ∧ (∀ j, j.val ∈ (c j).geometry.source) ∧
      K ⊆ ⋃ j ∈ s, (c j).geometry.source := by
  have hWp : PositiveSemidefinite W :=
    (operatorMatrix_posSemidef_iff W).mp (((operatorMatrix_posDef_iff W).mpr hW).posSemidef)
  apply M.exists_finite_varyingWeight_charts hC1 hK hKne hKU _
    (fun θ => (operatorMatrix_posSemidef_iff _).mpr
      (pullbackWeight_positiveSemidefinite (fderiv ℝ ψ θ.val) hWp)) N hN hKN _ _ hβ hI hF hε
  · intro θ hθ he
    apply hD θ.val hθ
    apply (pullbackWeight_eq_zero_iff _ hW).mp
    exact (operatorMatrix p).injective (by simpa using he)
  · intro θ hθ
    have hdf : ContinuousAt (fderiv ℝ ψ) θ.val :=
      ((hψ.continuousOn_fderiv_of_isOpen hN (by norm_num)) θ.val (hKN hθ)).continuousAt
        (hN.mem_nhds (hKN hθ))
    have hb : ContinuousAt (fun t : U => fderiv ℝ ψ t.val) θ :=
      hdf.comp (f := Subtype.val) continuous_subtype_val.continuousAt
    have hp : ContinuousAt (fun t : U => pullbackWeight (fderiv ℝ ψ t.val) W) θ := by
      convert! (continuous_pullbackWeight (p := p) (m := d)).continuousAt.comp
        (f := fun t : U => (fderiv ℝ ψ t.val,W)) (hb.prodMk continuousAt_const) using 1
    exact (operatorMatrix p).continuous.continuousAt.comp
      (f := fun t : U => pullbackWeight (fderiv ℝ ψ t.val) W) hp

namespace VaryingWeightChart
variable {M} {K N : Set (E p)} {V : U → Matrix (Fin p) (Fin p) ℝ}
    {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {ε : ℝ} (c : M.VaryingWeightChart K V N hβ ε)

/-- The actual inverse derivative is the inverse score matrix, including source boundary points. -/
theorem inverse_hasFDerivAt (θ : U) (hθ : θ.val ∈ closure c.geometry.source) :
    HasFDerivAt c.geometry.inverse
      ((operatorMatrix p).symm (statisticScoreMatrix (M.score θ) c.statistic)⁻¹)
      (M.statisticMeanMap c.statistic θ.val) := by
  let g := M.statisticMeanMap c.statistic
  let y := g θ.val
  let Ψ := c.geometry.inverse
  let A := scoreOperator (M.score θ) c.statistic.toFun (c.statistic.memLp _ 2)
  let B := fderiv ℝ Ψ y
  have hy : y ∈ c.geometry.inverseDomain := c.geometry.ball_subset_domain
    (Metric.ball_subset_closedBall (c.geometry.image_inside_ball hθ))
  have hi : ContDiffAt ℝ 1 Ψ y := c.geometry.inverse_contDiffOn.contDiffAt
    (c.geometry.open_inverseDomain.mem_nhds hy)
  have hB : HasFDerivAt Ψ B y := (hi.differentiableAt (by norm_num)).hasFDerivAt
  have hA : HasFDerivAt g A (Ψ y) := by
    change HasFDerivAt g A (c.geometry.inverse (g θ.val))
    rw [c.geometry.left_inverse θ.val hθ]
    exact M.statisticMeanMap_hasFDerivAt c.statistic θ
  have he : g ∘ Ψ =ᶠ[𝓝 y] id := by
    filter_upwards [c.geometry.open_inverseDomain.mem_nhds hy] with z hz
    exact c.geometry.right_inverse z hz
  have hcomp : HasFDerivAt id (A.comp B) y := (hA.comp y hB).congr_of_eventuallyEq he.symm
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (E p) := hcomp.unique (hasFDerivAt_id y)
  have hmat : operatorMatrix p A * operatorMatrix p B = 1 := by
    rw [← operatorMatrix_comp, hAB]
    change LinearMap.toMatrix _ _ LinearMap.id = 1
    exact LinearMap.toMatrix_id _
  have hBinv : B = (operatorMatrix p).symm (statisticScoreMatrix (M.score θ) c.statistic)⁻¹ := by
    apply (operatorMatrix p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (Matrix.inv_eq_right_inv hmat).symm
  simpa only [hBinv] using hB

/-- An actual target estimator using only target regularity on N. -/
def targetEstimator {d : ℕ} (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (n : ℕ) (ρ : ℝ) : Mechanism X (E d) n :=
  (gaussianEmpiricalMean c.statistic n ρ).postprocess (c.geometry.targetReadout ψ)
    (c.geometry.targetReadout_properties (hψ.mono inter_subset_right)).choose_spec.1.continuous.measurable

theorem targetEstimator_isZCDP {d : ℕ} (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : IsZCDP (c.targetEstimator ψ hψ n ρ) ρ :=
  gaussianEmpiricalMean_postprocess_isZCDP c.statistic n ρ hρ (c.geometry.targetReadout ψ)
    (c.geometry.targetReadout_properties (hψ.mono inter_subset_right)).choose_spec.1.continuous.measurable

/-- The existing varying-weight target estimator also has its GDP guarantee. -/
theorem targetEstimator_isGDP {d : ℕ} (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsGDP (c.targetEstimator ψ hψ n ρ) (Real.sqrt (2 * ρ)) :=
  (gaussianEmpiricalMean_isGDP_sqrt c.statistic n ρ hρ).postprocess _ (c.geometry.targetReadout ψ)
    (c.geometry.targetReadout_properties (hψ.mono inter_subset_right)).choose_spec.1.continuous.measurable

end VaryingWeightChart

end FormalDP.DQMDensityModel
end
