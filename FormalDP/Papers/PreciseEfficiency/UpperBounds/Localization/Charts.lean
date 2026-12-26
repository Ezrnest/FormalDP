import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.EfficiencyConstant
import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.UniformContinuity
import FormalDP.Papers.PreciseEfficiency.UpperBounds.Localization.Identification
import FormalDP.Analysis.LocalInverse
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease
import FormalDP.Analysis.Asymptotics

/-!
# Papers / PreciseEfficiency / UpperBounds / Localization / Charts

Finite covers of near-optimal charts allow measurable selection after preliminary localization.
-/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal Matrix.Norms.Elementwise
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The finite relative-risk cover now follows for all β from the original model
assumptions. This discharges the continuity premise of the earlier cover interface;
the inverse-chart balls and compact readout remain a separate construction. -/
theorem exists_finite_unified_risk_cover
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U} (hK : IsCompact K)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset K) (Φ : K → UnitDiameterStatistic X (E p)) (O : K → Set U),
      (∀ j, IsOpen (O j) ∧ j.val ∈ O j ∧
        ContDiffOn ℝ 1 (M.statisticMeanMap (Φ j)) U ∧
        ∀ t ∈ closure (O j) ∩ K,
          (statisticScoreMatrix (M.score t) (Φ j)).det ≠ 0 ∧
          (mixedCovariance (statisticCovarianceMatrix (Φ j)
            (μ.withDensity (fun x => M.density t.val x))) β).PosDef ∧
          M.statisticInverseRisk (Φ j) W β t /
            (unifiedEfficiencyConstant (M.score t) W hβ).toReal ≤ 1 + ε) ∧
      K ⊆ ⋃ j ∈ s, O j :=
  M.exists_finite_relative_risk_cover hC1 hK hW hW0 hβ hI
    (M.unifiedEfficiencyConstant_continuousOn hC1 hW hβ hI hF) hε
end FormalDP.DQMDensityModel
end
end

section

/-! `lem:unified-compact-charts`: actual finite near-optimal inverse charts.
Ambient source closures, C¹ inverses on neighborhoods of closed image balls,
relative risk, and compact globally Lipschitz projected readouts are kept together. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- One actual near-optimal statistic together with the full inverse-chart geometry. -/
structure NearOptimalChart (K : Set (E p)) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (ε : ℝ) where
  statistic : UnitDiameterStatistic X (E p)
  mean_contDiffOn : ContDiffOn ℝ 1 (M.statisticMeanMap statistic) U
  geometry : ClosedBallInverseChart (M.statisticMeanMap statistic) U
  score_nonsingular : ∀ θ : U, θ.val ∈ closure geometry.source ∩ K →
    (statisticScoreMatrix (M.score θ) statistic).det ≠ 0
  covariance_posDef : ∀ θ : U, θ.val ∈ closure geometry.source ∩ K →
    (mixedCovariance (statisticCovarianceMatrix statistic
      (μ.withDensity (fun x => M.density θ.val x))) β).PosDef
  relative_risk_le : ∀ θ : U, θ.val ∈ closure geometry.source ∩ K →
    M.statisticInverseRisk statistic W β θ /
      (unifiedEfficiencyConstant (M.score θ) W hβ).toReal ≤ 1 + ε

/-- Local assembly: the relative-risk neighborhood is shrunk in the ambient space,
then equipped with a genuine C¹ inverse and a projected compact readout. -/
theorem exists_nearOptimal_chart_at
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set (E p)} (θ : U) (hθK : θ.val ∈ K)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hC : ContinuousWithinAt (fun t : U => (unifiedEfficiencyConstant (M.score t) W hβ).toReal)
      (Subtype.val ⁻¹' K) θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : M.NearOptimalChart K W hβ ε, θ.val ∈ c.geometry.source ∧
      c.geometry.center = M.statisticMeanMap c.statistic θ.val := by
  obtain ⟨Φ, O, hOo, hθO, hc, hr⟩ := M.exists_relative_risk_neighborhood
    hC1 θ hW hW0 hβ hI hC hε
  let V : Set (E p) := Subtype.val '' O
  have hVo : IsOpen V := M.open_domain.isOpenMap_subtype_val O hOo
  have hθV : θ.val ∈ V := ⟨θ, hθO, rfl⟩
  have hVU : V ⊆ U := by rintro _ ⟨t, _, rfl⟩; exact t.property
  have hA := (hr θ ⟨subset_closure hθO, hθK⟩).1
  obtain ⟨c, hθc, hcenter⟩ := exists_closedBallInverseChart hVo hθV
    (hc.contDiffAt (M.open_domain.mem_nhds θ.property))
    (scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2))
    (M.statisticMeanMap_hasFDerivAt Φ θ) hA
  have hb (t : U) (ht : t.val ∈ closure c.source ∩ K) :
      (statisticScoreMatrix (M.score t) Φ).det ≠ 0 ∧
      (mixedCovariance (statisticCovarianceMatrix Φ
        (μ.withDensity (fun x => M.density t.val x))) β).PosDef ∧
      M.statisticInverseRisk Φ W β t /
        (unifiedEfficiencyConstant (M.score t) W hβ).toReal ≤ 1 + ε := by
    obtain ⟨u, hu, he⟩ := c.closure_subset ht.1
    have hut : u = t := Subtype.ext he
    subst u
    exact hr t ⟨subset_closure hu, ht.2⟩
  let chart : M.NearOptimalChart K W hβ ε := {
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
theorem exists_finite_nearOptimal_charts
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set (E p)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset K) (c : K → M.NearOptimalChart K W hβ ε),
      s.Nonempty ∧ (∀ j, j.val ∈ (c j).geometry.source) ∧
      K ⊆ ⋃ j ∈ s, (c j).geometry.source := by
  classical
  have hc := M.unifiedEfficiencyConstant_continuousOn hC1 hW hβ hI hF
  have hex (j : K) := M.exists_nearOptimal_chart_at hC1 ⟨j.val, hKU j.property⟩ j.property
    hW hW0 hβ (hI ⟨j.val, hKU j.property⟩ j.property)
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

namespace NearOptimalChart
variable {M} {K : Set (E p)} {W : Matrix (Fin p) (Fin p) ℝ}
    {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {ε : ℝ}
    (c : M.NearOptimalChart K W hβ ε)

/-- The readout follows the literal ball-projection formula and has all global
properties needed to control the complement of the small-noise event. -/
theorem readout_properties :
    LipschitzWith c.geometry.lipschitzConstant c.geometry.readout ∧
    IsCompact (range c.geometry.readout) ∧ (∀ y, c.geometry.readout y ∈ U) ∧
    ∀ θ ∈ closure c.geometry.source,
      c.geometry.readout (M.statisticMeanMap c.statistic θ) = θ :=
  c.geometry.readout_properties

/-- Compact source closure gives a positive noise radius on which projection is
inactive, uniformly over all centers in that closure. -/
theorem exists_uniform_projection_radius : ∃ δ > 0,
    ∀ θ ∈ closure c.geometry.source, ∀ z : E p, ‖z‖ < δ →
      M.statisticMeanMap c.statistic θ + z ∈ Metric.ball c.geometry.center c.geometry.radius ∧
      c.geometry.readout (M.statisticMeanMap c.statistic θ + z) =
        c.geometry.inverse (M.statisticMeanMap c.statistic θ + z) := by
  let S := M.statisticMeanMap c.statistic '' closure c.geometry.source
  have hS : IsCompact S := c.geometry.compact_closure.image_of_continuousOn
    (c.mean_contDiffOn.continuousOn.mono c.geometry.closure_subset)
  have hsub : S ⊆ Metric.ball c.geometry.center c.geometry.radius := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact c.geometry.image_inside_ball hθ
  obtain ⟨δ, hδ, hball⟩ := hS.exists_thickening_subset_open Metric.isOpen_ball hsub
  refine ⟨δ, hδ, ?_⟩
  intro θ hθ z hz
  have hb : M.statisticMeanMap c.statistic θ + z ∈ Metric.ball c.geometry.center c.geometry.radius := by
    apply hball
    apply Metric.mem_thickening_iff.mpr
    refine ⟨M.statisticMeanMap c.statistic θ, ⟨θ, hθ, rfl⟩, ?_⟩
    simpa only [dist_eq_norm, add_sub_cancel_left] using hz
  refine ⟨hb, ?_⟩
  change c.geometry.inverse (compactProjection _ _ _ _) = _
  rw [compactProjection_eq_self (isCompact_closedBall c.geometry.center c.geometry.radius) ⟨c.geometry.center, Metric.mem_closedBall_self c.geometry.radius_pos.le⟩ (convex_closedBall c.geometry.center c.geometry.radius) (Metric.ball_subset_closedBall hb)]

/-- At every source-closure point, the C¹ inverse has exactly the inverse score
matrix as derivative. Right inversion on the image neighborhood handles boundary
points of the source closure as well as its interior. -/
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

/-- Projection leaves the same derivative at the mean, so the actual readout
uses precisely the inverse covariance formula in the risk bound. -/
theorem readout_hasFDerivAt (θ : U) (hθ : θ.val ∈ closure c.geometry.source) :
    HasFDerivAt c.geometry.readout
      ((operatorMatrix p).symm (statisticScoreMatrix (M.score θ) c.statistic)⁻¹)
      (M.statisticMeanMap c.statistic θ.val) := by
  have he : c.geometry.inverse =ᶠ[𝓝 (M.statisticMeanMap c.statistic θ.val)] c.geometry.readout := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (c.geometry.image_inside_ball hθ)] with y hy
    change c.geometry.inverse y = c.geometry.inverse (compactProjection _ _ _ y)
    rw [compactProjection_eq_self (isCompact_closedBall c.geometry.center c.geometry.radius) ⟨c.geometry.center, Metric.mem_closedBall_self c.geometry.radius_pos.le⟩ (convex_closedBall c.geometry.center c.geometry.radius) (Metric.ball_subset_closedBall hy)]
  exact (c.inverse_hasFDerivAt θ hθ).congr_of_eventuallyEq he.symm

/-- The displayed real supremum in `eq:unified-compact-chart-bound`. The chart
intersection is nonempty whenever its base point lies in K. -/
theorem relative_risk_sup_le (hne : (closure c.geometry.source ∩ K).Nonempty) :
    (⨆ θ : {t : U // t.val ∈ closure c.geometry.source ∩ K},
      M.statisticInverseRisk c.statistic W β θ.val /
        (unifiedEfficiencyConstant (M.score θ.val) W hβ).toReal) ≤ 1 + ε := by
  obtain ⟨θ, hθ⟩ := hne
  letI : Nonempty {t : U // t.val ∈ closure c.geometry.source ∩ K} :=
    ⟨⟨⟨θ, c.geometry.closure_subset hθ.1⟩, hθ⟩⟩
  exact ciSup_le (fun θ => c.relative_risk_le θ.val θ.property)
end NearOptimalChart

/-- One common positive radius works for every chart of a finite nonempty family.
This is the projection-inactivity input to `lem:unified-fixed-chart-expansion`. -/
theorem finite_nearOptimal_charts_uniform_projection_radius
    {K : Set (E p)} {W : Matrix (Fin p) (Fin p) ℝ}
    {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {ε : ℝ}
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c : ι → M.NearOptimalChart K W hβ ε) :
    ∃ δ > 0, ∀ j ∈ s, ∀ θ ∈ closure (c j).geometry.source, ∀ z : E p, ‖z‖ < δ →
      M.statisticMeanMap (c j).statistic θ + z ∈ Metric.ball (c j).geometry.center (c j).geometry.radius ∧
      (c j).geometry.readout (M.statisticMeanMap (c j).statistic θ + z) =
        (c j).geometry.inverse (M.statisticMeanMap (c j).statistic θ + z) := by
  classical
  choose r hr hctrl using fun j => (c j).exists_uniform_projection_radius
  refine ⟨s.inf' hs r, by simpa only [Finset.lt_inf'_iff] using (fun j (_ : j ∈ s) => hr j), ?_⟩
  intro j hj θ hθ z hz
  exact hctrl j θ hθ z (hz.trans_le (Finset.inf'_le r hj))
end FormalDP.DQMDensityModel
end

end

section

/-! Measurable robust selection from a finite open cover of a compact set.
This is the chart-selection step of `lem:unified-compact-upper`. -/
noncomputable section
open Set MeasureTheory Metric
namespace FormalDP
variable {p J : ℕ} {K : Set (E p)}

/-- A chart is eligible when every point of K outside it is at least R away.
The universal formulation also handles charts containing all of K. -/
def chartEligible (V : Set (E p)) (R : ℝ) (t : K) : Prop :=
  ∀ θ : {θ : E p | θ ∈ K ∧ θ ∉ V}, R ≤ dist θ.val t.val

theorem isClosed_chartEligible (V : Set (E p)) (R : ℝ) :
    IsClosed {t : K | chartEligible V R t} := by
  unfold chartEligible
  simp only [ofPred_forall]
  exact isClosed_iInter fun θ => isClosed_le continuous_const
    (continuous_const.dist continuous_subtypeVal)

/-- A measurable least eligible index; the eligibility sets may overlap. -/
theorem exists_measurable_first_chart (V : Fin J → Set (E p)) (R : ℝ)
    (hex : ∀ t : K, ∃ j, chartEligible (V j) R t) :
    ∃ j : K → Fin J, Measurable j ∧
      (∀ t, chartEligible (V (j t)) R t) ∧
      ∀ t i, chartEligible (V i) R t → (j t).val ≤ i.val := by
  classical
  let P := fun t : K => fun n : ℕ => ∃ h : n < J, chartEligible (V ⟨n, h⟩) R t
  have hp (t : K) : ∃ n, P t n := by
    obtain ⟨j, hj⟩ := hex t
    exact ⟨j.val, j.isLt, hj⟩
  have hm (n : ℕ) : MeasurableSet {t : K | P t n} := by
    by_cases hn : n < J
    · simpa [P, hn] using
        (isClosed_chartEligible (K := K) (V ⟨n, hn⟩) R).measurableSet
    · simp [P, hn]
  let j := fun t : K => (⟨Nat.find (hp t), (Nat.find_spec (hp t)).choose⟩ : Fin J)
  have hj : Measurable j := by
    apply measurable_to_countable'
    intro i
    have hh := (measurable_find hp hm) (measurableSet_singleton i.val)
    simpa only [j, preimage, mem_singleton_iff, Fin.ext_iff] using hh
  refine ⟨j, hj, ?_, ?_⟩
  · intro t
    exact (Nat.find_spec (hp t)).choose_spec
  · intro t i hi
    exact Nat.find_min' (hp t) ⟨i.isLt, hi⟩

/-- Compact open covers admit a measurable chart choice with one robust radius:
localization error at most r puts the true parameter in the selected chart. -/
theorem exists_robust_measurable_chart_selection (hK : IsCompact K)
    (V : Fin J → Set (E p)) (hV : ∀ j, IsOpen (V j))
    (hcover : K ⊆ ⋃ j, V j) :
    ∃ r > 0, ∃ j : K → Fin J, Measurable j ∧
      (∀ t, chartEligible (V (j t)) (2 * r) t) ∧
      (∀ t i, chartEligible (V i) (2 * r) t → (j t).val ≤ i.val) ∧
      ∀ t : K, ∀ θ ∈ K, dist θ t.val ≤ r → θ ∈ V (j t) := by
  obtain ⟨δ, hδ, hc⟩ := lebesgue_number_lemma_of_metric hK hV hcover
  have he : ∀ t : K, ∃ j, chartEligible (V j) (2 * (δ / 2)) t := by
    intro t
    obtain ⟨j, hj⟩ := hc t.val t.property
    refine ⟨j, fun θ => ?_⟩
    have hh : δ ≤ dist θ.val t.val := by
      by_contra hn
      exact θ.property.2 (hj (show θ.val ∈ ball t.val δ from lt_of_not_ge hn))
    linarith
  obtain ⟨j, hj, hel, hmin⟩ := exists_measurable_first_chart V (2 * (δ / 2)) he
  refine ⟨δ / 2, half_pos hδ, j, hj, hel, hmin, ?_⟩
  intro t θ hθ hd
  by_contra hn
  have hh := hel t ⟨θ, hθ, hn⟩
  dsimp at hh
  linarith
end FormalDP
end

end

section

/-! Uniform probability rates for the actual private preliminary estimator.
Manuscript: `lem:private-localization`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace FormalDP

/-- Deterministic localization transfers the actual release tail to the
postprocessed estimator's failure probability. -/
theorem preliminary_error_le_noise_tail
    {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {p d n : ℕ} (Φ : UnitDiameterStatistic X (E d)) (F : E d → E p) (hF : Measurable F)
    (ρ : ℝ) (θ : E p) (r δ : ℝ)
    (hloc : ∀ y, ‖y - ∫ x, Φ.toFun x ∂P‖ < δ → dist (F y) θ < r) :
    (iidOutputLaw ((gaussianEmpiricalMean Φ n ρ).postprocess F hF) P).real
      {z | r < dist z θ} ≤
    (iidOutputLaw (gaussianEmpiricalMean Φ n ρ) P).real
      {y | δ ≤ ‖y - ∫ x, Φ.toFun x ∂P‖} := by
  have he : iidOutputLaw ((gaussianEmpiricalMean Φ n ρ).postprocess F hF) P =
      (iidOutputLaw (gaussianEmpiricalMean Φ n ρ) P).map F :=
    (Measure.map_comp _ _ hF).symm
  have hset : MeasurableSet {z : E p | r < dist z θ} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [he, measureReal_def, Measure.map_apply hF hset]
  apply measureReal_mono (μ := iidOutputLaw (gaussianEmpiricalMean Φ n ρ) P)
  intro y hy
  change r < dist (F y) θ at hy
  by_contra hn
  have hh := hloc y (lt_of_not_ge hn)
  exact (not_lt_of_ge hh.le) hy

/-- Super-logarithmic sampling and privacy resources yield the manuscript's
uniform o(a⁻²) error rate for a fixed uniformly localizing readout. -/
theorem private_preliminary_uniform_rate
    {X Θ : Type*} [MeasurableSpace X] [Nonempty Θ]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    {p d : ℕ} (target : Θ → E p) (Φ : UnitDiameterStatistic X (E d))
    (F : E d → E p) (hF : Measurable F)
    (r δ : ℝ) (hδ : 0 < δ)
    (hloc : ∀ θ y, ‖y - ∫ x, Φ.toFun x ∂P θ‖ < δ → dist (F y) (target θ) < r)
    (a : ℕ → ℝ) (m : ℕ → ℕ) (ρ : ℕ → ℝ)
    (ha : Tendsto a atTop atTop) (hρ : ∀ n, 0 < ρ n)
    (hm : Tendsto (fun n => (m n : ℝ) / Real.log (a n)) atTop atTop)
    (hb : Tendsto (fun n => ((m n : ℝ)^2 * ρ n) / Real.log (a n)) atTop atTop) :
    Tendsto (fun n => (a n)^2 * ⨆ θ,
      (iidOutputLaw ((gaussianEmpiricalMean Φ (m n) (ρ n)).postprocess F hF) (P θ)).real
        {z | r < dist z (target θ)}) atTop (𝓝 0) := by
  let q := δ / 2 / ((d : ℝ) + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  let err := fun n θ =>
    (iidOutputLaw ((gaussianEmpiricalMean Φ (m n) (ρ n)).postprocess F hF) (P θ)).real
      {z | r < dist z (target θ)}
  have hbounded (n) : BddAbove (range (err n)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ, rfl⟩
    simp [err]
  have hnonneg (n) : 0 ≤ ⨆ θ, err n θ :=
    (show 0 ≤ err n (Classical.choice inferInstance) from measureReal_nonneg).trans
      (le_ciSup (hbounded n) _)
  have hmpos : ∀ᶠ n in atTop, 0 < m n := by
    filter_upwards [(Real.tendsto_log_atTop.comp ha).eventually_gt_atTop 0,
      hm.eventually_gt_atTop 0] with n hln hmn
    have hh := (lt_div_iff₀ hln).mp hmn
    have hh' : (0 : ℝ) < m n := by simpa using hh
    exact_mod_cast hh'
  have htail : ∀ᶠ n in atTop, (⨆ θ, err n θ) ≤
      2 * (d : ℝ) * Real.exp (-(q^2 / 2) * (m n : ℝ)) +
      2 * (d : ℝ) * Real.exp (-q^2 * ((m n : ℝ)^2 * ρ n)) := by
    filter_upwards [hmpos] with n hn
    apply ciSup_le
    intro θ
    exact (preliminary_error_le_noise_tail Φ F hF (ρ n) (target θ) r δ (hloc θ)).trans
      (gaussianEmpiricalMean_noise_tail Φ hn (hρ n) hδ)
  have h1 := localization_exponential_decay a (fun n => (m n : ℝ)) ha hm
    (show 0 < q^2 / 2 by positivity)
  have h2 := localization_exponential_decay a (fun n => (m n : ℝ)^2 * ρ n) ha hb
    (show 0 < q^2 by positivity)
  have hlim := (h1.const_mul (2 * (d : ℝ))).add (h2.const_mul (2 * (d : ℝ)))
  have hlim' : Tendsto (fun n => (a n)^2 *
      (2 * (d : ℝ) * Real.exp (-(q^2 / 2) * (m n : ℝ)) +
       2 * (d : ℝ) * Real.exp (-q^2 * ((m n : ℝ)^2 * ρ n)))) atTop (𝓝 0) := by
    convert hlim using 1
    · funext n; ring
    · simp
  exact squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (sq_nonneg _) (hnonneg n))
    (htail.mono fun n hn => mul_le_mul_of_nonneg_left hn (sq_nonneg _)) hlim'

/-- Fixed-identifier localization: no DQM or Fisher assumptions are needed
once the actual mean map is continuous and injective on the compact set. -/
theorem exists_private_localization_of_identifier
    {X : Type*} [MeasurableSpace X] {p d : ℕ}
    (P : E p → Measure X) {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ)) (Φ : UnitDiameterStatistic X (E d))
    (hc : ContinuousOn (fun θ => ∫ x, Φ.toFun x ∂P θ) K)
    (hi : InjOn (fun θ => ∫ x, Φ.toFun x ∂P θ) K) :
    ∃ F : E d → E p, ∃ hF : Measurable F,
      (∀ y, F y ∈ K) ∧
      (∀ y, ∀ θ ∈ K, dist y (∫ x, Φ.toFun x ∂P (F y)) ≤
        dist y (∫ x, Φ.toFun x ∂P θ)) ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
        IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hF) ρ) ∧
      ∀ (a : ℕ → ℝ) (m : ℕ → ℕ) (ρ : ℕ → ℝ),
        Tendsto a atTop atTop → (∀ n, 0 < ρ n) →
        Tendsto (fun n => (m n : ℝ) / Real.log (a n)) atTop atTop →
        Tendsto (fun n => ((m n : ℝ)^2 * ρ n) / Real.log (a n)) atTop atTop →
        ∀ r : ℝ, 0 < r →
        Tendsto (fun n => (a n)^2 * ⨆ θ : K,
          (iidOutputLaw ((gaussianEmpiricalMean Φ (m n) (ρ n)).postprocess F hF) (P θ.val)).real
            {z | r < dist z θ.val}) atTop (𝓝 0) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := hne.to_subtype
  letI (θ : K) : IsProbabilityMeasure (P θ.val) := hP θ.val θ.property
  obtain ⟨f, hf, hmin⟩ := exists_measurable_closest_mean
    (fun θ : K => ∫ x, Φ.toFun x ∂P θ.val) hc.restrict
  let F : E d → E p := fun y => (f y).val
  have hF : Measurable F := measurable_subtypeVal.comp hf
  have hFK (y) : F y ∈ K := (f y).property
  have hopt (y) (θ) (hθ : θ ∈ K) :
      dist y (∫ x, Φ.toFun x ∂P (F y)) ≤ dist y (∫ x, Φ.toFun x ∂P θ) := hmin y ⟨θ, hθ⟩
  refine ⟨F, hF, hFK, hopt, ?_, ?_⟩
  · intro n ρ hρ
    exact gaussianEmpiricalMean_postprocess_isZCDP Φ n ρ hρ F hF
  · intro a m ρ ha hρ hm hb r hr
    obtain ⟨δ, hδ, hloc⟩ := compact_identifier_minimizer_localizes hK hc hi hr
    apply private_preliminary_uniform_rate (fun θ : K => P θ.val)
      (fun θ : K => θ.val) Φ F hF r δ hδ ?_ a m ρ ha hρ hm hb
    intro θ y hy
    exact hloc θ.val θ.property y (F y) (hFK y) (hopt y) (by simpa only [dist_eq_norm] using hy)

/-- The same compact identifier and actual localization law satisfy GDP,
with their full uniform localization rate unchanged. -/
theorem exists_gdp_localization_of_identifier
    {X : Type*} [MeasurableSpace X] {p d : ℕ}
    (P : E p → Measure X) {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ)) (Φ : UnitDiameterStatistic X (E d))
    (hc : ContinuousOn (fun θ => ∫ x, Φ.toFun x ∂P θ) K)
    (hi : InjOn (fun θ => ∫ x, Φ.toFun x ∂P θ) K) :
    ∃ F : E d → E p, ∃ hF : Measurable F,
      (∀ y, F y ∈ K) ∧
      (∀ y, ∀ θ ∈ K, dist y (∫ x, Φ.toFun x ∂P (F y)) ≤
        dist y (∫ x, Φ.toFun x ∂P θ)) ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
        IsGDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hF) (Real.sqrt (2 * ρ))) ∧
      ∀ (a : ℕ → ℝ) (m : ℕ → ℕ) (ρ : ℕ → ℝ),
        Tendsto a atTop atTop → (∀ n, 0 < ρ n) →
        Tendsto (fun n => (m n : ℝ) / Real.log (a n)) atTop atTop →
        Tendsto (fun n => ((m n : ℝ)^2 * ρ n) / Real.log (a n)) atTop atTop →
        ∀ r : ℝ, 0 < r →
        Tendsto (fun n => (a n)^2 * ⨆ θ : K,
          (iidOutputLaw ((gaussianEmpiricalMean Φ (m n) (ρ n)).postprocess F hF) (P θ.val)).real
            {z | r < dist z θ.val}) atTop (𝓝 0) := by
  obtain ⟨F, hF, hFK, hopt, _, hrate⟩ :=
    exists_private_localization_of_identifier P hK hne hP Φ hc hi
  refine ⟨F, hF, hFK, hopt, ?_, hrate⟩
  intro n ρ hρ
  exact (gaussianEmpiricalMean_isGDP_sqrt Φ n ρ hρ).postprocess _ F hF

/-- The actual model admits one bounded-statistic exact-argmin preliminary
estimator with the manuscript's uniform localization rate for every admissible
resource sequence. The same construction is selected before all sequences. -/
theorem DQMDensityModel.exists_private_localization
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K →
      (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K) :
    ∃ d : ℕ, ∃ Φ : UnitDiameterStatistic X (E d), ∃ F : E d → E p, ∃ hF : Measurable F,
      (∀ y, F y ∈ K) ∧
      (∀ y, ∀ θ ∈ K, dist y (M.statisticMeanMap Φ (F y)) ≤
        dist y (M.statisticMeanMap Φ θ)) ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
        IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hF) ρ) ∧
      ∀ (a : ℕ → ℝ) (m : ℕ → ℕ) (ρ : ℕ → ℝ),
        Tendsto a atTop atTop → (∀ n, 0 < ρ n) →
        Tendsto (fun n => (m n : ℝ) / Real.log (a n)) atTop atTop →
        Tendsto (fun n => ((m n : ℝ)^2 * ρ n) / Real.log (a n)) atTop atTop →
        ∀ r : ℝ, 0 < r →
        Tendsto (fun n => (a n)^2 * ⨆ θ : K,
          (iidOutputLaw ((gaussianEmpiricalMean Φ (m n) (ρ n)).postprocess F hF)
            (μ.withDensity (fun x => M.density θ.val x))).real
            {z | r < dist z θ.val}) atTop (𝓝 0) := by
  classical
  letI : Nonempty K := hne.to_subtype
  letI (θ : K) : IsProbabilityMeasure (μ.withDensity (fun x => M.density θ.val x)) :=
    M.probability ⟨θ.val, hKU θ.property⟩
  obtain ⟨d, Φ, F, hF, _, _, _, hFK, hmin, hp, hloc⟩ :=
    M.exists_private_preliminary_estimator hC1 hK hne hKU hI hid
  refine ⟨d, Φ, F, hF, hFK, hmin, hp, ?_⟩
  intro a m ρ ha hρ hm hb r hr
  obtain ⟨δ, hδ, hδloc⟩ := hloc r hr
  apply private_preliminary_uniform_rate
    (fun θ : K => μ.withDensity (fun x => M.density θ.val x))
    (fun θ : K => θ.val) Φ F hF r δ hδ ?_ a m ρ ha hρ hm hb
  intro θ y hy
  exact hδloc θ.val θ.property y (by simpa only [dist_eq_norm, DQMDensityModel.statisticMeanMap] using hy)

end FormalDP
end

end
