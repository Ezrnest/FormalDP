import FormalDP.Papers.PreciseEfficiency.UpperBounds.UniformRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.Localization.TwoStage
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Privacy.ApproximateDP
import FormalDP.Papers.PreciseEfficiency.Setup.CompactRisk
import FormalDP.Analysis.Asymptotics

/-!
# Papers / PreciseEfficiency / UpperBounds / Localization / CompactUpper

Sample splitting and chart selection give uniform risk bounds on compact parameter sets.
-/

section

/-! Fixed-accuracy compact two-stage construction from the original model.
This bundles the actual charts, Gaussian identifier, and measurable selector;
initial total-size fallback and final diagonalization are separate. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Complete deterministic design data for a fixed-accuracy two-stage estimator. -/
structure CompactChartPlan (K : Set (E p)) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (η : ℝ) where
  chartCount : ℕ
  charts : Fin chartCount → M.NearOptimalChart K W hβ η
  dimension : ℕ
  identifier : UnitDiameterStatistic X (E dimension)
  preliminaryReadout : E dimension → K
  measurable_preliminary : Measurable preliminaryReadout
  selector : K → Fin chartCount
  measurable_selector : Measurable selector

variable {M} {K : Set (E p)} {W : Matrix (Fin p) (Fin p) ℝ}
    {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}

/-- Actual allocated estimator on its two blocks. Their sizes sum to n eventually. -/
def CompactChartPlan.estimator (P : M.CompactChartPlan K W hβ η) (ρ : ℕ → ℝ) (n : ℕ) :
    EstimatorKernel X (preliminarySamples ρ n + secondStageSamples ρ n) p :=
  gaussianTwoStageChartEstimator P.identifier P.preliminaryReadout P.measurable_preliminary P.charts
    (preliminaryBudget ρ n) (secondStageBudget ρ n) P.selector P.measurable_selector

/-- Every such plan is private at the total budget once the resource split is
valid; the all-input privacy guarantee is independent of risk arguments. -/
theorem CompactChartPlan.estimator_eventually_isZCDP
    (P : M.CompactChartPlan K W hβ η) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hvalid : ∀ᶠ n in atTop, 0 < secondStageBudget ρ n) :
    ∀ᶠ n in atTop, IsZCDP (P.estimator ρ n) (ρ n) := by
  filter_upwards [hvalid] with n hn
  have hh := gaussianTwoStageChartEstimator_isZCDP P.identifier P.preliminaryReadout
    P.measurable_preliminary P.charts (preliminaryBudget_pos ρ hρ n) hn
    P.selector P.measurable_selector (n₁ := preliminarySamples ρ n) (n₂ := secondStageSamples ρ n)
  simpa only [CompactChartPlan.estimator, secondStageBudget, add_sub_cancel] using hh

/-- The same allocated plan has GDP at the total original budget. -/
theorem CompactChartPlan.estimator_eventually_isGDP
    (P : M.CompactChartPlan K W hβ η) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hvalid : ∀ᶠ n in atTop, 0 < secondStageBudget ρ n) :
    ∀ᶠ n in atTop, IsGDP (P.estimator ρ n) (Real.sqrt (2 * ρ n)) := by
  filter_upwards [hvalid] with n hn
  have hh := gaussianTwoStageChartEstimator_isGDP P.identifier P.preliminaryReadout
    P.measurable_preliminary P.charts (preliminaryBudget_pos ρ hρ n) hn
    P.selector P.measurable_selector (n₁ := preliminarySamples ρ n) (n₂ := secondStageSamples ρ n)
  simpa only [CompactChartPlan.estimator, secondStageBudget, add_sub_cancel] using hh

/-- For every fixed accuracy, the original compact model assumptions produce
an actual allocated Gaussian plan with maximal relative-risk limsup ≤ 1+η. -/
theorem exists_allocated_compact_plan
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (L : E p →L[ℝ] E p) (hL : PositiveSemidefinite L)
    (hW : W.PosSemidef) (hW0 : W ≠ 0) (hLW : operatorMatrix p L = W)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β))
    (hη : 0 < η) :
    ∃ P : M.CompactChartPlan K W hβ η,
      (∀ᶠ n in atTop, IsZCDP (P.estimator ρ n) (ρ n)) ∧
      limsup (fun n : ℕ => ⨆ θ : {θ : U | θ.val ∈ K},
        ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) *
          (unifiedEfficiencyConstant (M.score θ.val) W hβ).toReal)⁻¹) *
          (∫⁻ y, quadraticLoss L θ.val.val y ∂iidOutputLaw (P.estimator ρ n)
            (μ.withDensity (fun x => M.density θ.val.val x)))) atTop ≤ ENNReal.ofReal (1 + η) := by
  classical
  obtain ⟨s, c, _, _, hcover⟩ := M.exists_finite_nearOptimal_charts hC1 hK hne hKU hW hW0 hβ hI hF hη
  let e := (Fintype.equivFin s).symm
  let charts := fun i : Fin (Fintype.card s) => c (e i).val
  have hcov : K ⊆ ⋃ i, (charts i).geometry.source := by
    intro θ hθ
    obtain ⟨t, ht, hmem⟩ := mem_iUnion₂.mp (hcover hθ)
    refine mem_iUnion.mpr ⟨e.symm ⟨t, ht⟩, ?_⟩
    change θ ∈ (c (e (e.symm ⟨t, ht⟩)).val).geometry.source
    rw [e.apply_symm_apply]
    exact hmem
  obtain ⟨r, hr, j, hj, _, _, hloc⟩ := exists_robust_measurable_chart_selection hK
    (fun i => (charts i).geometry.source) (fun i => (charts i).geometry.open_source) hcov
  obtain ⟨d, Φ, F, hFm, _, htail⟩ := M.exists_allocated_private_localization hC1 hK hne hKU hI hid ρ hρ hb
  let P : M.CompactChartPlan K W hβ η := ⟨_, charts, d, Φ, F, hFm, j, hj⟩
  obtain ⟨hvalid, hs₂, hβ₂, hratio⟩ := allocated_secondStage_resources ρ hρ hb hshare
  refine ⟨P, P.estimator_eventually_isZCDP ρ hρ (hvalid.mono fun n hn => hn.2.1), ?_⟩
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have heq : Subtype.val '' (Subtype.val ⁻¹' K : Set U) = K := by
      ext θ
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro ht; exact ⟨⟨θ, hKU ht⟩, ht, rfl⟩
    rwa [heq]
  have hne' : (Subtype.val ⁻¹' K : Set U).Nonempty := by
    obtain ⟨θ, hθ⟩ := hne
    exact ⟨⟨θ, hKU hθ⟩, hθ⟩
  obtain ⟨a, _, b, _, hpos, hbounds⟩ := M.unifiedEfficiencyConstant_compact_bounds hC1 hK' hne'
    hW hW0 hβ hI hF
  have hspos : ∀ᶠ n : ℕ in atTop, 0 < commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hρn := hρ n
    unfold commonVarianceScale
    positivity
  exact nearOptimal_twoStage_relativeRisk_limsup hK charts (preliminarySamples ρ) (secondStageSamples ρ)
    (fun n => (gaussianEmpiricalMean Φ (preliminarySamples ρ n) (preliminaryBudget ρ n)).postprocess F hFm)
    (secondStageBudget ρ) j hj r (fun θ hθ t ht => hloc t θ hθ ht) L hL hLW hη.le hpos
    (fun θ hθ => (hbounds θ hθ).1)
    (fun n : ℕ => commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) hspos
    (hvalid.mono fun n hn => hn.1) (hvalid.mono fun n hn => hn.2.1) hs₂ hβ₂ hratio (htail r hr)
end FormalDP.DQMDensityModel
end

end

section

/-! All-index n-record estimators from allocated compact plans. Initial invalid
splits use a fixed output; eventually the actual two-stage Gaussian law is retained. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem Mechanism.castSize_isZCDP {m n : ℕ} (Q : Mechanism X Y m) (h : m = n)
    {ρ : ℝ} (hQ : IsZCDP Q ρ) : IsZCDP (Q.castSize h) ρ := by
  subst n
  exact hQ

theorem Mechanism.castSize_isGDP {m n : ℕ} (Q : Mechanism X Y m) (h : m = n)
    {b : ℝ} (hQ : IsGDP Q b) : IsGDP (Q.castSize h) b := by
  subst n
  exact hQ

namespace DQMDensityModel.CompactChartPlan
variable {μ : Measure X} {p : ℕ} {U : Set (E p)} {M : DQMDensityModel μ U}
    {K : Set (E p)} {W : Matrix (Fin p) (Fin p) ℝ}
    {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}

/-- An n-record estimator at every index; valid splits use the actual allocated
plan and invalid initial splits use the chosen fixed point. -/
def totalEstimator (P : M.CompactChartPlan K W hβ η) (ρ : ℕ → ℝ) (θ₀ : E p) (n : ℕ) :
    EstimatorKernel X n p :=
  if h : preliminarySamples ρ n + secondStageSamples ρ n = n ∧ 0 < secondStageBudget ρ n then
    (P.estimator ρ n).castSize h.1
  else Mechanism.deterministic (fun _ => θ₀) measurable_const

/-- Every index satisfies the prescribed total privacy budget, including all
initial fallback indices. -/
theorem totalEstimator_isZCDP (P : M.CompactChartPlan K W hβ η)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (θ₀ : E p) (n : ℕ) :
    IsZCDP (P.totalEstimator ρ θ₀ n) (ρ n) := by
  unfold totalEstimator
  split_ifs with h
  · apply Mechanism.castSize_isZCDP
    have hh := gaussianTwoStageChartEstimator_isZCDP P.identifier P.preliminaryReadout
      P.measurable_preliminary P.charts (preliminaryBudget_pos ρ hρ n) h.2
      P.selector P.measurable_selector (n₁ := preliminarySamples ρ n) (n₂ := secondStageSamples ρ n)
    simpa only [estimator, secondStageBudget, add_sub_cancel] using hh
  · exact isZCDP_constant_estimator n θ₀ (ρ n) (hρ n).le

/-- All indices, including initial constant fallbacks, satisfy GDP. -/
theorem totalEstimator_isGDP (P : M.CompactChartPlan K W hβ η)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (θ₀ : E p) (n : ℕ) :
    IsGDP (P.totalEstimator ρ θ₀ n) (Real.sqrt (2 * ρ n)) := by
  unfold totalEstimator
  split_ifs with h
  · apply Mechanism.castSize_isGDP
    have hh := gaussianTwoStageChartEstimator_isGDP P.identifier P.preliminaryReadout
      P.measurable_preliminary P.charts (preliminaryBudget_pos ρ hρ n) h.2
      P.selector P.measurable_selector (n₁ := preliminarySamples ρ n) (n₂ := secondStageSamples ρ n)
    simpa only [estimator, secondStageBudget, add_sub_cancel] using hh
  · exact isGDP_constant θ₀ _

/-- The all-index estimator eventually has exactly the actual two-stage iid
output law for every input distribution simultaneously. -/
theorem totalEstimator_eventually_iidOutputLaw (P : M.CompactChartPlan K W hβ η)
    (ρ : ℕ → ℝ) (θ₀ : E p)
    (hv : ∀ᶠ n in atTop, preliminarySamples ρ n + secondStageSamples ρ n = n ∧
      0 < secondStageBudget ρ n) :
    ∀ᶠ n in atTop, ∀ Q : Measure X,
      iidOutputLaw (P.totalEstimator ρ θ₀ n) Q = iidOutputLaw (P.estimator ρ n) Q := by
  filter_upwards [hv] with n hn
  intro Q
  simp only [totalEstimator, dite_eq_left hn, Mechanism.castSize_iidOutputLaw]

/-- Finite initial repair preserves the actual extended maximal relative-risk
limsup, with the original n-indexed total scale and parameter normalization. -/
theorem totalEstimator_risk_limsup (P : M.CompactChartPlan K W hβ η)
    (ρ : ℕ → ℝ) (θ₀ : E p) (L : E p →L[ℝ] E p)
    (hv : ∀ᶠ n in atTop, preliminarySamples ρ n + secondStageSamples ρ n = n ∧
      0 < secondStageBudget ρ n)
    (hlim : limsup (fun n : ℕ => ⨆ θ : {θ : U | θ.val ∈ K},
      ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) *
        (unifiedEfficiencyConstant (M.score θ.val) W hβ).toReal)⁻¹) *
        (∫⁻ y, quadraticLoss L θ.val.val y ∂iidOutputLaw (P.estimator ρ n)
          (μ.withDensity (fun x => M.density θ.val.val x)))) atTop ≤ ENNReal.ofReal (1 + η)) :
    limsup (fun n : ℕ => ⨆ θ : {θ : U | θ.val ∈ K},
      ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) *
        (unifiedEfficiencyConstant (M.score θ.val) W hβ).toReal)⁻¹) *
        (∫⁻ y, quadraticLoss L θ.val.val y ∂iidOutputLaw (P.totalEstimator ρ θ₀ n)
          (μ.withDensity (fun x => M.density θ.val.val x)))) atTop ≤ ENNReal.ofReal (1 + η) := by
  have he := P.totalEstimator_eventually_iidOutputLaw ρ θ₀ hv
  have heq : (fun n : ℕ => ⨆ θ : {θ : U | θ.val ∈ K},
      ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) *
        (unifiedEfficiencyConstant (M.score θ.val) W hβ).toReal)⁻¹) *
        (∫⁻ y, quadraticLoss L θ.val.val y ∂iidOutputLaw (P.totalEstimator ρ θ₀ n)
          (μ.withDensity (fun x => M.density θ.val.val x)))) =ᶠ[atTop]
      (fun n : ℕ => ⨆ θ : {θ : U | θ.val ∈ K},
      ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) *
        (unifiedEfficiencyConstant (M.score θ.val) W hβ).toReal)⁻¹) *
        (∫⁻ y, quadraticLoss L θ.val.val y ∂iidOutputLaw (P.estimator ρ n)
          (μ.withDensity (fun x => M.density θ.val.val x)))) := by
    filter_upwards [he] with n hn
    simp only [hn]
  rwa [limsup_congr heq]
end DQMDensityModel.CompactChartPlan
end FormalDP
end

end

section

/-! Manuscript `lem:unified-compact-upper`: the constant-one compact upper bound
for actual private estimators, with all-index privacy and eventual Gaussian form. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The compact upper bound, directly from the original model assumptions.
One private n-record estimator is selected for every n. The witnesses retain
the deterministic accuracy schedule and the eventual actual two-stage form. -/
theorem exists_compact_private_upper
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set (E p)}
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    ∃ E : ∀ n, EstimatorKernel X n p,
      (∀ n, IsZCDP (E n) (ρ n)) ∧
      limsup (fun n => M.compactRelativeMaxRisk K W hβ ρ n (E n)) atTop ≤ 1 ∧
      ∃ θ₀ : K, ∃ plans : ∀ k : ℕ, M.CompactChartPlan K W hβ (1 / ((k : ℝ) + 1)),
      ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
        (∀ n, E n = (plans (k n)).totalEstimator ρ θ₀.val n) ∧
        ∀ᶠ n in atTop, ∃ h : preliminarySamples ρ n + secondStageSamples ρ n = n,
          E n = ((plans (k n)).estimator ρ n).castSize h := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := hne
  let L := (operatorMatrix p).symm W
  have hLW : operatorMatrix p L = W := (operatorMatrix p).apply_symm_apply W
  have hL : PositiveSemidefinite L := (operatorMatrix_posSemidef_iff L).mp (hLW.symm ▸ hW)
  obtain ⟨hv, _, _, _⟩ := allocated_secondStage_resources ρ hρ hb hshare
  have hv' : ∀ᶠ n in atTop, preliminarySamples ρ n + secondStageSamples ρ n = n ∧
      0 < secondStageBudget ρ n := hv.mono fun n hn => ⟨hn.2.2.1, hn.2.1⟩
  have hex (k : ℕ) : ∃ P : M.CompactChartPlan K W hβ (1 / ((k : ℝ) + 1)),
      limsup (fun n => M.compactRelativeMaxRisk K W hβ ρ n (P.totalEstimator ρ θ₀ n)) atTop ≤
        ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) := by
    obtain ⟨P, _, hp⟩ := exists_allocated_compact_plan hC1 hK ⟨θ₀, hθ₀⟩ hKU L hL hW hW0 hLW
      hI hid hF ρ hρ hb hshare (by positivity : 0 < 1 / ((k : ℝ) + 1))
    exact ⟨P, P.totalEstimator_risk_limsup ρ θ₀ L hv' hp⟩
  choose plans hplans using hex
  obtain ⟨k, hk, hlim⟩ := exists_diagonal_limsup_le
    (fun k n => M.compactRelativeMaxRisk K W hβ ρ n ((plans k).totalEstimator ρ θ₀ n))
    zero_le_one hplans
  let E := fun n => (plans (k n)).totalEstimator ρ θ₀ n
  refine ⟨E, fun n => (plans (k n)).totalEstimator_isZCDP ρ hρ θ₀ n,
    by simpa only [ENNReal.ofReal_one] using hlim, ⟨θ₀, hθ₀⟩, plans, k, hk, fun _ => rfl, ?_⟩
  filter_upwards [hv'] with n hn
  exact ⟨hn.1, dite_eq_left hn⟩
/-- The same diagonal Gaussian sequence attains the constant-one compact upper bound under GDP. -/
theorem exists_compact_gdp_upper
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set (E p)}
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    ∃ E : ∀ n, EstimatorKernel X n p,
      (∀ n, IsGDP (E n) (Real.sqrt (2 * ρ n))) ∧
      limsup (fun n => M.compactRelativeMaxRisk K W hβ ρ n (E n)) atTop ≤ 1 ∧
      ∃ θ₀ : K, ∃ plans : ∀ k : ℕ, M.CompactChartPlan K W hβ (1 / ((k : ℝ) + 1)),
      ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
        (∀ n, E n = (plans (k n)).totalEstimator ρ θ₀.val n) ∧
        ∀ᶠ n in atTop, ∃ h : preliminarySamples ρ n + secondStageSamples ρ n = n,
          E n = ((plans (k n)).estimator ρ n).castSize h := by
  obtain ⟨E, _, hrisk, θ₀, plans, k, hk, he, hactual⟩ :=
    exists_compact_private_upper M hC1 hK hne hKU hW hW0 hβ hI hid hF ρ hρ hb hshare
  refine ⟨E, ?_, hrisk, θ₀, plans, k, hk, he, hactual⟩
  intro n
  rw [he n]
  exact (plans (k n)).totalEstimator_isGDP ρ hρ θ₀.val n

end FormalDP.DQMDensityModel
end

end
