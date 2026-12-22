import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.EfficiencyConstant
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.Region
import FormalDP.Statistics.MomentMaps
import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.UniformContinuity
import FormalDP.Papers.PreciseEfficiency.UpperBounds.MomentInverse
import FormalDP.LinearAlgebra.InverseLoss
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import FormalDP.Analysis.LocalInverse

/-!
# Papers / PreciseEfficiency / UpperBounds / Localization / Identification

Bounded statistics separate model laws and identify the parameter on compact sets.
-/

section

/-! Actual bounded statistics separating probability laws and finite concatenation.
Manuscript: `lem:bounded-identifier`. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Euclidean coordinate conversion preserves equality of actual means. -/
theorem UnitDiameterStatistic.euclidean_mean_eq_iff (Φ : UnitDiameterStatistic X H)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∫ x, Φ.euclidean.toFun x ∂P) = (∫ x, Φ.euclidean.toFun x ∂Q) ↔
      (∫ x, Φ.toFun x ∂P) = (∫ x, Φ.toFun x ∂Q) := by
  let T := (stdOrthonormalBasis ℝ H).repr.toLinearIsometry.toContinuousLinearMap
  change (∫ x, T (Φ.toFun x) ∂P) = (∫ x, T (Φ.toFun x) ∂Q) ↔ _
  rw [T.integral_comp_comm ((Φ.memLp P 1).integrable le_rfl),
    T.integral_comp_comm ((Φ.memLp Q 1).integrable le_rfl)]
  exact (stdOrthonormalBasis ℝ H).repr.injective.eq_iff

/-- Distinct probability laws are separated by a globally diameter-one
Euclidean statistic constructed from a measurable event indicator. -/
theorem exists_statistic_separating_measures
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hne : P ≠ Q) :
    ∃ d : ℕ, ∃ Φ : UnitDiameterStatistic X (E d),
      (∫ x, Φ.toFun x ∂P) ≠ (∫ x, Φ.toFun x ∂Q) := by
  classical
  have hex : ∃ A, MeasurableSet A ∧ P A ≠ Q A := by
    by_contra hn
    apply hne
    apply Measure.ext
    intro A hA
    by_contra h
    exact hn ⟨A, hA, h⟩
  obtain ⟨A, hA, hneA⟩ := hex
  let Φ : UnitDiameterStatistic X ℝ := ⟨A.indicator (fun _ => 1), measurable_const.indicator hA, by
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]⟩
  refine ⟨_, Φ.euclidean, ?_⟩
  intro he
  have he' := (Φ.euclidean_mean_eq_iff P Q).mp he
  have hP : (∫ x, Φ.toFun x ∂P) = (P A).toReal := by
    simp [Φ, integral_indicator hA, measureReal_def]
  have hQ : (∫ x, Φ.toFun x ∂Q) = (Q A).toReal := by
    simp [Φ, integral_indicator hA, measureReal_def]
  rw [hP, hQ] at he'
  exact hneA ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top P A) (measure_ne_top Q A)).mp he')

local instance identificationSumMeasurable (d e : ℕ) : MeasurableSpace (HilbertSum (E d) (E e)) := borel _
local instance identificationSumBorel (d e : ℕ) : BorelSpace (HilbertSum (E d) (E e)) := ⟨rfl⟩

/-- Two actual bounded statistics can be concatenated without losing either
mean distinction, while retaining global diameter at most one. -/
theorem exists_statistic_pair_identification {d e : ℕ}
    (Φ : UnitDiameterStatistic X (E d)) (Ψ : UnitDiameterStatistic X (E e)) :
    ∃ k : ℕ, ∃ Ξ : UnitDiameterStatistic X (E k),
      ∀ (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      (∫ x, Ξ.toFun x ∂P) = (∫ x, Ξ.toFun x ∂Q) →
      (∫ x, Φ.toFun x ∂P) = (∫ x, Φ.toFun x ∂Q) ∧
      (∫ x, Ψ.toFun x ∂P) = (∫ x, Ψ.toFun x ∂Q) := by
  let Ω := Φ.mix Ψ (1/2) (by norm_num) (by norm_num)
  refine ⟨_, Ω.euclidean, ?_⟩
  intro P Q _ _ he
  have he' := (Ω.euclidean_mean_eq_iff P Q).mp he
  have hP := (Ω.memLp P 1).integrable le_rfl
  have hQ := (Ω.memLp Q 1).integrable le_rfl
  have hfst := congrArg (fun v : HilbertSum (E d) (E e) => v.fst) he'
  have hsnd := congrArg (fun v : HilbertSum (E d) (E e) => v.snd) he'
  rw [fst_integral_withLp hP, fst_integral_withLp hQ] at hfst
  rw [snd_integral_withLp hP, snd_integral_withLp hQ] at hsnd
  change (∫ x, Real.sqrt (1/2 : ℝ) • Φ.toFun x ∂P) =
    (∫ x, Real.sqrt (1/2 : ℝ) • Φ.toFun x ∂Q) at hfst
  change (∫ x, Real.sqrt (1-1/2 : ℝ) • Ψ.toFun x ∂P) =
    (∫ x, Real.sqrt (1-1/2 : ℝ) • Ψ.toFun x ∂Q) at hsnd
  simp only [integral_smul] at hfst hsnd
  constructor
  · exact (smul_right_injective _ (show Real.sqrt (1/2 : ℝ) ≠ 0 by positivity)) hfst
  · exact (smul_right_injective _ (show Real.sqrt (1-(1/2 : ℝ)) ≠ 0 by positivity)) hsnd

/-- A single globally diameter-one statistic retains all mean distinctions of
a finite family, even when its members have different dimensions. -/
theorem exists_statistic_finite_identification {ι : Type*} (d : ι → ℕ)
    (Φ : (i : ι) → UnitDiameterStatistic X (E (d i))) (s : Finset ι) :
    ∃ k : ℕ, ∃ Ξ : UnitDiameterStatistic X (E k),
      ∀ (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      (∫ x, Ξ.toFun x ∂P) = (∫ x, Ξ.toFun x ∂Q) →
      ∀ i ∈ s, (∫ x, (Φ i).toFun x ∂P) = (∫ x, (Φ i).toFun x ∂Q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨0, UnitDiameterStatistic.const 0, fun _ _ _ _ _ i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s his ih =>
      obtain ⟨k, Ξ, hΞ⟩ := ih
      obtain ⟨l, Ω, hΩ⟩ := exists_statistic_pair_identification (Φ i) Ξ
      refine ⟨l, Ω, ?_⟩
      intro P Q _ _ he j hj
      obtain ⟨hi, hs⟩ := hΩ P Q he
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hΞ P Q hs j hj

end FormalDP
end

end

section

/-! Finite identification on compact parameter spaces.
Manuscript: `lem:bounded-identifier`. The compact pair-space argument combines
local injectivity and global separation without choosing a Lebesgue number. -/
noncomputable section
open Set
namespace FormalDP

/-- A continuous separating family with a locally injective member at every
point has a finite globally separating subfamily on a compact space. -/
theorem exists_finite_separating_family
    {Θ ι : Type*} {Y : ι → Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    (f : (i : ι) → Θ → Y i) (hf : ∀ i, Continuous (f i))
    (hloc : ∀ x, ∃ i O, IsOpen O ∧ x ∈ O ∧ InjOn (f i) O)
    (hsep : ∀ x y, x ≠ y → ∃ i, f i x ≠ f i y) :
    ∃ s : Finset ι, ∀ x y, (∀ i ∈ s, f i x = f i y) → x = y := by
  classical
  have hcover (z : Θ × Θ) : ∃ (i : ι) (O : Set (Θ × Θ)),
      IsOpen O ∧ z ∈ O ∧ ∀ w ∈ O, f i w.1 = f i w.2 → w.1 = w.2 := by
    by_cases hz : z.1 = z.2
    · obtain ⟨i, O, ho, hx, hi⟩ := hloc z.1
      refine ⟨i, O ×ˢ O, ho.prod ho, ⟨hx, hz ▸ hx⟩, ?_⟩
      intro w hw he
      exact hi hw.1 hw.2 he
    · obtain ⟨i, hi⟩ := hsep z.1 z.2 hz
      refine ⟨i, {w | f i w.1 ≠ f i w.2}, ?_, hi, ?_⟩
      · exact (isClosed_eq ((hf i).comp continuous_fst) ((hf i).comp continuous_snd)).isOpen_compl
      · intro w hw he
        exact (hw he).elim
  choose i O ho hz hi using hcover
  obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (univ : Set (Θ × Θ))).elim_finite_subcover
    O ho (by intro z _; exact mem_iUnion.mpr ⟨z, hz z⟩)
  refine ⟨s.image i, ?_⟩
  intro x y he
  have hm := hs (mem_univ (x, y))
  obtain ⟨z, hzs, hzo⟩ := mem_iUnion₂.mp hm
  exact hi z (x, y) hzo (he (i z) (Finset.mem_image.mpr ⟨z, hzs, rfl⟩))

/-- An identifier separates parameters a fixed distance apart by a uniform
positive amount. The empty separated-pair set is included. -/
theorem compact_identifier_separation
    {Θ Y : Type*} [MetricSpace Θ] [MetricSpace Y]
    {K : Set Θ} (hK : IsCompact K) {h : Θ → Y}
    (hc : ContinuousOn h K) (hi : InjOn h K) {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, ∀ y ∈ K,
      r ≤ dist x y → a ≤ dist (h x) (h y) := by
  let S : Set (Θ × Θ) := (K ×ˢ K) ∩ {z | r ≤ dist z.1 z.2}
  have hs : IsCompact S := (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hcont : ContinuousOn (fun z : Θ × Θ => dist (h z.1) (h z.2)) S :=
    continuous_dist.comp_continuousOn
      ((hc.comp continuous_fst.continuousOn (fun _ (hz : _ ∈ S) => hz.1.1)).prodMk
        (hc.comp continuous_snd.continuousOn (fun _ (hz : _ ∈ S) => hz.1.2)))
  by_cases hn : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hs.exists_isMinOn hn hcont
    refine ⟨dist (h z.1) (h z.2), ?_, ?_⟩
    · apply dist_pos.mpr
      intro he
      have heq := hi hz.1.1 hz.1.2 he
      have hh : r ≤ dist z.1 z.2 := hz.2
      rw [heq, dist_self] at hh
      exact (not_le_of_gt hr) hh
    · intro x hx y hy hxy
      exact hmin (show (x, y) ∈ S from ⟨⟨hx, hy⟩, hxy⟩)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx y hy hxy
    exact (hn ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩⟩).elim

/-- Every closest-mean minimizer localizes uniformly when the released mean is
sufficiently accurate. This is deterministic and does not assume a measurable
choice of minimizers. -/
theorem compact_identifier_minimizer_localizes
    {Θ Y : Type*} [MetricSpace Θ] [MetricSpace Y]
    {K : Set Θ} (hK : IsCompact K) {h : Θ → Y}
    (hc : ContinuousOn h K) (hi : InjOn h K) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y : Y, ∀ t ∈ K,
      (∀ v ∈ K, dist y (h t) ≤ dist y (h v)) →
      dist y (h x) < δ → dist t x < r := by
  obtain ⟨a, ha, hsep⟩ := compact_identifier_separation hK hc hi hr
  refine ⟨a / 2, half_pos ha, ?_⟩
  intro x hx y t ht hmin hnoise
  by_contra hn
  have hl := hsep t ht x hx (le_of_not_gt hn)
  have hu := dist_triangle (h t) y (h x)
  rw [dist_comm (h t) y] at hu
  have hm := hmin x hx
  linarith

/-- Compactness supplies an actual closest-mean parameter for every release.
Measurability of a simultaneous selection is a separate obligation. -/
theorem compact_identifier_exists_minimizer
    {Θ Y : Type*} [TopologicalSpace Θ] [MetricSpace Y]
    {K : Set Θ} (hK : IsCompact K) (hne : K.Nonempty)
    {h : Θ → Y} (hc : ContinuousOn h K) (y : Y) :
    ∃ t ∈ K, ∀ v ∈ K, dist y (h t) ≤ dist y (h v) := by
  obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn hne (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hc))
  exact ⟨t, ht, fun v hv => hmin hv⟩

open MeasureTheory Filter
open scoped Topology

/-- Fisher nonsingularity supplies a diameter-one statistic whose actual mean
is C¹ and injective on an open neighborhood of the chosen parameter. -/
theorem DQMDensityModel.exists_locally_identifying_statistic
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    ∃ Φ : UnitDiameterStatistic X (E p), ∃ O : Set (E p),
      IsOpen O ∧ θ.val ∈ O ∧ O ⊆ U ∧
      ContDiffOn ℝ 1 (M.statisticMeanMap Φ) U ∧
      InjOn (M.statisticMeanMap Φ) O := by
  obtain ⟨Φ, hc, _, hA, _, _⟩ := M.exists_nearOptimal_statistic_of_C1 hC1 θ
    (show (0 : Matrix (Fin p) (Fin p) ℝ).PosSemidef from Matrix.PosSemidef.zero)
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) hI zero_lt_one
  obtain ⟨F, _, _, _, _, _, hleft, _, _, _⟩ := M.exists_private_momentInverse hC1 θ Φ hA
  obtain ⟨O, hOsub, hOo, hθO⟩ := mem_nhds_iff.mp hleft
  refine ⟨Φ, O ∩ U, hOo.inter M.open_domain, ⟨hθO, θ.property⟩,
    inter_subset_right, hc, ?_⟩
  intro x hx y hy he
  have hfx : F (M.statisticMeanMap Φ x) = x := hOsub hx.1
  have hfy : F (M.statisticMeanMap Φ y) = y := hOsub hy.1
  rw [← hfx, ← hfy, he]

/-- One finite collection of actual bounded statistics supplies injective mean
charts covering a compact set. Global identification still requires separating
the parameter pairs which lie in no common chart. -/
theorem DQMDensityModel.exists_finite_identifying_charts
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K →
      (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    ∃ (s : Finset K) (Φ : K → UnitDiameterStatistic X (E p)) (O : K → Set (E p)),
      (∀ j, IsOpen (O j) ∧ j.val ∈ O j ∧ O j ⊆ U ∧
        ContDiffOn ℝ 1 (M.statisticMeanMap (Φ j)) U ∧
        InjOn (M.statisticMeanMap (Φ j)) (O j)) ∧
      K ⊆ ⋃ j ∈ s, O j := by
  classical
  have hex (j : K) := M.exists_locally_identifying_statistic hC1
    ⟨j.val, hKU j.property⟩ (hI ⟨j.val, hKU j.property⟩ j.property)
  choose Φ O ho using hex
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O (fun j => (ho j).1)
    (by intro x hx; exact mem_iUnion.mpr ⟨⟨x, hx⟩, (ho ⟨x, hx⟩).2.1⟩)
  exact ⟨s, Φ, O, ho, hs⟩

end FormalDP
end

end

section

/-! Finite covers by actual statistics with relative near-optimal risk.
This is the risk part of `lem:unified-compact-charts`, not its inverse charts:
compact readouts and common image balls must still be constructed. For general
β, continuity of the efficiency constant is an explicit premise. The sampling
specialization discharges it under the manuscript’s Fisher-continuity assumption.
The general case uses continuity of the efficiency constant for all β. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- A relative near-optimal statistic works on a closed neighborhood intersected
with K. The closure here is in the model domain U. -/
theorem exists_relative_risk_neighborhood
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U} (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hC : ContinuousWithinAt (fun t : U =>
      (unifiedEfficiencyConstant (M.score t) W hβ).toReal) K θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : UnitDiameterStatistic X (E p)) (O : Set U),
      IsOpen O ∧ θ ∈ O ∧ ContDiffOn ℝ 1 (M.statisticMeanMap Φ) U ∧
      ∀ t ∈ closure O ∩ K,
        (statisticScoreMatrix (M.score t) Φ).det ≠ 0 ∧
        (mixedCovariance (statisticCovarianceMatrix Φ
          (μ.withDensity (fun x => M.density t.val x))) β).PosDef ∧
        M.statisticInverseRisk Φ W β t /
          (unifiedEfficiencyConstant (M.score t) W hβ).toReal ≤ 1 + ε := by
  let C : U → ℝ := fun t => (unifiedEfficiencyConstant (M.score t) W hβ).toReal
  have hpos : 0 < C θ := M.unifiedEfficiencyConstant_toReal_pos θ hW hW0 hβ hI
  obtain ⟨Φ, hc, _, hA, hS, hr⟩ := M.exists_nearOptimal_statistic_of_C1
    hC1 θ hW hβ hI (mul_pos hε hpos)
  have hb : M.statisticInverseRisk Φ W β θ / C θ < 1 + ε := by
    apply (div_lt_iff₀ hpos).mpr
    change M.statisticInverseRisk Φ W β θ < C θ + ε * C θ at hr
    nlinarith
  have hratio : ContinuousWithinAt (fun t : U => M.statisticInverseRisk Φ W β t / C t) K θ :=
    (M.statisticInverseRisk_continuousAt hC1 Φ W β θ hA).continuousWithinAt.div hC hpos.ne'
  have hn : ∀ᶠ t in 𝓝[K] θ,
      (statisticScoreMatrix (M.score t) Φ).det ≠ 0 ∧
      (mixedCovariance (statisticCovarianceMatrix Φ
        (μ.withDensity (fun x => M.density t.val x))) β).PosDef ∧
      M.statisticInverseRisk Φ W β t / C t ≤ 1 + ε := by
    filter_upwards [(M.statisticScoreMatrix_eventually_nonsingular hC1 Φ θ hA).filter_mono nhdsWithin_le_nhds,
      (M.statisticMixedCovariance_eventually_posDef Φ θ hβ hS).filter_mono nhdsWithin_le_nhds,
      hratio.eventually (eventually_lt_nhds hb)] with t htA htS htR
    exact ⟨htA, htS, htR.le⟩
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨D, hD, hDc, hDV⟩ := exists_mem_nhds_isClosed_subset hV
  refine ⟨Φ, interior D, isOpen_interior, mem_interior_iff_mem_nhds.mpr hD, hc, ?_⟩
  intro t ht
  exact hsub ⟨hDV ((closure_minimal interior_subset hDc) ht.1), ht.2⟩

/-- Relative near-optimality on a closed neighborhood for a moving loss field. -/
theorem exists_varyingWeight_relative_risk_neighborhood
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U} (θ : U)
    (W : U → Matrix (Fin p) (Fin p) ℝ) (hW : (W θ).PosSemidef) (hW0 : W θ ≠ 0)
    (hcW : ContinuousAt W θ)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hC : ContinuousWithinAt (fun t : U =>
      (unifiedEfficiencyConstant (M.score t) (W t) hβ).toReal) K θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : UnitDiameterStatistic X (E p)) (O : Set U),
      IsOpen O ∧ θ ∈ O ∧ ContDiffOn ℝ 1 (M.statisticMeanMap Φ) U ∧
      ∀ t ∈ closure O ∩ K,
        (statisticScoreMatrix (M.score t) Φ).det ≠ 0 ∧
        (mixedCovariance (statisticCovarianceMatrix Φ
          (μ.withDensity (fun x => M.density t.val x))) β).PosDef ∧
        M.statisticInverseRisk Φ (W t) β t /
          (unifiedEfficiencyConstant (M.score t) (W t) hβ).toReal ≤ 1 + ε := by
  let C : U → ℝ := fun t => (unifiedEfficiencyConstant (M.score t) (W t) hβ).toReal
  have hpos : 0 < C θ := M.unifiedEfficiencyConstant_toReal_pos θ hW hW0 hβ hI
  obtain ⟨Φ, hc, _, hA, hS, hr⟩ := M.exists_nearOptimal_statistic_of_C1
    hC1 θ hW hβ hI (mul_pos hε hpos)
  have hb : M.statisticInverseRisk Φ (W θ) β θ / C θ < 1 + ε := by
    apply (div_lt_iff₀ hpos).mpr
    change M.statisticInverseRisk Φ (W θ) β θ < C θ + ε * C θ at hr
    nlinarith
  have hratio : ContinuousWithinAt (fun t : U => M.statisticInverseRisk Φ (W t) β t / C t) K θ :=
    (M.statisticInverseRisk_varyingWeight_continuousAt hC1 Φ W β θ hcW hA).continuousWithinAt.div hC hpos.ne'
  have hn : ∀ᶠ t in 𝓝[K] θ,
      (statisticScoreMatrix (M.score t) Φ).det ≠ 0 ∧
      (mixedCovariance (statisticCovarianceMatrix Φ
        (μ.withDensity (fun x => M.density t.val x))) β).PosDef ∧
      M.statisticInverseRisk Φ (W t) β t / C t ≤ 1 + ε := by
    filter_upwards [(M.statisticScoreMatrix_eventually_nonsingular hC1 Φ θ hA).filter_mono nhdsWithin_le_nhds,
      (M.statisticMixedCovariance_eventually_posDef Φ θ hβ hS).filter_mono nhdsWithin_le_nhds,
      hratio.eventually (eventually_lt_nhds hb)] with t htA htS htR
    exact ⟨htA, htS, htR.le⟩
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨D, hD, hDc, hDV⟩ := exists_mem_nhds_isClosed_subset hV
  refine ⟨Φ, interior D, isOpen_interior, mem_interior_iff_mem_nhds.mpr hD, hc, ?_⟩
  intro t ht
  exact hsub ⟨hDV ((closure_minimal interior_subset hDc) ht.1), ht.2⟩

/-- Compactness selects finitely many actual near-optimal statistics. Relative
risk holds on the closure of each selected open set intersected with K. This
conditional interface isolates the required continuity with respect
to the model parameter. -/
theorem exists_finite_relative_risk_cover
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U} (hK : IsCompact K)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hC : ContinuousOn (fun t : U => (unifiedEfficiencyConstant (M.score t) W hβ).toReal) K)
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
      K ⊆ ⋃ j ∈ s, O j := by
  classical
  have hex (j : K) := M.exists_relative_risk_neighborhood hC1 j.val hW hW0 hβ
    (hI j.val j.property) (hC j.val j.property) hε
  choose Φ O ho using hex
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O (fun j => (ho j).1)
    (by intro t ht; exact mem_iUnion.mpr ⟨⟨t, ht⟩, (ho ⟨t, ht⟩).2.1⟩)
  exact ⟨s, Φ, O, ho, hs⟩

/-- For β=1 the finite risk cover follows from the original model assumptions
and Fisher continuity, with no extra assumption about the efficiency constant. -/
theorem exists_finite_sampling_risk_cover
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U} (hK : IsCompact K)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset K) (Φ : K → UnitDiameterStatistic X (E p)) (O : K → Set U),
      (∀ j, IsOpen (O j) ∧ j.val ∈ O j ∧
        ContDiffOn ℝ 1 (M.statisticMeanMap (Φ j)) U ∧
        ∀ t ∈ closure (O j) ∩ K,
          (statisticScoreMatrix (M.score t) (Φ j)).det ≠ 0 ∧
          (statisticCovarianceMatrix (Φ j)
            (μ.withDensity (fun x => M.density t.val x))).PosDef ∧
          M.statisticInverseRisk (Φ j) W 1 t /
            (unifiedEfficiencyConstant (M.score t) W (by norm_num : (1 : ℝ) ∈ Icc 0 1)).toReal ≤
              1 + ε) ∧
      K ⊆ ⋃ j ∈ s, O j := by
  simpa only [mixedCovariance_one] using M.exists_finite_relative_risk_cover hC1 hK hW hW0
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) hI (M.samplingEfficiencyConstant_continuousOn hW hI hF) hε
end FormalDP.DQMDensityModel
end

end

section

/-! A globally identifying bounded statistic for the actual compact model.
Manuscript: `lem:bounded-identifier`. -/
noncomputable section
open MeasureTheory Set
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Compact identifiability and nonsingular Fisher information produce one
finite-dimensional, globally diameter-one statistic with a C¹ mean map that
is injective on the entire compact parameter set. -/
theorem exists_bounded_identifier
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K →
      (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K) :
    ∃ d : ℕ, ∃ Φ : UnitDiameterStatistic X (E d),
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Φ.toFun x‖ ≤ C) ∧
      ContDiffOn ℝ 1 (M.statisticMeanMap Φ) U ∧
      InjOn (M.statisticMeanMap Φ) K := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ι := (d : ℕ) × UnitDiameterStatistic X (E d)
  let f := fun (i : ι) (θ : K) => M.statisticMeanMap i.2 θ.val
  have hc (i : ι) : Continuous (f i) :=
    ((M.statisticMeanMap_contDiffOn hC1 i.2).continuousOn.mono hKU).restrict
  have hl (θ : K) : ∃ i : ι, ∃ O : Set K,
      IsOpen O ∧ θ ∈ O ∧ InjOn (f i) O := by
    obtain ⟨Φ, O, ho, hθ, _, _, hi⟩ := M.exists_locally_identifying_statistic hC1
      ⟨θ.val, hKU θ.property⟩ (hI ⟨θ.val, hKU θ.property⟩ θ.property)
    refine ⟨⟨p, Φ⟩, Subtype.val ⁻¹' O, ho.preimage continuous_subtype_val, hθ, ?_⟩
    intro x hx y hy he
    exact Subtype.ext (hi hx hy he)
  have hs (θ η : K) (hne : θ ≠ η) : ∃ i : ι, f i θ ≠ f i η := by
    letI := M.probability (⟨θ.val, hKU θ.property⟩ : U)
    letI := M.probability (⟨η.val, hKU η.property⟩ : U)
    have hP : μ.withDensity (fun x => M.density θ.val x) ≠
        μ.withDensity (fun x => M.density η.val x) := by
      intro he
      exact hne (Subtype.ext (hid θ.property η.property he))
    obtain ⟨d, Φ, hΦ⟩ := exists_statistic_separating_measures _ _ hP
    exact ⟨⟨d, Φ⟩, hΦ⟩
  obtain ⟨s, hsep⟩ := exists_finite_separating_family f hc hl hs
  obtain ⟨d, Φ, hΦ⟩ := exists_statistic_finite_identification
    (fun i : ι => i.1) (fun i : ι => i.2) s
  refine ⟨d, Φ, Φ.exists_norm_bound, M.statisticMeanMap_contDiffOn hC1 Φ, ?_⟩
  intro θ hθ η hη he
  letI := M.probability (⟨θ, hKU hθ⟩ : U)
  letI := M.probability (⟨η, hKU hη⟩ : U)
  have hmeans := hΦ (μ.withDensity (fun x => M.density θ x))
    (μ.withDensity (fun x => M.density η x)) he
  exact congrArg Subtype.val (hsep ⟨θ, hθ⟩ ⟨η, hη⟩ hmeans)

end FormalDP.DQMDensityModel
end

end

section

/-! Actual private preliminary localization with a Borel exact argmin readout.
Manuscript: `eq:private-localization-estimator`, `lem:private-localization`.
See `exists_exact_diameter_private_localization` for the uniform probability rate. -/
noncomputable section
open Set MeasureTheory
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- One bounded identifier and one measurable exact closest-mean readout give
actual private preliminary estimators for all positive budgets, with uniform
deterministic localization on the entire compact parameter set. -/
theorem exists_private_preliminary_estimator
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K →
      (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K) :
    ∃ d : ℕ, ∃ Φ : UnitDiameterStatistic X (E d), ∃ F : E d → E p, ∃ hF : Measurable F,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Φ.toFun x‖ ≤ C) ∧
      ContDiffOn ℝ 1 (M.statisticMeanMap Φ) U ∧
      InjOn (M.statisticMeanMap Φ) K ∧
      (∀ y, F y ∈ K) ∧
      (∀ y, ∀ θ ∈ K, dist y (M.statisticMeanMap Φ (F y)) ≤
        dist y (M.statisticMeanMap Φ θ)) ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
        IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hF) ρ) ∧
      ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
        ∀ θ ∈ K, ∀ y, dist y (M.statisticMeanMap Φ θ) < δ → dist (F y) θ < r := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := hne.to_subtype
  obtain ⟨d, Φ, hb, hc, hi⟩ := M.exists_bounded_identifier hC1 hK hKU hI hid
  obtain ⟨a, ha, hmin⟩ := exists_measurable_closest_mean
    (fun θ : K => M.statisticMeanMap Φ θ.val) ((hc.continuousOn.mono hKU).restrict)
  let F : E d → E p := fun y => (a y).val
  have hF : Measurable F := measurable_subtype_coe.comp ha
  have hFK (y) : F y ∈ K := (a y).property
  have hopt (y) (θ) (hθ : θ ∈ K) :
      dist y (M.statisticMeanMap Φ (F y)) ≤ dist y (M.statisticMeanMap Φ θ) :=
    hmin y ⟨θ, hθ⟩
  refine ⟨d, Φ, F, hF, hb, hc, hi, hFK, hopt, ?_, ?_⟩
  · intro n ρ hρ
    exact gaussianEmpiricalMean_postprocess_isZCDP Φ n ρ hρ F hF
  · intro r hr
    obtain ⟨δ, hδ, hloc⟩ := compact_identifier_minimizer_localizes hK
      (hc.continuousOn.mono hKU) hi hr
    exact ⟨δ, hδ, fun θ hθ y hy => hloc θ hθ y (F y) (hFK y) (hopt y) hy⟩

end FormalDP.DQMDensityModel
end

end
