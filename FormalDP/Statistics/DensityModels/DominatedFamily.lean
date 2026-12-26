import FormalDP.Statistics.DensityModels.CompactLikelihood

/-!
# Compact experiments with arbitrary dominating measures

For a separable parameter space, a countable dense subfamily suffices
to find a common measurable support of sigma-finite reference measure.
We exploit this for a density only assumed measurable in each observation
slice, continuously differentiable in the parameter on a common full set.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
open scoped Classical
variable {Y : Type*} [MeasurableSpace Y]

/-- A common sigma-finite carrier for a continuous family of integrable
functions. The exceptional set is independent of the parameter. -/
theorem exists_sigmaFinite_carrier {D : Type*} [TopologicalSpace D]
    [TopologicalSpace.SeparableSpace D] (μ : Measure Y) (f : D → Y → ℝ)
    (hm : ∀ t, Measurable (f t)) (hi : ∀ t, Integrable (f t) μ)
    (hc : ∀ᵐ y ∂μ, Continuous (fun t => f t y)) :
    ∃ S : Set Y, MeasurableSet S ∧ SigmaFinite (μ.restrict S) ∧
      ∀ᵐ y ∂μ, y ∉ S → ∀ t, f t y = 0 := by
  obtain ⟨A,hcA,hd⟩ := TopologicalSpace.exists_countable_dense D
  letI : Countable A := hcA.to_subtype
  let t (k : ℕ) := 1 / ((k : ℝ≥0) + 1)
  let U (z : A × ℕ) := {y | t z.2 ≤ ‖f z.1 y‖₊}
  let S := ⋃ z, U z
  have hs : MeasurableSet S :=
    MeasurableSet.iUnion fun z => measurableSet_le measurable_const (hm z.1).nnnorm
  refine ⟨S,hs,?_,?_⟩
  · apply Measure.sigmaFinite_of_countable ((Set.countable_range U).insert Sᶜ)
    · intro s h
      rcases Set.mem_insert_iff.mp h with rfl | ⟨z,rfl⟩
      · simp [Measure.restrict_apply' hs]
      exact lt_of_le_of_lt (Measure.restrict_le_self _)
        ((memLp_one_iff_integrable.mpr (hi z.1)).meas_ge_lt_top one_ne_zero ENNReal.one_ne_top
          (show t z.2 ≠ 0 by unfold t; positivity))
    rw [Set.sUnion_insert, Set.sUnion_range]
    exact Set.compl_union_self S
  filter_upwards [hc] with y hy hS
  have he : (fun t => f t y) = fun _ => 0 := by
    refine hd.denseRange_val.equalizer hy continuous_const ?_
    funext a
    change f a y = 0
    by_contra hn
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (nnnorm_pos.mpr hn)
    exact hS (Set.mem_iUnion.mpr ⟨(a,k), hk.le⟩)
  exact congrFun he

variable {p : ℕ} {Θ : Set (E p)}

/-- Assumption 1(i)–(iii) stated with a fixed, arbitrary dominating
measure and one measurability condition per parameter in the domain. -/
structure DominatedFamily (Θ : Set (E p)) (Y : Type*) [MeasurableSpace Y] where
  ref : Measure Y
  density : E p → Y → ℝ≥0
  measurable : ∀ θ ∈ Θ, Measurable (density θ)
  probability : ∀ θ ∈ Θ, IsProbabilityMeasure (ref.withDensity (fun y => (density θ y : ℝ≥0∞)))
  smooth : ∀ᵐ y ∂ref, ContDiffOn ℝ 1 (fun θ => (density θ y : ℝ)) Θ
  finite : ∀ θ ∈ interior Θ, FiniteFisher (ref.withDensity (fun y => (density θ y : ℝ≥0∞)))
    (fun y => gradient (fun x => Real.log (density x y : ℝ)) θ)
  interchange : ∀ θ ∈ interior Θ, HasGradientAt (fun x => ∫ y, (density x y : ℝ) ∂ref)
    (∫ y, gradient (fun x => (density x y : ℝ)) θ ∂ref) θ

namespace DominatedFamily
variable (M : DominatedFamily Θ Y)

def law (θ : E p) := M.ref.withDensity (fun y => (M.density θ y : ℝ≥0∞))

def logGradient (θ : E p) (y : Y) := gradient (fun x => Real.log (M.density x y : ℝ)) θ

def information (θ : E p) := scoreInformation (M.law θ) (M.logGradient θ)

theorem integrable {θ : E p} (hθ : θ ∈ Θ) :
    Integrable (fun y => (M.density θ y : ℝ)) M.ref := by
  letI := M.probability θ hθ
  have h := (integrable_withDensity_iff_integrable_coe_smul₀
    (μ := M.ref) (M.measurable θ hθ).aemeasurable).mp (integrable_const (1 : ℝ))
  simpa only [smul_eq_mul, mul_one] using h

/-- One set works for all likelihoods including at the boundary. -/
theorem carrier :
    ∃ S : Set Y, MeasurableSet S ∧ SigmaFinite (M.ref.restrict S) ∧
      (∀ y ∈ S, ContDiffOn ℝ 1 (fun θ => (M.density θ y : ℝ)) Θ) ∧
      ∀ᵐ y ∂M.ref, y ∉ S → ∀ θ ∈ Θ, M.density θ y = 0 := by
  obtain ⟨S,hs,hσ,hz⟩ := exists_sigmaFinite_carrier M.ref
    (fun θ : Θ => fun y => (M.density θ y : ℝ))
    (fun θ => (M.measurable θ θ.property).coe_nnreal_real)
    (fun θ => M.integrable θ.property)
    (M.smooth.mono fun y hy => continuousOn_iff_continuous_restrict.mp hy.continuousOn)
  obtain ⟨B,hB,hb,h0⟩ := exists_measurable_superset_of_null M.smooth
  refine ⟨S ∩ Bᶜ, hs.inter hb.compl, inferInstance, ?_, ?_⟩
  · intro y hy
    exact of_not_not fun h => hy.2 (hB h)
  have hbc : ∀ᵐ y ∂M.ref, y ∉ B := by simpa [ae_iff] using h0
  filter_upwards [hz, hbc] with y hy hby h θ hθ
  exact NNReal.coe_eq_zero.mp (hy (fun hx => h ⟨hx,hby⟩) ⟨θ,hθ⟩)

def region := M.carrier.choose

theorem measurableSet_region : MeasurableSet M.region := M.carrier.choose_spec.1

instance sigma : SigmaFinite (M.ref.restrict M.region) := M.carrier.choose_spec.2.1

theorem smooth_region (y) (hy : y ∈ M.region) :
    ContDiffOn ℝ 1 (fun θ => (M.density θ y : ℝ)) Θ :=
  M.carrier.choose_spec.2.2.1 y hy

theorem zero_off_region :
    ∀ᵐ y ∂M.ref, y ∉ M.region → ∀ θ ∈ Θ, M.density θ y = 0 := M.carrier.choose_spec.2.2.2

/-- A representative that vanishes off both the given parameter set
and the common observation region. -/
def version (θ : E p) (y : Y) :=
  if θ ∈ Θ then M.region.indicator (M.density θ) y else 0

theorem version_eq {θ : E p} (hθ : θ ∈ Θ) {y : Y} (hy : y ∈ M.region) :
    M.version θ y = M.density θ y := by
  rw [version, ite_eq_left hθ, Set.indicator_of_mem hy]

theorem version_ae :
    ∀ᵐ y ∂M.ref, ∀ θ ∈ Θ, M.version θ y = M.density θ y := by
  filter_upwards [M.zero_off_region] with y hy θ hθ
  by_cases hx : y ∈ M.region
  · exact M.version_eq hθ hx
  rw [version, ite_eq_left hθ, Set.indicator_of_notMem hx, hy hx θ hθ]

theorem version_smooth (y : Y) :
    ContDiffOn ℝ 1 (fun θ => (M.version θ y : ℝ)) Θ := by
  by_cases hy : y ∈ M.region
  · exact (M.smooth_region y hy).congr fun θ hθ => by rw [M.version_eq hθ hy]
  simp only [version, Set.indicator_of_notMem hy, ite_self, NNReal.coe_zero]
  exact contDiffOn_const

theorem version_measurable (hΘ : MeasurableSet Θ) :
    Measurable (fun z : E p × Y => M.version z.1 z.2) := by
  let U : Set (E p × Y) := Prod.fst ⁻¹' Θ
  let f (θ : Θ) (y : Y) := (M.version θ y : ℝ)
  have hc (y) : Continuous (fun t => f t y) :=
    continuousOn_iff_continuous_restrict.mp (M.version_smooth y).continuousOn
  have hm (t : Θ) : Measurable (f t) := by
    simp only [f, version, ite_eq_left t.property]
    exact ((M.measurable t t.property).indicator M.measurableSet_region).coe_nnreal_real
  have hh := measurable_uncurry_of_continuous_of_measurable (u := f) hc hm
  apply measurable_coe_nnreal_real_iff.mp
  apply measurable_of_restrict_of_restrict_compl (s := U) (measurable_fst hΘ)
  · let g : U → Θ := fun z => ⟨z.val.1,z.property⟩
    have hg : Measurable g := (measurable_fst.comp measurable_subtypeVal).subtype_mk
    exact hh.comp (hg.prodMk (measurable_snd.comp measurable_subtypeVal))
  · convert! (measurable_const (a := (0 : ℝ))) using 1
    funext z
    have hx : z.val.1 ∉ Θ := z.property
    simp [version, hx]

/-- Every original law is preserved, including at the boundary. -/
theorem law_eq {θ : E p} (hθ : θ ∈ Θ) :
    (M.ref.restrict M.region).withDensity (fun y => (M.version θ y : ℝ≥0∞)) = M.law θ := by
  rw [← withDensity_indicator M.measurableSet_region]
  apply withDensity_congr_ae
  filter_upwards [M.zero_off_region] with y hy
  by_cases hx : y ∈ M.region
  · rw [Set.indicator_of_mem hx, M.version_eq hθ hx]
  rw [Set.indicator_of_notMem hx, hy hx θ hθ, ENNReal.coe_zero]

theorem integral_eq {θ : E p} (hθ : θ ∈ Θ) :
    ∫ y, (M.version θ y : ℝ) ∂M.ref.restrict M.region = ∫ y, (M.density θ y : ℝ) ∂M.ref := by
  rw [← integral_indicator M.measurableSet_region]
  apply integral_congr_ae
  filter_upwards [M.zero_off_region] with y hy
  by_cases hx : y ∈ M.region
  · rw [Set.indicator_of_mem hx, M.version_eq hθ hx]
  rw [Set.indicator_of_notMem hx, hy hx θ hθ, NNReal.coe_zero]

/-- At each interior point the equality on the whole parameter set
preserves the integrated gradient as well. -/
theorem integral_gradient_eq {θ : E p} (hθ : θ ∈ interior Θ) :
    ∫ y, gradient (fun x => (M.version x y : ℝ)) θ ∂M.ref.restrict M.region =
      ∫ y, gradient (fun x => (M.density x y : ℝ)) θ ∂M.ref := by
  rw [← integral_indicator M.measurableSet_region]
  apply integral_congr_ae
  filter_upwards [M.zero_off_region] with y hy
  by_cases hx : y ∈ M.region
  · rw [Set.indicator_of_mem hx]
    apply Filter.EventuallyEq.gradient_eq
    filter_upwards [mem_interior_iff_mem_nhds.mp hθ] with x hx'
    rw [M.version_eq hx' hx]
  rw [Set.indicator_of_notMem hx]
  have he : (fun x => (M.density x y : ℝ)) =ᶠ[𝓝 θ] fun _ => 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hθ] with x hx'
    rw [hy hx x hx', NNReal.coe_zero]
  rw [he.gradient_eq]
  simp [gradient]

theorem logGradient_eq {θ : E p} (hθ : θ ∈ interior Θ) :
    (fun y => gradient (fun x => Real.log (M.version x y : ℝ)) θ) =ᵐ[M.law θ] M.logGradient θ := by
  refine Measure.AbsolutelyContinuous.ae_eq (withDensity_absolutelyContinuous M.ref _) ?_
  filter_upwards [M.version_ae] with y hy
  apply Filter.EventuallyEq.gradient_eq
  filter_upwards [mem_interior_iff_mem_nhds.mp hθ] with x hx
  rw [hy x hx]

def compactModel (hΘ : MeasurableSet Θ) : CompactLikelihood Θ Y where
  ref := M.ref.restrict M.region
  density := M.version
  measurable := M.version_measurable hΘ
  probability θ hθ := by rw [M.law_eq hθ]; exact M.probability θ hθ
  smooth := Eventually.of_forall M.version_smooth
  finite θ hθ := by
    rw [M.law_eq (interior_subset hθ)]
    intro i
    refine (M.finite θ hθ i).congr ?_
    filter_upwards [M.logGradient_eq hθ] with y hy
    exact congrArg (fun v : E p => (v i)^2) hy.symm
  interchange θ hθ := by
    rw [M.integral_gradient_eq hθ]
    refine (M.interchange θ hθ).congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hθ] with x hx
    exact M.integral_eq hx

variable (hΘ : MeasurableSet Θ)

theorem compactModel_law {θ : E p} (hθ : θ ∈ Θ) :
    (M.compactModel hΘ).law θ = M.law θ := M.law_eq hθ

theorem compactModel_score {θ : E p} (hθ : θ ∈ interior Θ) :
    (M.compactModel hΘ).logGradient θ =ᵐ[M.law θ] M.logGradient θ := M.logGradient_eq hθ

theorem compactModel_fisher {θ : E p} (hθ : θ ∈ interior Θ) :
    (M.compactModel hΘ).information θ = M.information θ := by
  unfold CompactLikelihood.information information
  rw [M.compactModel_law hΘ (interior_subset hθ)]
  apply (operatorMatrix p).injective
  ext i j
  rw [scoreInformation_apply, scoreInformation_apply]
  apply integral_congr_ae
  filter_upwards [M.compactModel_score hΘ hθ] with y hy
  rw [hy]

/-- Assumption 1(ii)–(iii) for a fixed original log gradient. These
conditions allow a boundary point with a prescribed regular extension. -/
structure RegularAt (θ : E p) : Prop where
  mem : θ ∈ Θ
  memLp : MemLp (M.logGradient θ) 2 (M.law θ)
  centered : ∫ y, M.logGradient θ y ∂M.law θ = 0

/-- Finite diagonal moments suffice once the score has a mean. -/
theorem regularAt_of_moments {θ : E p} (hθ : θ ∈ Θ)
    (hi : Integrable (M.logGradient θ) (M.law θ))
    (hc : ∫ y, M.logGradient θ y ∂M.law θ = 0)
    (hf : FiniteFisher (M.law θ) (M.logGradient θ)) : M.RegularAt θ :=
  ⟨hθ,(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hf.integrable_norm_sq,hc⟩

include hΘ in
/-- The density reduction agrees on a neighbourhood at each interior
point. No extension of the log score is used at the boundary. -/
theorem regularAt_of_interior {θ : E p} (hθ : θ ∈ interior Θ) : M.RegularAt θ := by
  have hn := (M.compactModel hΘ).regularAt_of_interior hθ
  have hp := hn.memLp
  have hc := hn.centered
  rw [M.compactModel_law hΘ (interior_subset hθ)] at hp hc
  exact ⟨interior_subset hθ, MemLp.ae_eq (M.compactModel_score hΘ hθ) hp,
    (integral_congr_ae (M.compactModel_score hΘ hθ)).symm.trans hc⟩

def pointScore {θ : E p} (hr : M.RegularAt θ) : Score (M.law θ) p :=
  ⟨M.logGradient θ, hr.memLp, hr.centered⟩

theorem pointScore_fisher {θ : E p} (hr : M.RegularAt θ) :
    fisherInformation (M.pointScore hr) = M.information θ :=
  fisher_eq_scoreInformation _ Filter.EventuallyEq.rfl

theorem pointScore_covariance {θ : E p} (hr : M.RegularAt θ) :
    operatorMatrix p (M.information θ) = coordinateCovarianceMatrix (M.logGradient θ) (M.law θ) := by
  letI : IsProbabilityMeasure (M.law θ) := M.probability θ hr.mem
  ext i j
  rw [information, scoreInformation_apply, coordinateCovarianceMatrix_apply hr.memLp, hr.centered]
  simp only [inner_zero_left, zero_mul, sub_zero, EuclideanSpace.inner_basisFun_real]

end DominatedFamily
end FormalDP
end
