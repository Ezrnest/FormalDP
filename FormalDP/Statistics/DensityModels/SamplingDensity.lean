import FormalDP.Statistics.DensityModels.DominatedSite
import FormalDP.Statistics.DensityModels.IndependentDensities
import FormalDP.Statistics.DQM.ReferenceMeasure

/-!
# Smooth density of an independent experiment on a probability space

The reference is independent of the parameter and may be chosen
to have total mass one. At every interior point the original score
times this density is its gradient, even on the zero set. Neither
Fisher information nor differentiation under an integral is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
open scoped Classical
variable {p : ℕ} {Θ : Set (E p)} {X : Type*} [MeasurableSpace X]

/-- A representation of the given sampling laws and score. -/
structure SamplingDensity (Θ : Set (E p)) (P : E p → Measure X) (s : E p → X → E p) where
  ref : Measure X
  [probability : IsProbabilityMeasure ref]
  density : E p → X → ℝ≥0
  measurable : Measurable (fun z : E p × X => density z.1 z.2)
  law : ∀ θ ∈ Θ, ref.withDensity (fun x => (density θ x : ℝ≥0∞)) = P θ
  smooth : ∀ x, ContDiffOn ℝ 1 (fun t => (density t x : ℝ)) Θ
  score : ∀ θ ∈ interior Θ, ∀ x,
    HasGradientAt (fun t => (density t x : ℝ)) ((density θ x : ℝ) • s θ x) θ

attribute [instance] SamplingDensity.probability

namespace SamplingDensity

/-- At zeros, the density has an interior minimum. At positive
values the logarithm obeys the usual chain rule. -/
theorem gradient_log_mul (f : E p → ℝ≥0) {θ : E p}
    (h : DifferentiableAt ℝ (fun t => (f t : ℝ)) θ) :
    HasGradientAt (fun t => (f t : ℝ))
      ((f θ : ℝ) • gradient (fun t => Real.log (f t : ℝ)) θ) θ := by
  by_cases hz : f θ = 0
  · simpa only [hz, NNReal.coe_zero, zero_smul, prior_gradient_zero f hz] using h.hasGradientAt
  have hg : HasGradientAt (fun t => Real.log (f t : ℝ)) (priorLogScore f θ) θ := by
    change HasFDerivAt _ (InnerProductSpace.toDual ℝ (E p) (priorLogScore f θ)) _
    simp only [priorLogScore, map_smulₛₗ, conj_trivial]
    exact h.hasGradientAt.hasFDerivAt.log (by exact_mod_cast hz)
  rw [hg.gradient, priorLogScore_mul_density]
  exact h.hasGradientAt

/-- Assumption 1(i) with no sigma-finiteness requirement on the
given dominating measure and slice measurability on the domain. -/
theorem exists_of_smooth (hΘ : MeasurableSet Θ) (hne : Θ.Nonempty)
    (μ : Measure X) (f : E p → X → ℝ≥0) (hm : ∀ θ ∈ Θ, Measurable (f θ))
    (hp : ∀ θ ∈ Θ, IsProbabilityMeasure (μ.withDensity (fun x => (f θ x : ℝ≥0∞))))
    (hc : ∀ᵐ x ∂μ, ContDiffOn ℝ 1 (fun t => (f t x : ℝ)) Θ) :
    Nonempty (SamplingDensity Θ (fun θ => μ.withDensity (fun x => (f θ x : ℝ≥0∞)))
      (fun θ x => gradient (fun t => Real.log (f t x : ℝ)) θ)) := by
  have hi (θ : Θ) : Integrable (fun x => (f θ x : ℝ)) μ := by
    letI := hp θ θ.property
    simpa only [smul_eq_mul, mul_one] using
      (integrable_withDensity_iff_integrable_coe_smul₀ (μ := μ)
        (hm θ θ.property).aemeasurable).mp (integrable_const (1 : ℝ))
  obtain ⟨S,hS,hσ,hz⟩ := exists_sigmaFinite_carrier μ
    (fun θ : Θ => fun x => (f θ x : ℝ)) (fun θ => (hm θ θ.property).coe_nnreal_real) hi
    (hc.mono fun x hx => continuousOn_iff_continuous_restrict.mp hx.continuousOn)
  obtain ⟨B,hB,hb,h0⟩ := exists_measurable_superset_of_null hc
  let U := S ∩ Bᶜ
  have hu : MeasurableSet U := hS.inter hb.compl
  let ν := μ.restrict U
  haveI : SigmaFinite ν := by unfold ν U; infer_instance
  let a := hne.some
  let r (θ : E p) : Θ := if h : θ ∈ Θ then ⟨θ,h⟩ else ⟨a,hne.some_mem⟩
  have hr : Measurable r := by
    suffices h : Measurable (fun θ => (r θ).val) from h.subtype_mk
    have hme : Measurable (fun t => if t ∈ Θ then t else a) :=
      Measurable.ite hΘ measurable_id measurable_const
    convert! hme using 1
    funext θ
    by_cases h : θ ∈ Θ <;> simp [r,h]
  let g (θ : Θ) := U.indicator (f θ)
  have hg (θ : Θ) : Measurable (g θ) := (hm θ θ.property).indicator hu
  have hd (x) : ContDiffOn ℝ 1 (fun t => (g (r t) x : ℝ)) Θ := by
    by_cases hx : x ∈ U
    · have hfx : ContDiffOn ℝ 1 (fun t => (f t x : ℝ)) Θ :=
        of_not_not fun h => hx.2 (hB h)
      exact hfx.congr fun t ht => by simp [g,r,ht,Set.indicator_of_mem hx]
    · simp only [g, Set.indicator_of_notMem hx, NNReal.coe_zero]
      exact contDiffOn_const
  have hgm : Measurable (fun z : Θ × X => g z.1 z.2) := by
    refine measurable_coe_nnreal_real_iff.mp
      (measurable_uncurry_of_continuous_of_measurable (u := fun t : Θ => fun x => (g t x : ℝ))
        (fun x => ?_) (fun t => (hg t).coe_nnreal_real))
    convert! continuousOn_iff_continuous_restrict.mp (hd x).continuousOn using 1
    ext t
    simp [Set.restrict,r,t.property]
  have hl (t) (ht : t ∈ Θ) :
      ν.withDensity (fun x => (g (r t) x : ℝ≥0∞)) =
        μ.withDensity (fun x => (f t x : ℝ≥0∞)) := by
    rw [show ν = μ.restrict U from rfl, ← withDensity_indicator hu]
    refine withDensity_congr_ae ?_
    have hb' : ∀ᵐ x ∂μ, x ∉ B := by simpa [ae_iff] using h0
    filter_upwards [hz, hb'] with x hx hxb
    by_cases hxs : x ∈ S
    · have hxu : x ∈ U := ⟨hxs,hxb⟩
      simp only [Set.indicator_of_mem hxu, g, r, dite_eq_left ht]
    · have hxu : x ∉ U := fun h => hxs h.1
      rw [Set.indicator_of_notMem hxu, show f t x = 0 from NNReal.coe_eq_zero.mp
        (hx hxs ⟨t,ht⟩), ENNReal.coe_zero]
  letI : NeZero ν := by
    refine ⟨fun h => ?_⟩
    have hu' := (hp a hne.some_mem).measure_univ
    rw [← hl a hne.some_mem, h] at hu'
    simp at hu'
  let q (t : E p) (x : X) := probabilityReferenceWeight ν x * g (r t) x
  refine ⟨⟨ν.toFinite, q, ?_, ?_, ?_, ?_⟩⟩
  · exact (probabilityReferenceWeight_measurable.comp measurable_snd).mul
      (hgm.comp ((hr.comp measurable_fst).prodMk measurable_snd))
  · intro θ hθ
    exact (probabilityReference_density_law (hg (r θ)).aemeasurable).trans (hl θ hθ)
  · intro x
    simp only [q, NNReal.coe_mul]
    exact contDiffOn_const.mul (hd x)
  intro θ hθ x
  by_cases hx : x ∈ U
  · have hfx : ContDiffOn ℝ 1 (fun t => (f t x : ℝ)) Θ := of_not_not fun h => hx.2 (hB h)
    have ha := gradient_log_mul (fun t => f t x)
      ((hfx.contDiffAt (mem_interior_iff_mem_nhds.mp hθ)).differentiableAt one_ne_zero)
    have hq : (fun t => (q t x : ℝ)) =ᶠ[𝓝 θ]
        (fun t => (probabilityReferenceWeight ν x : ℝ) * (f t x : ℝ)) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hθ] with t ht
      simp [q,g,r,ht,Set.indicator_of_mem hx]
    rw [show (q θ x : ℝ) = _ from hq.eq_of_nhds]
    refine HasGradientAt.congr_of_eventuallyEq ?_ hq
    unfold HasGradientAt HasGradientAtFilter
    rw [mul_smul, map_smulₛₗ, conj_trivial]
    exact ha.hasFDerivAt.const_mul _
  · simp only [q, g, Set.indicator_of_notMem hx, mul_zero, NNReal.coe_zero, zero_smul]
    exact hasGradientAt_const θ _

variable {P : E p → Measure X} {s : E p → X → E p}
    (A : SamplingDensity Θ P s)

theorem measurable_at (θ) : Measurable (A.density θ) :=
  A.measurable.comp measurable_prodMk_left

theorem ac {θ} (hθ : θ ∈ Θ) : P θ ≪ A.ref := by
  rw [← A.law θ hθ]
  exact withDensity_absolutelyContinuous _ _

include A in
/-- The parameter-to-measure map, including the boundary. -/
theorem measurable_law : Measurable (fun θ : Θ => P θ) := by
  apply measurable_of_density (ν := A.ref) _ (fun θ : Θ => A.density θ)
  · exact A.measurable.comp ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)
  · exact fun θ => A.law θ θ.property

/-- The raw score is the actual logarithmic gradient almost surely. -/
theorem log_gradient {θ} (hθ : θ ∈ interior Θ) :
    ∀ᵐ x ∂P θ, HasGradientAt (fun t => Real.log (A.density t x : ℝ)) (s θ x) θ := by
  rw [← A.law θ (interior_subset hθ), ae_withDensity_iff (A.measurable_at θ).coe_nnreal_ennreal]
  refine Filter.Eventually.of_forall fun x hx => ?_
  have hn : (A.density θ x : ℝ) ≠ 0 := by exact_mod_cast hx
  have hh := (A.score θ hθ x).hasFDerivAt.log hn
  simp only [map_smulₛₗ, conj_trivial, inv_smul_smul₀ hn] at hh
  exact hh

variable {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]

private theorem prod_score (f : ι → E p → ℝ) (u : ι → E p) (θ : E p)
    (h : ∀ i, HasGradientAt (f i) (f i θ • u i) θ) :
    HasGradientAt (fun t => ∏ i, f i t) ((∏ i, f i θ) • ∑ i, u i) θ := by
  suffices hh : ∀ I : Finset ι, HasGradientAt (fun t => ∏ i ∈ I, f i t)
      ((∏ i ∈ I, f i θ) • ∑ i ∈ I, u i) θ from hh _
  intro I
  induction I using Finset.induction_on with
  | empty => simpa using hasGradientAt_const θ (1 : ℝ)
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    have ha := (h i).hasFDerivAt.mul ih.hasFDerivAt
    unfold HasGradientAt HasGradientAtFilter
    rw [add_comm (u i), smul_add, map_add]
    simpa only [HasFDerivAt, Pi.mul_def, map_smulₛₗ, conj_trivial, smul_smul, mul_comm _ (f i θ)] using ha

/-- Densities multiply while the score vectors add. The alphabets
are allowed to vary and the product may be empty. -/
def pi (M : E p → ∀ i, Measure (D i)) (t : ∀ i, E p → D i → E p)
    (B : ∀ i, SamplingDensity Θ (fun θ => M θ i) (t i))
    (h : ∀ θ ∈ Θ, ∀ i, IsProbabilityMeasure (M θ i)) :
    SamplingDensity Θ (fun θ => Measure.pi (M θ)) (fun θ x => ∑ i, t i θ (x i)) where
  ref := Measure.pi (fun i => (B i).ref)
  density θ x := ∏ i, (B i).density θ (x i)
  measurable := Finset.measurable_fun_prod _ fun i _ =>
    (B i).measurable.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  law θ hθ := by
    letI := h θ hθ
    exact (pi_nnreal_density (fun i => (B i).ref) (M θ) (fun i => (B i).density θ)
      (fun i => (B i).measurable_at θ) (fun i => ((B i).law θ hθ).symm)).symm
  smooth x := by
    simp only [NNReal.coe_prod]
    suffices hd : ∀ I : Finset ι, ContDiffOn ℝ 1
        (fun θ => ∏ i ∈ I, ((B i).density θ (x i) : ℝ)) Θ from hd _
    intro I
    induction I using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
    | @insert i I hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((B i).smooth (x i)).mul ih
  score θ hθ x := by
    simp only [NNReal.coe_prod]
    exact prod_score (fun i z => ((B i).density z (x i) : ℝ))
      (fun i => t i θ (x i)) θ (fun i => (B i).score θ hθ (x i))

end SamplingDensity
namespace DominatedSite
variable {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (M : DominatedSite Θ D)

/-- The original one-site likelihood, including all boundary laws.
The interior score is exactly the sum from the manuscript. -/
def samplingDensity (hΘ : MeasurableSet Θ) (hne : Θ.Nonempty) :
    SamplingDensity Θ M.law M.gradientSum :=
  SamplingDensity.pi M.recordLaw (fun i θ => M.recordGradient θ i)
    (fun i => Classical.choice (SamplingDensity.exists_of_smooth hΘ hne (M.ref i)
      (M.density i) (M.measurable i) (M.probability i) (M.smooth i)))
    (fun θ hθ i => M.probability i θ hθ)

theorem score_likelihood (hΘ : MeasurableSet Θ) {θ} (hθ : θ ∈ interior Θ) :
    ∀ᵐ x ∂M.law θ, HasGradientAt
      (fun t => Real.log ((M.samplingDensity hΘ ⟨θ,interior_subset hθ⟩).density t x : ℝ))
      (M.gradientSum θ x) θ :=
  (M.samplingDensity hΘ _).log_gradient hθ

end DominatedSite

end FormalDP
end
