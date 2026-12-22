import FormalDP.PrivateStatistics.Risk.ScalarProfileAverage
import FormalDP.Probability.IntervalTranslation
import FormalDP.Probability.WeakConvergence
import FormalDP.Probability.RealMomentCompactness
import FormalDP.Privacy.ProfileWeakClosure

/-! Actual interval averages and their additive weak limits. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP
namespace ProfileKernel

/-- The actual scalar Følner average over the interval `[-T,T]`. -/
def scalarFolnerAverage {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (T : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) : ProfileKernel κ ℝ ℝ :=
  scalarProfileAverage K (uniformLocationLaw 0 (2 * T)) hκ hκ1

/-- The zero-input marginal of the actual interval average. -/
def scalarFolnerZeroLaw {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (T : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) : ProbabilityMeasure ℝ :=
  ⟨(scalarFolnerAverage K T hκ hκ1).kernel 0, inferInstance⟩

/-- Interval averaging never increases worst-case extended quadratic risk. -/
theorem scalarFolnerAverage_worstSecondMoment_le {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ) (T : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (⨆ x, scalarCenteredSecondMoment (scalarFolnerAverage K T hκ hκ1) x) ≤
      ⨆ x, scalarCenteredSecondMoment K x :=
  scalarCenteredSecondMoment_scalarProfileAverage_iSup_le K
    (uniformLocationLaw 0 (2 * T)) hκ hκ1

/-- The zero-input laws inherit the original uniform risk bound. -/
theorem scalarFolnerZeroLaw_secondMoment_le {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ) (T : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {C : ℝ≥0∞} (hC : (⨆ x, scalarCenteredSecondMoment K x) ≤ C) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂(scalarFolnerZeroLaw K T hκ hκ1 : Measure ℝ)) ≤ C := by
  change (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂(scalarFolnerAverage K T hκ hκ1).kernel 0) ≤ C
  have h := (le_iSup (scalarCenteredSecondMoment (scalarFolnerAverage K T hκ hκ1)) 0).trans
    ((scalarFolnerAverage_worstSecondMoment_le K T hκ hκ1).trans hC)
  simpa only [scalarFolnerZeroLaw, scalarCenteredSecondMoment, sub_zero] using h

/-- Each averaged fiber is TV-close to the translate of the zero fiber; the
error comes only from the translated averaging interval. -/
theorem scalarFolnerAverage_probabilityTV_le {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ) (T x : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    probabilityTV
      (translatedProbabilityMeasure x (scalarFolnerZeroLaw K T hκ hκ1) : Measure ℝ)
      ((scalarFolnerAverage K T hκ hκ1).kernel x) ≤
      probabilityTV (uniformLocationLaw 0 (2 * T)) (uniformLocationLaw x (2 * T)) := by
  let π := uniformLocationLaw 0 (2 * T)
  have hm : Measurable (fun a : ℝ => a + x) := by fun_prop
  letI : IsProbabilityMeasure (π.map (fun a => a + x)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have h := scalarProfileAverage_probabilityTV_le_shift K π hκ hκ1 x 0
  rw [← scalarProfileAverage_translated_eq_shifted K π hκ hκ1 x] at h
  simp only [translated_kernel_apply, zero_add] at h
  letI : IsProbabilityMeasure
      (((scalarProfileAverage K π hκ hκ1).kernel x).map (fun z => z - x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hh := probabilityTV_map_le
    ((scalarProfileAverage K π hκ hκ1).kernel 0)
    (((scalarProfileAverage K π hκ hκ1).kernel x).map (fun z => z - x))
    (fun z : ℝ => x + z) (by fun_prop)
  simp only [Measure.map_map (show Measurable (fun z : ℝ => x + z) by fun_prop)
    (show Measurable (fun z : ℝ => z - x) by fun_prop),
    show (fun z : ℝ => x + z) ∘ (fun z : ℝ => z - x) = id by funext z; simp,
    Measure.map_id] at hh
  have he : π.map (fun a => a + x) = uniformLocationLaw x (2 * T) :=
    uniformLocationLaw_shift_map_add T x
  simpa only [π, scalarFolnerAverage, scalarFolnerZeroLaw, translatedProbabilityMeasure_coe, ProbabilityMeasure.coe_mk, he] using hh.trans h

/-- A single weak limit at zero determines every averaged fiber along the
same sequence of expanding intervals. -/
theorem scalarFolnerAverage_tendsto_additive_of_zero {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop) (μ : ProbabilityMeasure ℝ)
    (hμ : Tendsto (fun n => scalarFolnerZeroLaw K (T n) hκ hκ1) atTop (𝓝 μ)) :
    ∀ x : ℝ, Tendsto (β := ProbabilityMeasure ℝ)
      (fun n => ⟨(scalarFolnerAverage K (T n) hκ hκ1).kernel x, inferInstance⟩)
      atTop (𝓝 (translatedProbabilityMeasure x μ)) := by
  intro x
  have htrans := translatedProbabilityMeasure_tendsto x _ μ hμ
  apply probabilityMeasure_tendsto_of_varying_probabilityTV _ _ _ htrans
  have hbound := (uniformLocationLaw_probabilityTV_shift_tendsto_zero x).comp hT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => bot_le)
  intro n
  exact scalarFolnerAverage_probabilityTV_le K (T n) x hκ hκ1

/-- Every finite-risk scalar profile kernel admits an additive profile kernel
with no larger second moment. The noise and kernel are constructed by the
actual interval-average subsequence, rather than supplied as assumptions. -/
theorem exists_additiveProfile_of_finite_worstSecondMoment {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hRisk : (⨆ x, scalarCenteredSecondMoment K x) ≤ C) :
    ∃ (μ : ProbabilityMeasure ℝ) (A : ProfileKernel κ ℝ ℝ),
      (∀ x : ℝ, A.kernel x = (μ : Measure ℝ).map (fun z => x + z)) ∧
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂(μ : Measure ℝ)) ≤ C := by
  let laws : ℕ → ProbabilityMeasure ℝ := fun n =>
    scalarFolnerZeroLaw K ((n + 1 : ℕ) : ℝ) hκ hκ1
  obtain ⟨u, μ, hu, hconv, hmoment⟩ :=
    probabilityMeasure_exists_subseq_tendsto_of_uniform_secondMoment_ennreal
      laws C hC (fun n => scalarFolnerZeroLaw_secondMoment_le K _ hκ hκ1 hRisk)
  have hT : Tendsto (fun n => ((u n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hu.tendsto_atTop)
  have hweak := scalarFolnerAverage_tendsto_additive_of_zero K hκ hκ1
    (fun n => ((u n + 1 : ℕ) : ℝ)) hT μ hconv
  refine ⟨μ, additiveOfWeakLimit
    (fun n => scalarFolnerAverage K ((u n + 1 : ℕ) : ℝ) hκ hκ1) μ hweak, ?_, hmoment⟩
  intro x
  exact additiveOfWeakLimit_kernel_apply _ μ hweak x

end ProfileKernel
end FormalDP
