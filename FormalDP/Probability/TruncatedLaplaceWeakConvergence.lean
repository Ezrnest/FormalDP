import FormalDP.Probability.TruncatedLaplace
import FormalDP.Probability.TruncatedLaplaceLimits
import FormalDP.Probability.UniformInterval
import FormalDP.Probability.WeakConvergence
import FormalDP.Probability.Laplace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Weak continuity of the finite truncated-Laplace laws

The law is represented by the actual normalized density from
`Probability/TruncatedLaplace`.  The convergence theorem below derives weak
convergence from convergence of the two positive parameters; no density or
output-law convergence is supplied as an assumption.
-/

noncomputable section

open MeasureTheory Filter Set BoundedContinuousFunction
open scoped ENNReal NNReal Topology Interval BoundedContinuousFunction

namespace FormalDP

/-- The probability-measure packaging of a positive truncated-Laplace law. -/
def truncatedLaplaceProbabilityMeasure (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    ProbabilityMeasure ℝ :=
  ⟨truncatedLaplaceLaw κ L, truncatedLaplaceLaw_isProbability κ L hκ hL⟩

@[simp] theorem truncatedLaplaceProbabilityMeasure_coe
    (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (truncatedLaplaceProbabilityMeasure κ L hκ hL : Measure ℝ) =
      truncatedLaplaceLaw κ L := rfl

theorem truncatedLaplaceLaw_integral_eq_pdf_integral
    (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) (f : ℝ →ᵇ ℝ) :
    (∫ x, f x ∂truncatedLaplaceLaw κ L) =
      ∫ x, f x * truncatedLaplacePDF κ L x ∂(volume : Measure ℝ) := by
  rw [truncatedLaplaceLaw,
    integral_withDensity_eq_integral_toReal_smul
      (truncatedLaplacePDF_measurable κ L).ennreal_ofReal
      (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (truncatedLaplacePDF_nonneg κ L x hκ hL)]
  simp [smul_eq_mul]
  ring

private theorem truncatedLaplaceNormalizer_tendsto
    {κ₀ L₀ : ℝ} (hκ₀ : 0 < κ₀) (hL₀ : 0 < L₀)
    {κs Ls : ℕ → ℝ} (hκs : Tendsto κs atTop (𝓝 κ₀))
    (hLs : Tendsto Ls atTop (𝓝 L₀)) :
    Tendsto (fun n => truncatedLaplaceNormalizer (κs n) (Ls n)) atTop
      (𝓝 (truncatedLaplaceNormalizer κ₀ L₀)) := by
  have hprod : Tendsto (fun n => κs n * Ls n) atTop (𝓝 (κ₀ * L₀)) :=
    hκs.mul hLs
  have hexp : Tendsto (fun n => Real.exp (-(κs n * Ls n))) atTop
      (𝓝 (Real.exp (-(κ₀ * L₀)))) := by
    exact Real.continuous_exp.continuousAt.tendsto.comp hprod.neg
  have hden : 1 - Real.exp (-(κ₀ * L₀)) ≠ 0 := by
    have hpos : 0 < κ₀ * L₀ := mul_pos hκ₀ hL₀
    have hlt : Real.exp (-(κ₀ * L₀)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hden' : Tendsto (fun n => 2 * (1 - Real.exp (-(κs n * Ls n)))) atTop
      (𝓝 (2 * (1 - Real.exp (-(κ₀ * L₀))))) := by
    simpa only [mul_sub] using (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hexp)))
  have hden'' : 2 * (1 - Real.exp (-(κ₀ * L₀))) ≠ 0 := by
    positivity
  unfold truncatedLaplaceNormalizer
  convert (hκs.div hden' hden'') using 1
  · funext n
    congr 2
    ring
  · congr 2
    ring

private theorem truncatedLaplacePDF_tendsto_ae
    {κ₀ L₀ : ℝ} (hκ₀ : 0 < κ₀) (hL₀ : 0 < L₀)
    {κs Ls : ℕ → ℝ} (hκs : Tendsto κs atTop (𝓝 κ₀))
    (hLs : Tendsto Ls atTop (𝓝 L₀)) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n => truncatedLaplacePDF (κs n) (Ls n) x) atTop
        (𝓝 (truncatedLaplacePDF κ₀ L₀ x)) := by
  have hnorm := truncatedLaplaceNormalizer_tendsto hκ₀ hL₀ hκs hLs
  have hgood : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({-L₀, L₀} : Set ℝ) := by
    rw [ae_iff]
    have hcompl : {x : ℝ | ¬ x ∉ ({-L₀, L₀} : Set ℝ)} =
        ({-L₀, L₀} : Set ℝ) := by
      ext x
      change ¬ x ∉ ({-L₀, L₀} : Set ℝ) ↔ x ∈ ({-L₀, L₀} : Set ℝ)
      change ¬ (¬ (x = -L₀ ∨ x = L₀)) ↔ (x = -L₀ ∨ x = L₀)
      exact ⟨Classical.not_not.mp, fun h => Classical.not_not.mpr h⟩
    rw [hcompl]
    exact (Set.Finite.measure_zero (by simp : ({-L₀, L₀} : Set ℝ).Finite) volume)
  filter_upwards [hgood] with x hx
  have hxlow : x ≠ -L₀ := by
    intro h
    apply hx
    simp [h]
  have hxhigh : x ≠ L₀ := by
    intro h
    apply hx
    simp [h]
  have hleft : ∀ᶠ n in atTop, (-Ls n ≤ x ↔ -L₀ ≤ x) := by
    by_cases h : -L₀ < x
    · have hev : ∀ᶠ n in atTop, -x < Ls n :=
        hLs.eventually (eventually_gt_nhds (by linarith))
      filter_upwards [hev] with n hn
      have hnleft : -Ls n ≤ x := by linarith
      constructor
      · intro _
        exact le_of_lt h
      · intro _
        exact hnleft
    · have hlt : x < -L₀ := lt_of_le_of_ne (le_of_not_gt h) hxlow
      have hev : ∀ᶠ n in atTop, Ls n < -x :=
        hLs.eventually (eventually_lt_nhds (by linarith))
      filter_upwards [hev] with n hn
      have hnleft : ¬(-Ls n ≤ x) := by linarith
      have hleft₀ : ¬(-L₀ ≤ x) := by linarith
      constructor
      · intro hbad
        exact False.elim (hnleft hbad)
      · intro hbad
        exact False.elim (hleft₀ hbad)
  have hright : ∀ᶠ n in atTop, (x ≤ Ls n ↔ x ≤ L₀) := by
    by_cases h : x < L₀
    · have hev : ∀ᶠ n in atTop, x < Ls n :=
        hLs.eventually (eventually_gt_nhds h)
      filter_upwards [hev] with n hn
      have hnright : x ≤ Ls n := le_of_lt hn
      constructor
      · intro _
        exact le_of_lt h
      · intro _
        exact hnright
    · have hlt : L₀ < x := lt_of_le_of_ne (le_of_not_gt h) hxhigh.symm
      have hev : ∀ᶠ n in atTop, Ls n < x :=
        hLs.eventually (eventually_lt_nhds hlt)
      filter_upwards [hev] with n hn
      have hnright : ¬(x ≤ Ls n) := by linarith
      have hright₀ : ¬(x ≤ L₀) := by linarith
      constructor
      · intro hbad
        exact False.elim (hnright hbad)
      · intro hbad
        exact False.elim (hright₀ hbad)
  have hmem : ∀ᶠ n in atTop,
      (x ∈ Set.Icc (-Ls n) (Ls n) ↔ x ∈ Set.Icc (-L₀) L₀) := by
    filter_upwards [hleft, hright] with n hnleft hnright
    exact and_congr hnleft hnright
  have hweight : Tendsto (fun n => truncatedLaplaceWeight (κs n) x) atTop
      (𝓝 (truncatedLaplaceWeight κ₀ x)) := by
    unfold truncatedLaplaceWeight
    have harg : Tendsto (fun n => -(κs n * |x|)) atTop (𝓝 (-(κ₀ * |x|))) :=
      (hκs.mul tendsto_const_nhds).neg
    convert Real.continuous_exp.continuousAt.tendsto.comp harg using 1
    · funext n
      congr 1
      ring
    · congr 1
      ring
  have hbase : Tendsto
      (fun n => truncatedLaplaceNormalizer (κs n) (Ls n) *
        truncatedLaplaceWeight (κs n) x) atTop
      (𝓝 (truncatedLaplaceNormalizer κ₀ L₀ * truncatedLaplaceWeight κ₀ x)) :=
    hnorm.mul hweight
  by_cases hx₀ : x ∈ Set.Icc (-L₀) L₀
  · have heq : ∀ᶠ n in atTop,
        (truncatedLaplaceNormalizer (κs n) (Ls n) *
          truncatedLaplaceWeight (κs n) x) =
          truncatedLaplacePDF (κs n) (Ls n) x := by
      filter_upwards [hmem] with n hn
      have hxn : x ∈ Set.Icc (-Ls n) (Ls n) := hn.mpr hx₀
      simp [truncatedLaplacePDF, hxn]
    have hlim := hbase.congr' heq
    simpa [truncatedLaplacePDF, hx₀] using hlim
  · have heq : ∀ᶠ n in atTop,
        (0 : ℝ) = truncatedLaplacePDF (κs n) (Ls n) x := by
      filter_upwards [hmem] with n hn
      have hxn : x ∉ Set.Icc (-Ls n) (Ls n) := by
        intro hxn
        exact hx₀ (hn.mp hxn)
      simp [truncatedLaplacePDF, hxn]
    have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds
    have hlim' := hlim.congr' heq
    simpa [truncatedLaplacePDF, hx₀] using hlim'

/-- Positive decay and support parameters give weak continuity of the actual
truncated-Laplace probability laws. -/
theorem truncatedLaplaceProbabilityMeasure_tendsto
    {κ₀ L₀ : ℝ} (hκ₀ : 0 < κ₀) (hL₀ : 0 < L₀)
    (κs Ls : ℕ → ℝ) (hκs_pos : ∀ n, 0 < κs n) (hLs_pos : ∀ n, 0 < Ls n)
    (hκs : Tendsto κs atTop (𝓝 κ₀)) (hLs : Tendsto Ls atTop (𝓝 L₀)) :
    Tendsto
      (fun n => truncatedLaplaceProbabilityMeasure (κs n) (Ls n)
        (hκs_pos n) (hLs_pos n)) atTop
      (𝓝 (truncatedLaplaceProbabilityMeasure κ₀ L₀ hκ₀ hL₀)) := by
  let pdfs : ℕ → ℝ → ℝ := fun n => truncatedLaplacePDF (κs n) (Ls n)
  let pdf₀ : ℝ → ℝ := truncatedLaplacePDF κ₀ L₀
  have hpdf_int (n : ℕ) : Integrable (pdfs n) (volume : Measure ℝ) := by
    dsimp [pdfs]
    exact truncatedLaplacePDF_integrable (κs n) (Ls n) (hκs_pos n) (hLs_pos n)
  have hpdf₀_int : Integrable pdf₀ (volume : Measure ℝ) :=
    truncatedLaplacePDF_integrable κ₀ L₀ hκ₀ hL₀
  have hpdf_nonneg (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ pdfs n x := by
    filter_upwards [] with x
    exact truncatedLaplacePDF_nonneg (κs n) (Ls n) x (hκs_pos n) (hLs_pos n)
  have hpdf₀_nonneg : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ pdf₀ x := by
    filter_upwards [] with x
    exact truncatedLaplacePDF_nonneg κ₀ L₀ x hκ₀ hL₀
  have hpdf_mass (n : ℕ) : ∫ x, pdfs n x ∂(volume : Measure ℝ) = 1 := by
    dsimp [pdfs]
    exact truncatedLaplacePDF_integral (κs n) (Ls n) (hκs_pos n) (hLs_pos n)
  have hpdf₀_mass : ∫ x, pdf₀ x ∂(volume : Measure ℝ) = 1 :=
    truncatedLaplacePDF_integral κ₀ L₀ hκ₀ hL₀
  have hpdf_tendsto : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n => pdfs n x) atTop (𝓝 (pdf₀ x)) := by
    simpa [pdfs, pdf₀] using
      (truncatedLaplacePDF_tendsto_ae hκ₀ hL₀ hκs hLs)
  let P : ℕ → ProbabilityMeasure ℝ := fun n =>
    truncatedLaplaceProbabilityMeasure (κs n) (Ls n) (hκs_pos n) (hLs_pos n)
  let P₀ : ProbabilityMeasure ℝ :=
    truncatedLaplaceProbabilityMeasure κ₀ L₀ hκ₀ hL₀
  have hP (n : ℕ) : (P n : Measure ℝ) =
      (volume : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (pdfs n x)) := by
    simp [P, pdfs, truncatedLaplaceProbabilityMeasure, truncatedLaplaceLaw]
  have hP₀ : (P₀ : Measure ℝ) =
      (volume : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (pdf₀ x)) := by
    simp [P₀, pdf₀, truncatedLaplaceProbabilityMeasure, truncatedLaplaceLaw]
  have hweak := probabilityMeasure_tendsto_of_density_ae
    (volume : Measure ℝ) pdfs pdf₀ hpdf_int hpdf₀_int hpdf_nonneg hpdf₀_nonneg
    hpdf_mass hpdf₀_mass hpdf_tendsto P P₀ hP hP₀
  simpa [P, P₀] using hweak

/-- The positive-rate untruncated Laplace target, packaged as a probability
measure at inverse rate scale. -/
def laplaceRateProbabilityMeasure (κ : ℝ) (hκ : 0 < κ) :
    ProbabilityMeasure ℝ :=
  ⟨laplaceLocationLaw 0 κ⁻¹, laplaceLocationLaw_probability 0 κ⁻¹⟩

@[simp] theorem laplaceRateProbabilityMeasure_coe
    (κ : ℝ) (hκ : 0 < κ) :
    (laplaceRateProbabilityMeasure κ hκ : Measure ℝ) =
      laplaceLocationLaw 0 κ⁻¹ := rfl

private theorem laplaceLocationPDF_integral
    (κ : ℝ) (hκ : 0 < κ) :
    (∫ x, laplaceLocationPDF 0 κ⁻¹ x) = 1 := by
  have hprob : laplaceLocationLaw 0 κ⁻¹ Set.univ = (1 : ℝ≥0∞) := by
    simp
  rw [← laplaceLocationPDF_law 0 (inv_pos.mpr hκ)] at hprob
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (laplaceLocationPDF_integrable 0 (inv_pos.mpr hκ))
      (Filter.Eventually.of_forall (fun x =>
        laplaceLocationPDF_nonneg 0 x (inv_pos.mpr hκ)))] at hprob
  simpa using hprob

private theorem truncatedLaplaceNormalizer_tendsto_of_radius_atTop
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (κs Ls : ℕ → ℝ)
    (hκs_pos : ∀ n, 0 < κs n)
    (hκs : Tendsto κs atTop (𝓝 κ₀))
    (hLs : Tendsto Ls atTop atTop) :
    Tendsto (fun n => truncatedLaplaceNormalizer (κs n) (Ls n)) atTop
      (𝓝 (κ₀ / 2)) := by
  have hκevent : ∀ᶠ n in atTop, κ₀ / 2 ≤ κs n :=
    hκs.eventually (eventually_ge_nhds (by linarith : κ₀ / 2 < κ₀))
  have hκL_lower : Tendsto (fun n => (κ₀ / 2) * Ls n) atTop atTop :=
    hLs.const_mul_atTop (by linarith)
  have hL_nonneg : ∀ᶠ n in atTop, 0 ≤ Ls n :=
    hLs.eventually (eventually_ge_atTop (0 : ℝ))
  have hκL_bound : ∀ᶠ n in atTop,
      (κ₀ / 2) * Ls n ≤ κs n * Ls n := by
    filter_upwards [hκevent, hL_nonneg] with n hnκ hnL
    exact mul_le_mul_of_nonneg_right hnκ hnL
  have hκL : Tendsto (fun n => κs n * Ls n) atTop atTop :=
    tendsto_atTop_mono' atTop hκL_bound hκL_lower
  have hzero : Tendsto (fun n => Real.exp (-(κs n * Ls n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hκL
  have hden : Tendsto
      (fun n => 2 * (1 - Real.exp (-(κs n * Ls n)))) atTop (𝓝 (2 : ℝ)) := by
    have hone : Tendsto (fun n => 1 - Real.exp (-(κs n * Ls n))) atTop (𝓝 1) := by
      simpa using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hzero)
    simpa using (tendsto_const_nhds.mul hone)
  have hquot : Tendsto
      (fun n => κs n / (2 * (1 - Real.exp (-(κs n * Ls n))))) atTop
      (𝓝 (κ₀ / 2)) := by
    exact hκs.div hden (by norm_num)
  refine hquot.congr' ?_
  filter_upwards [Filter.Eventually.of_forall hκs_pos,
    hLs.eventually (eventually_gt_atTop (0 : ℝ))] with n hnκ hnL
  unfold truncatedLaplaceNormalizer
  congr 2
  ring

private theorem truncatedLaplacePDF_tendsto_laplaceLocationPDF_of_radius_atTop
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (κs Ls : ℕ → ℝ)
    (hκs_pos : ∀ n, 0 < κs n)
    (hκs : Tendsto κs atTop (𝓝 κ₀))
    (hLs : Tendsto Ls atTop atTop) :
    ∀ x : ℝ, Tendsto
      (fun n => truncatedLaplacePDF (κs n) (Ls n) x) atTop
      (𝓝 (laplaceLocationPDF 0 κ₀⁻¹ x)) := by
  have hnorm := truncatedLaplaceNormalizer_tendsto_of_radius_atTop
    hκ₀ κs Ls hκs_pos hκs hLs
  intro x
  have hweight : Tendsto
      (fun n => truncatedLaplaceWeight (κs n) x) atTop
      (𝓝 (truncatedLaplaceWeight κ₀ x)) := by
    unfold truncatedLaplaceWeight
    have harg : Tendsto (fun n => -(κs n * |x|)) atTop
        (𝓝 (-(κ₀ * |x|))) := (hκs.mul tendsto_const_nhds).neg
    convert Real.continuous_exp.continuousAt.tendsto.comp harg using 1
    · funext n
      congr 1
      ring
    · congr 1
      ring
  have hbase : Tendsto
      (fun n => truncatedLaplaceNormalizer (κs n) (Ls n) *
        truncatedLaplaceWeight (κs n) x) atTop
      (𝓝 ((κ₀ / 2) * truncatedLaplaceWeight κ₀ x)) := by
    simpa using hnorm.mul hweight
  have hinside : ∀ᶠ n in atTop, x ∈ Set.Icc (-Ls n) (Ls n) := by
    filter_upwards [hLs.eventually (eventually_gt_atTop |x|)] with n hn
    constructor
    · linarith [neg_le_abs x]
    · linarith [le_abs_self x]
  have heq : ∀ᶠ n in atTop,
      (truncatedLaplaceNormalizer (κs n) (Ls n) *
        truncatedLaplaceWeight (κs n) x) =
        truncatedLaplacePDF (κs n) (Ls n) x := by
    filter_upwards [hinside] with n hn
    simp [truncatedLaplacePDF, hn]
  have hlim := hbase.congr' heq
  have htarget : (κ₀ / 2) * truncatedLaplaceWeight κ₀ x =
      laplaceLocationPDF 0 κ₀⁻¹ x := by
    unfold truncatedLaplaceWeight
    rw [laplaceLocationPDF_eq_exp 0 x (inv_pos.mpr hκ₀)]
    simp only [sub_zero]
    field_simp [hκ₀.ne']
  rw [htarget] at hlim
  exact hlim

/-- If the positive decay rates converge and the positive support radii diverge,
the actual truncated laws converge weakly to the corresponding untruncated
Laplace location law. -/
theorem truncatedLaplaceProbabilityMeasure_tendsto_of_radius_tendsto_atTop
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (κs Ls : ℕ → ℝ)
    (hκs_pos : ∀ n, 0 < κs n) (hLs_pos : ∀ n, 0 < Ls n)
    (hκs : Tendsto κs atTop (𝓝 κ₀))
    (hLs : Tendsto Ls atTop atTop) :
    Tendsto
      (fun n => truncatedLaplaceProbabilityMeasure (κs n) (Ls n)
        (hκs_pos n) (hLs_pos n)) atTop
      (𝓝 (laplaceRateProbabilityMeasure κ₀ hκ₀)) := by
  let pdfs : ℕ → ℝ → ℝ := fun n => truncatedLaplacePDF (κs n) (Ls n)
  let pdf₀ : ℝ → ℝ := laplaceLocationPDF 0 κ₀⁻¹
  have hpdf_int (n : ℕ) : Integrable (pdfs n) (volume : Measure ℝ) := by
    dsimp [pdfs]
    exact truncatedLaplacePDF_integrable (κs n) (Ls n) (hκs_pos n) (hLs_pos n)
  have hpdf₀_int : Integrable pdf₀ (volume : Measure ℝ) := by
    exact laplaceLocationPDF_integrable 0 (inv_pos.mpr hκ₀)
  have hpdf_nonneg (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ pdfs n x := by
    filter_upwards [] with x
    exact truncatedLaplacePDF_nonneg (κs n) (Ls n) x (hκs_pos n) (hLs_pos n)
  have hpdf₀_nonneg : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ pdf₀ x := by
    filter_upwards [] with x
    exact laplaceLocationPDF_nonneg 0 x (inv_pos.mpr hκ₀)
  have hpdf_mass (n : ℕ) : ∫ x, pdfs n x ∂(volume : Measure ℝ) = 1 := by
    dsimp [pdfs]
    exact truncatedLaplacePDF_integral (κs n) (Ls n) (hκs_pos n) (hLs_pos n)
  have hpdf₀_mass : ∫ x, pdf₀ x ∂(volume : Measure ℝ) = 1 := by
    exact laplaceLocationPDF_integral κ₀ hκ₀
  have hpdf_tendsto : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n => pdfs n x) atTop (𝓝 (pdf₀ x)) := by
    filter_upwards [] with x
    simpa [pdfs, pdf₀] using
      truncatedLaplacePDF_tendsto_laplaceLocationPDF_of_radius_atTop
        hκ₀ κs Ls hκs_pos hκs hLs x
  let P : ℕ → ProbabilityMeasure ℝ := fun n =>
    truncatedLaplaceProbabilityMeasure (κs n) (Ls n) (hκs_pos n) (hLs_pos n)
  let P₀ : ProbabilityMeasure ℝ := laplaceRateProbabilityMeasure κ₀ hκ₀
  have hP (n : ℕ) : (P n : Measure ℝ) =
      (volume : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (pdfs n x)) := by
    simp [P, pdfs, truncatedLaplaceProbabilityMeasure, truncatedLaplaceLaw]
  have hP₀ : (P₀ : Measure ℝ) =
      (volume : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (pdf₀ x)) := by
    dsimp [P₀, laplaceRateProbabilityMeasure, pdf₀]
    exact (laplaceLocationPDF_law 0 (inv_pos.mpr hκ₀)).symm
  have hweak := probabilityMeasure_tendsto_of_density_ae
    (volume : Measure ℝ) pdfs pdf₀ hpdf_int hpdf₀_int hpdf_nonneg hpdf₀_nonneg
    hpdf_mass hpdf₀_mass hpdf_tendsto P P₀ hP hP₀
  simpa [P, P₀] using hweak

/-! ## The zero-rate finite-radius endpoint -/

/-- The uniform law on the symmetric interval `[-L, L]`, packaged as a
probability measure using its actual location-family law. -/
def uniformRadiusProbabilityMeasure (L : ℝ) (hL : 0 < L) : ProbabilityMeasure ℝ :=
  ⟨uniformLocationLaw 0 (2 * L), inferInstance⟩

@[simp] theorem uniformRadiusProbabilityMeasure_coe
    (L : ℝ) (hL : 0 < L) :
    (uniformRadiusProbabilityMeasure L hL : Measure ℝ) =
      uniformLocationLaw 0 (2 * L) := rfl

private theorem truncatedLaplacePDF_tendsto_uniformRadiusPDF_ae
    {L₀ : ℝ} (hL₀ : 0 < L₀) (r L : ℕ → ℝ)
    (hr_pos : ∀ n, 0 < r n) (hL_pos : ∀ n, 0 < L n)
    (hr : Tendsto r atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 L₀)) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n => truncatedLaplacePDF (r n) (L n) x) atTop
        (𝓝 (uniformRadiusPDF L₀ x)) := by
  have hgood : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({-L₀, L₀} : Set ℝ) := by
    rw [ae_iff]
    have hcompl : {x : ℝ | ¬ x ∉ ({-L₀, L₀} : Set ℝ)} =
        ({-L₀, L₀} : Set ℝ) := by
      ext x
      change ¬ x ∉ ({-L₀, L₀} : Set ℝ) ↔ x ∈ ({-L₀, L₀} : Set ℝ)
      change ¬ (¬ (x = -L₀ ∨ x = L₀)) ↔ (x = -L₀ ∨ x = L₀)
      exact ⟨Classical.not_not.mp, fun h => Classical.not_not.mpr h⟩
    rw [hcompl]
    exact (Set.Finite.measure_zero (by simp : ({-L₀, L₀} : Set ℝ).Finite) volume)
  filter_upwards [hgood] with x hx
  have hxneg : x ≠ -L₀ := by
    intro h
    apply hx
    simp [h]
  have hxpos : x ≠ L₀ := by
    intro h
    apply hx
    simp [h]
  exact truncatedLaplacePDF_tendsto_uniformRadiusPDF
    hL₀ r L hr_pos hL_pos hr hL hxneg hxpos

/-- If the positive truncated-Laplace rates vanish while the positive radii
converge, the actual laws converge weakly to the corresponding uniform law. -/
theorem truncatedLaplaceProbabilityMeasure_tendsto_of_rate_tendsto_zero
    {L₀ : ℝ} (hL₀ : 0 < L₀) (r L : ℕ → ℝ)
    (hr_pos : ∀ n, 0 < r n) (hL_pos : ∀ n, 0 < L n)
    (hr : Tendsto r atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 L₀)) :
    Tendsto
      (fun n => truncatedLaplaceProbabilityMeasure (r n) (L n)
        (hr_pos n) (hL_pos n)) atTop
      (𝓝 (uniformRadiusProbabilityMeasure L₀ hL₀)) := by
  let pdfs : ℕ → ℝ → ℝ := fun n => truncatedLaplacePDF (r n) (L n)
  let pdf₀ : ℝ → ℝ := uniformRadiusPDF L₀
  have hpdf_int (n : ℕ) : Integrable (pdfs n) (volume : Measure ℝ) := by
    dsimp [pdfs]
    exact truncatedLaplacePDF_integrable (r n) (L n) (hr_pos n) (hL_pos n)
  have hpdf₀_int : Integrable pdf₀ (volume : Measure ℝ) := by
    exact uniformRadiusPDF_integrable L₀ hL₀
  have hpdf_nonneg (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ pdfs n x := by
    filter_upwards [] with x
    exact truncatedLaplacePDF_nonneg (r n) (L n) x (hr_pos n) (hL_pos n)
  have hpdf₀_nonneg : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ pdf₀ x := by
    filter_upwards [] with x
    exact uniformRadiusPDF_nonneg L₀ x hL₀
  have hpdf_mass (n : ℕ) : ∫ x, pdfs n x ∂(volume : Measure ℝ) = 1 := by
    dsimp [pdfs]
    exact truncatedLaplacePDF_integral (r n) (L n) (hr_pos n) (hL_pos n)
  have hpdf₀_mass : ∫ x, pdf₀ x ∂(volume : Measure ℝ) = 1 := by
    exact uniformRadiusPDF_integral L₀ hL₀
  have hpdf_tendsto : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n => pdfs n x) atTop (𝓝 (pdf₀ x)) := by
    simpa [pdfs, pdf₀] using
      (truncatedLaplacePDF_tendsto_uniformRadiusPDF_ae
        hL₀ r L hr_pos hL_pos hr hL)
  let P : ℕ → ProbabilityMeasure ℝ := fun n =>
    truncatedLaplaceProbabilityMeasure (r n) (L n) (hr_pos n) (hL_pos n)
  let P₀ : ProbabilityMeasure ℝ := uniformRadiusProbabilityMeasure L₀ hL₀
  have hP (n : ℕ) : (P n : Measure ℝ) =
      (volume : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (pdfs n x)) := by
    simp [P, pdfs, truncatedLaplaceProbabilityMeasure, truncatedLaplaceLaw]
  have hP₀ : (P₀ : Measure ℝ) =
      (volume : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (pdf₀ x)) := by
    dsimp [P₀, uniformRadiusProbabilityMeasure, pdf₀]
    exact (uniformRadiusPDF_law L₀ hL₀).symm
  have hweak := probabilityMeasure_tendsto_of_density_ae
    (volume : Measure ℝ) pdfs pdf₀ hpdf_int hpdf₀_int hpdf_nonneg hpdf₀_nonneg
    hpdf_mass hpdf₀_mass hpdf_tendsto P P₀ hP hP₀
  simpa [P, P₀] using hweak

end FormalDP
