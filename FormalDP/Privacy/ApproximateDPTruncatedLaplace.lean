import FormalDP.Probability.TruncatedLaplace
import FormalDP.Probability.Kernels
import FormalDP.Privacy.ApproximateDP
import FormalDP.Privacy.DPProfile
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Approximate-DP bounds for truncated Laplace location laws

For positive decay and radius, this file gives the event-wise likelihood-ratio
bound on the common support and the exposed-boundary correction for a shift of
at most one support radius.  The profile-calibrated corollary is stated with
its normalization equation explicit; this keeps the endpoint and calibration
obligations visible to callers.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace FormalDP

/-! ### Location density and law -/

/-- Truncated Laplace density after a location shift. -/
def truncatedLaplaceLocationPDF (κ L θ x : ℝ) : ℝ :=
  truncatedLaplacePDF κ L (x - θ)

/-- The location law represented by the shifted truncated density. -/
def truncatedLaplaceLocationDensityLaw (κ L θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (truncatedLaplaceLocationPDF κ L θ x))

theorem truncatedLaplaceLocationPDF_measurable (κ L θ : ℝ) :
    Measurable (truncatedLaplaceLocationPDF κ L θ) := by
  unfold truncatedLaplaceLocationPDF
  exact (truncatedLaplacePDF_measurable κ L).comp (measurable_id.sub measurable_const)

theorem truncatedLaplaceLocationPDF_nonneg (κ L θ x : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    0 ≤ truncatedLaplaceLocationPDF κ L θ x := by
  exact truncatedLaplacePDF_nonneg κ L (x - θ) hκ hL

/-! Translation of the density law. -/

theorem truncatedLaplaceLocationLaw_eq_map (κ L θ : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    truncatedLaplaceLocationDensityLaw κ L θ =
      (truncatedLaplaceLaw κ L).map (fun z : ℝ => θ + z) := by
  ext A hA
  letI : IsProbabilityMeasure (truncatedLaplaceLaw κ L) :=
    truncatedLaplaceLaw_isProbability κ L hκ hL
  rw [truncatedLaplaceLocationDensityLaw, withDensity_apply _ hA,
    Measure.map_apply (by fun_prop) hA, truncatedLaplaceLaw,
    withDensity_apply _ (hA.preimage (by fun_prop))]
  let τ : ℝ → ℝ := fun z => θ + z
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (truncatedLaplaceLocationPDF κ L θ x)
  have hτ : MeasurePreserving τ volume volume := by
    simpa [τ] using measurePreserving_add_left volume θ
  have hτe : MeasurableEmbedding τ := by
    simpa [τ] using (Homeomorph.addLeft θ).measurableEmbedding
  have hcomp : (fun z : ℝ => f (τ z)) =
      (fun z : ℝ => ENNReal.ofReal (truncatedLaplacePDF κ L z)) := by
    funext z
    simp [f, τ, truncatedLaplaceLocationPDF]
  have himage : τ '' (τ ⁻¹' A) = A := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      refine ⟨y - θ, ?_, ?_⟩
      · simpa [τ] using hy
      · simp [τ]
  -- The map formula is changed by the translation preserving Lebesgue
  -- measure, so no informal density-change argument is hidden here.
  have hleft : (∫⁻ x in A, f x ∂volume) =
      ∫⁻ z in τ ⁻¹' A, f (τ z) ∂volume := by
    rw [hτ.setLIntegral_comp_emb hτe f (τ ⁻¹' A), himage]
  rw [hleft]
  apply lintegral_congr_ae
  filter_upwards [] with z
  change ENNReal.ofReal (truncatedLaplaceLocationPDF κ L θ (τ z)) =
    ENNReal.ofReal (truncatedLaplacePDF κ L z)
  rw [truncatedLaplaceLocationPDF]
  congr 1
  simp [τ]

theorem truncatedLaplaceLocationDensityLaw_isProbability
    (κ L θ : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    IsProbabilityMeasure (truncatedLaplaceLocationDensityLaw κ L θ) := by
  letI : IsProbabilityMeasure (truncatedLaplaceLaw κ L) :=
    truncatedLaplaceLaw_isProbability κ L hκ hL
  rw [truncatedLaplaceLocationLaw_eq_map κ L θ hκ hL]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-! ### Pointwise common-support and exposed-boundary estimates -/

def truncatedLaplaceBoundaryPDF (κ L h x : ℝ) : ℝ :=
  (Set.Icc (L - h) L).indicator (fun x =>
    truncatedLaplaceNormalizer κ L * Real.exp (-κ * x)) x

/- The reflected exposed strip, used for a negative location difference. -/
def truncatedLaplaceBoundaryPDFNeg (κ L h x : ℝ) : ℝ :=
  (Set.Icc (-L) (-L + h)).indicator (fun x =>
    truncatedLaplaceNormalizer κ L * Real.exp (κ * x)) x

theorem truncatedLaplaceBoundaryPDF_measurable (κ L h : ℝ) :
    Measurable (truncatedLaplaceBoundaryPDF κ L h) := by
  unfold truncatedLaplaceBoundaryPDF
  exact (measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul measurable_id))).indicator measurableSet_Icc

private theorem truncatedLaplaceBoundaryPDF_nonneg_general (κ L h x : ℝ)
    (hκ : 0 < κ) (hL : 0 < L) :
    0 ≤ truncatedLaplaceBoundaryPDF κ L h x := by
  unfold truncatedLaplaceBoundaryPDF
  by_cases hx : x ∈ Set.Icc (L - h) L
  · simp only [Set.indicator_of_mem hx]
    unfold truncatedLaplaceNormalizer
    have hden : 0 < 2 * (1 - Real.exp (-κ * L)) := by
      have : 0 < κ * L := mul_pos hκ hL
      have he : Real.exp (-κ * L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      positivity
    positivity
  · simp [Set.indicator, hx]

private theorem truncatedLaplaceBoundaryPDFNeg_nonneg_general (κ L h x : ℝ)
    (hκ : 0 < κ) (hL : 0 < L) :
    0 ≤ truncatedLaplaceBoundaryPDFNeg κ L h x := by
  unfold truncatedLaplaceBoundaryPDFNeg
  by_cases hx : x ∈ Set.Icc (-L) (-L + h)
  · simp only [Set.indicator_of_mem hx]
    unfold truncatedLaplaceNormalizer
    have hden : 0 < 2 * (1 - Real.exp (-κ * L)) := by
      have : 0 < κ * L := mul_pos hκ hL
      have he : Real.exp (-κ * L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      positivity
    positivity
  · simp [Set.indicator, hx]

theorem truncatedLaplaceBoundaryPDF_nonneg (κ L h x : ℝ)
    (hκ : 0 < κ) (hL : 0 < L) (hh : 0 ≤ h) (hhL : h ≤ L) :
    0 ≤ truncatedLaplaceBoundaryPDF κ L h x := by
  exact truncatedLaplaceBoundaryPDF_nonneg_general κ L h x hκ hL

theorem truncatedLaplaceBoundaryPDFNeg_nonneg (κ L h x : ℝ)
    (hκ : 0 < κ) (hL : 0 < L) (hh : 0 ≤ h) (hhL : h ≤ L) :
    0 ≤ truncatedLaplaceBoundaryPDFNeg κ L h x := by
  exact truncatedLaplaceBoundaryPDFNeg_nonneg_general κ L h x hκ hL

private theorem truncatedLaplacePDF_shift_le_of_two_radius
    (κ L h x : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hh : 0 ≤ h) (hhL : h ≤ 2 * L) :
    truncatedLaplacePDF κ L x ≤
      Real.exp (κ * h) * truncatedLaplacePDF κ L (x + h) +
        truncatedLaplaceBoundaryPDF κ L h x := by
  by_cases hx : x ∈ Set.Icc (-L) L
  · by_cases hy : x + h ∈ Set.Icc (-L) L
    · simp only [truncatedLaplacePDF, Set.indicator_of_mem hx,
        Set.indicator_of_mem hy]
      unfold truncatedLaplaceWeight
      have habs : |x + h| - |x| ≤ h := by
        have hh' : |h| = h := abs_of_nonneg hh
        have htri := abs_add_le x h
        rw [hh'] at htri
        linarith
      have hexp : Real.exp (-κ * |x|) ≤
          Real.exp (κ * h) * Real.exp (-κ * |x + h|) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_left habs hκ.le
        nlinarith
      have hnorm : 0 ≤ truncatedLaplaceNormalizer κ L := by
        unfold truncatedLaplaceNormalizer
        have hden : 0 < 2 * (1 - Real.exp (-κ * L)) := by
          have : 0 < κ * L := mul_pos hκ hL
          have he : Real.exp (-κ * L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          positivity
        positivity
      have hbd : 0 ≤ truncatedLaplaceBoundaryPDF κ L h x :=
        truncatedLaplaceBoundaryPDF_nonneg_general κ L h x hκ hL
      nlinarith
    · have hy' : x + h > L := by
        have hlow : -L ≤ x + h := by linarith [hx.1, hh]
        exact lt_of_not_ge (fun hle => hy ⟨hlow, hle⟩)
      have hxb : x ∈ Set.Icc (L - h) L := by
        constructor <;> linarith [hx.2, hy']
      simp only [truncatedLaplacePDF, Set.indicator_of_mem hx]
      simp [hy]
      rw [truncatedLaplaceBoundaryPDF, Set.indicator_of_mem hxb]
      unfold truncatedLaplaceWeight
      have hnorm : 0 ≤ truncatedLaplaceNormalizer κ L := by
        unfold truncatedLaplaceNormalizer
        have hden : 0 < 2 * (1 - Real.exp (-κ * L)) := by
          have : 0 < κ * L := mul_pos hκ hL
          have he : Real.exp (-κ * L) < 1 :=
            Real.exp_lt_one_iff.mpr (by linarith)
          positivity
        positivity
      by_cases hxpos : 0 ≤ x
      · rw [abs_of_nonneg hxpos]
      · have hxneg : x ≤ 0 := le_of_not_ge hxpos
        rw [abs_of_nonpos hxneg]
        apply mul_le_mul_of_nonneg_left
        · apply Real.exp_le_exp.mpr
          have hmul := mul_nonneg hκ.le (neg_nonneg.mpr hxneg)
          linarith
        · exact hnorm
  · rw [truncatedLaplacePDF]
    simp only [Set.indicator, hx, ↓reduceIte]
    have htarget : 0 ≤ Real.exp (κ * h) * truncatedLaplacePDF κ L (x + h) :=
      mul_nonneg (Real.exp_pos _).le
        (truncatedLaplacePDF_nonneg κ L (x + h) hκ hL)
    have hboundary : 0 ≤ truncatedLaplaceBoundaryPDF κ L h x :=
      truncatedLaplaceBoundaryPDF_nonneg_general κ L h x hκ hL
    exact add_nonneg htarget hboundary

theorem truncatedLaplacePDF_shift_le
    (κ L h x : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hh : 0 ≤ h) (hhL : h ≤ L) :
    truncatedLaplacePDF κ L x ≤
      Real.exp (κ * h) * truncatedLaplacePDF κ L (x + h) +
        truncatedLaplaceBoundaryPDF κ L h x := by
  apply truncatedLaplacePDF_shift_le_of_two_radius κ L h x hκ hL hh
  nlinarith

theorem truncatedLaplacePDF_neg (κ L x : ℝ) :
    truncatedLaplacePDF κ L (-x) = truncatedLaplacePDF κ L x := by
  by_cases hx : x ∈ Set.Icc (-L) L
  · have hneg : -x ∈ Set.Icc (-L) L := by
      constructor <;> linarith [hx.1, hx.2]
    simp [truncatedLaplacePDF, truncatedLaplaceWeight, hx, hneg, abs_neg]
  · have hneg : -x ∉ Set.Icc (-L) L := by
      intro hmem
      apply hx
      constructor <;> linarith [hmem.1, hmem.2]
    simp [truncatedLaplacePDF, truncatedLaplaceWeight, hx, hneg, abs_neg]

private theorem truncatedLaplacePDF_shift_le_neg_of_two_radius
    (κ L h x : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hh : 0 ≤ h) (hhL : h ≤ 2 * L) :
    truncatedLaplacePDF κ L x ≤
      Real.exp (κ * h) * truncatedLaplacePDF κ L (x - h) +
        truncatedLaplaceBoundaryPDFNeg κ L h x := by
  have hpos := truncatedLaplacePDF_shift_le_of_two_radius κ L h (-x) hκ hL hh hhL
  have hbase := truncatedLaplacePDF_neg κ L x
  have hshift : truncatedLaplacePDF κ L (-x + h) =
      truncatedLaplacePDF κ L (x - h) := by
    rw [show -x + h = -(x - h) by ring]
    exact truncatedLaplacePDF_neg κ L (x - h)
  have hboundary : truncatedLaplaceBoundaryPDF κ L h (-x) =
      truncatedLaplaceBoundaryPDFNeg κ L h x := by
    unfold truncatedLaplaceBoundaryPDF truncatedLaplaceBoundaryPDFNeg
    by_cases hx : x ∈ Set.Icc (-L) (-L + h)
    · have hneg : -x ∈ Set.Icc (L - h) L := by
        constructor <;> linarith [hx.1, hx.2]
      simp only [Set.indicator_of_mem hneg, Set.indicator_of_mem hx]
      congr 1
      rw [show -κ * (-x) = κ * x by ring]
    · have hneg : -x ∉ Set.Icc (L - h) L := by
        intro hmem
        apply hx
        constructor <;> linarith [hmem.1, hmem.2]
      simp [Set.indicator, hx, hneg]
  simpa [hbase, hshift, hboundary] using hpos

theorem truncatedLaplacePDF_shift_le_neg
    (κ L h x : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hh : 0 ≤ h) (hhL : h ≤ L) :
    truncatedLaplacePDF κ L x ≤
      Real.exp (κ * h) * truncatedLaplacePDF κ L (x - h) +
        truncatedLaplaceBoundaryPDFNeg κ L h x := by
  apply truncatedLaplacePDF_shift_le_neg_of_two_radius κ L h x hκ hL hh
  nlinarith

/-! The boundary correction is the integral of the exposed strip. -/

def truncatedLaplaceBoundaryMass (κ L h : ℝ) : ℝ :=
  truncatedLaplaceNormalizer κ L *
    (1 - Real.exp (-κ * h)) * Real.exp (-κ * (L - h)) / κ

theorem truncatedLaplaceBoundaryMass_nonneg
    (κ L h : ℝ) (hκ : 0 < κ) (hL : 0 < L) (hh : 0 ≤ h) :
    0 ≤ truncatedLaplaceBoundaryMass κ L h := by
  unfold truncatedLaplaceBoundaryMass truncatedLaplaceNormalizer
  have hden : 0 < 2 * (1 - Real.exp (-κ * L)) := by
    have hκL : 0 < κ * L := mul_pos hκ hL
    have he : Real.exp (-κ * L) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    positivity
  have hstrip : 0 ≤ 1 - Real.exp (-κ * h) := by
    have he : Real.exp (-κ * h) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      simpa [mul_comm] using (neg_nonpos.mpr (mul_nonneg hκ.le hh))
    linarith
  positivity

private theorem truncatedLaplaceBoundaryPDF_integral_of_two_radius
    (κ L h : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hh : 0 ≤ h) (hhL : h ≤ 2 * L) :
    (∫ x : ℝ, truncatedLaplaceBoundaryPDF κ L h x) =
      truncatedLaplaceBoundaryMass κ L h := by
  have hfun : (fun x : ℝ => truncatedLaplaceBoundaryPDF κ L h x) =
      (Set.Icc (L - h) L).indicator
        (fun x => truncatedLaplaceNormalizer κ L * Real.exp (-κ * x)) := by
    rfl
  rw [hfun, integral_indicator measurableSet_Icc]
  have hint : (∫ x : ℝ in Set.Icc (L - h) L,
      truncatedLaplaceNormalizer κ L * Real.exp (-κ * x)) =
      truncatedLaplaceNormalizer κ L *
        ((1 - Real.exp (-κ * h)) * Real.exp (-κ * (L - h)) / κ) := by
    rw [integral_const_mul]
    rw [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by linarith : L - h ≤ L)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -Real.exp (-κ * x) / κ)
      (f' := fun x : ℝ => Real.exp (-κ * x))]
    · simp only [neg_mul, neg_neg, sub_neg_eq_add, neg_sub, Real.exp_zero]
      field_simp [hκ.ne']
      rw [show -(κ * L) = -(κ * (L - h)) + -(κ * h) by ring, Real.exp_add]
      ring
    · intro x hx
      simpa [mul_comm, mul_left_comm, mul_assoc, hκ.ne'] using
        ((((hasDerivAt_id x).const_mul (-κ)).exp).const_mul (-1)).div_const κ
    · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-κ * x))).intervalIntegrable _ _
  rw [hint]
  simp [truncatedLaplaceBoundaryMass]
  ring

theorem truncatedLaplaceBoundaryPDF_integral
    (κ L h : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hh : 0 ≤ h) (hhL : h ≤ L) :
    (∫ x : ℝ, truncatedLaplaceBoundaryPDF κ L h x) =
      truncatedLaplaceBoundaryMass κ L h := by
  apply truncatedLaplaceBoundaryPDF_integral_of_two_radius κ L h hκ hL hh
  nlinarith

theorem truncatedLaplaceBoundaryPDF_integrable
    (κ L h : ℝ) : Integrable (truncatedLaplaceBoundaryPDF κ L h) := by
  unfold truncatedLaplaceBoundaryPDF
  have hc : ContinuousOn
      (fun x : ℝ => truncatedLaplaceNormalizer κ L * Real.exp (-κ * x))
      (Set.Icc (L - h) L) := by
    fun_prop
  exact hc.integrableOn_Icc.integrable_indicator (μ := (volume : Measure ℝ))
    measurableSet_Icc

/-! ### Event-wise shift bound -/

private theorem truncatedLaplaceLocationDensityLaw_event_le_of_ge_of_two_radius
    (κ L θ η : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hθ : 0 ≤ θ - η) (hθL : θ - η ≤ 2 * L)
    {A : Set ℝ} (hA : MeasurableSet A) :
    truncatedLaplaceLocationDensityLaw κ L θ A ≤
      ENNReal.ofReal (Real.exp (κ * (θ - η))) *
          truncatedLaplaceLocationDensityLaw κ L η A +
        ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L (θ - η)) := by
  simp only [truncatedLaplaceLocationDensityLaw, withDensity_apply _ hA]
  let h : ℝ := θ - η
  let bpdf : ℝ → ℝ := fun x => truncatedLaplaceBoundaryPDF κ L h (x - θ)
  have hpoint : ∀ x : ℝ,
      ENNReal.ofReal (truncatedLaplaceLocationPDF κ L θ x) ≤
        ENNReal.ofReal (Real.exp (κ * h)) *
            ENNReal.ofReal (truncatedLaplaceLocationPDF κ L η x) +
          ENNReal.ofReal (bpdf x) := by
    intro x
    have hbase := truncatedLaplacePDF_shift_le_of_two_radius κ L h (x - θ)
      hκ hL hθ hθL
    have hrewrite : (x - θ) + h = x - η := by
      dsimp [h]
      ring
    rw [truncatedLaplaceLocationPDF, truncatedLaplaceLocationPDF]
    rw [hrewrite] at hbase
    have hnonneg₁ := truncatedLaplacePDF_nonneg κ L (x - η) hκ hL
    have hnonneg₂ := truncatedLaplaceBoundaryPDF_nonneg_general κ L h (x - θ)
      hκ hL
    have he : 0 ≤ Real.exp (κ * h) := (Real.exp_pos _).le
    have := ENNReal.ofReal_le_ofReal hbase
    rw [ENNReal.ofReal_add (mul_nonneg he hnonneg₁) hnonneg₂,
      ENNReal.ofReal_mul he] at this
    exact this
  have hmono : (∫⁻ x in A, ENNReal.ofReal
      (truncatedLaplaceLocationPDF κ L θ x) ∂volume) ≤
      ∫⁻ x in A, (ENNReal.ofReal (Real.exp (κ * h)) * ENNReal.ofReal
        (truncatedLaplaceLocationPDF κ L η x) + ENNReal.ofReal (bpdf x)) ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [] with x
    exact hpoint x
  calc
    (∫⁻ x in A, ENNReal.ofReal
        (truncatedLaplaceLocationPDF κ L θ x) ∂volume) ≤
        ∫⁻ x in A, (ENNReal.ofReal (Real.exp (κ * h)) * ENNReal.ofReal
          (truncatedLaplaceLocationPDF κ L η x) + ENNReal.ofReal (bpdf x)) ∂volume := hmono
    _ = ENNReal.ofReal (Real.exp (κ * h)) *
          (∫⁻ x in A, ENNReal.ofReal
            (truncatedLaplaceLocationPDF κ L η x) ∂volume) +
          ∫⁻ x in A, ENNReal.ofReal (bpdf x) ∂volume := by
      have hm : Measurable (fun x : ℝ =>
          ENNReal.ofReal (truncatedLaplaceLocationPDF κ L η x)) :=
        (truncatedLaplaceLocationPDF_measurable κ L η).ennreal_ofReal
      rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm]
    _ ≤ ENNReal.ofReal (Real.exp (κ * h)) *
          (∫⁻ x in A, ENNReal.ofReal
            (truncatedLaplaceLocationPDF κ L η x) ∂volume) +
          ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L h) := by
      apply add_le_add_right
      have hAint : (∫⁻ x in A, ENNReal.ofReal (bpdf x) ∂volume) ≤
          ∫⁻ x : ℝ, ENNReal.ofReal (bpdf x) := by
        rw [← lintegral_indicator hA]
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx]
      refine hAint.trans ?_
      let τ : ℝ → ℝ := fun z => θ + z
      have hτ : MeasurePreserving τ volume volume := by
        simpa [τ] using measurePreserving_add_left volume θ
      have hτe : MeasurableEmbedding τ := by
        simpa [τ] using (Homeomorph.addLeft θ).measurableEmbedding
      have hshift : (∫⁻ z : ℝ, ENNReal.ofReal
          (truncatedLaplaceBoundaryPDF κ L h z)) =
          ∫⁻ x : ℝ, ENNReal.ofReal (bpdf x) := by
        have hc := hτ.lintegral_comp_emb hτe
          (fun x : ℝ => ENNReal.ofReal (bpdf x))
        rw [show (fun z : ℝ => ENNReal.ofReal (bpdf (τ z))) =
            (fun z : ℝ => ENNReal.ofReal
              (truncatedLaplaceBoundaryPDF κ L h z)) by
          funext z
          simp [bpdf, τ]] at hc
        exact hc
      rw [← hshift]
      have hbi := truncatedLaplaceBoundaryPDF_integrable κ L h
      have hbn : 0 ≤ᵐ[volume] truncatedLaplaceBoundaryPDF κ L h :=
        Eventually.of_forall (fun z =>
          truncatedLaplaceBoundaryPDF_nonneg_general κ L h z hκ hL)
      have hof := ofReal_integral_eq_lintegral_ofReal hbi hbn
      rw [truncatedLaplaceBoundaryPDF_integral_of_two_radius κ L h hκ hL hθ hθL] at hof
      exact le_of_eq hof.symm
    _ = ENNReal.ofReal (Real.exp (κ * (θ - η))) *
          (∫⁻ x in A, ENNReal.ofReal
            (truncatedLaplaceLocationPDF κ L η x) ∂volume) +
        ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L (θ - η)) := by
      simp [h]

theorem truncatedLaplaceLocationDensityLaw_event_le_of_ge
    (κ L θ η : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hθ : 0 ≤ θ - η) (hθL : θ - η ≤ L)
    {A : Set ℝ} (hA : MeasurableSet A) :
    truncatedLaplaceLocationDensityLaw κ L θ A ≤
      ENNReal.ofReal (Real.exp (κ * (θ - η))) *
          truncatedLaplaceLocationDensityLaw κ L η A +
        ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L (θ - η)) := by
  apply truncatedLaplaceLocationDensityLaw_event_le_of_ge_of_two_radius κ L θ η
    hκ hL hθ
  nlinarith
  exact hA

theorem truncatedLaplaceLocationDensityLaw_reflect
    (κ L θ : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    {A : Set ℝ} (hA : MeasurableSet A) :
    truncatedLaplaceLocationDensityLaw κ L θ A =
      truncatedLaplaceLocationDensityLaw κ L (-θ)
        ((fun x : ℝ => -x) ⁻¹' A) := by
  let g : ℝ → ℝ := fun x => -x
  have hg : MeasurePreserving g (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hAg : MeasurableSet (g ⁻¹' A) := hA.preimage measurable_neg
  have hf : Measurable (fun x : ℝ =>
      ENNReal.ofReal (truncatedLaplaceLocationPDF κ L θ x)) :=
    (truncatedLaplaceLocationPDF_measurable κ L θ).ennreal_ofReal
  rw [truncatedLaplaceLocationDensityLaw, withDensity_apply _ hA,
    truncatedLaplaceLocationDensityLaw, withDensity_apply _ hAg]
  have hchange := hg.setLIntegral_comp_preimage hA hf
  calc
    (∫⁻ x in A, ENNReal.ofReal
        (truncatedLaplaceLocationPDF κ L θ x) ∂volume) =
        ∫⁻ x in g ⁻¹' A, ENNReal.ofReal
          (truncatedLaplaceLocationPDF κ L θ (g x)) ∂volume := hchange.symm
    _ = ∫⁻ x in g ⁻¹' A, ENNReal.ofReal
          (truncatedLaplaceLocationPDF κ L (-θ) x) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [] with x
      congr 1
      rw [truncatedLaplaceLocationPDF, truncatedLaplaceLocationPDF,
        show g x - θ = - (x + θ) by simp [g] <;> ring,
        truncatedLaplacePDF_neg]
      congr 1 <;> ring

private theorem truncatedLaplaceLocationDensityLaw_event_le_of_two_radius
    (κ L θ η : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hθL : |θ - η| ≤ 2 * L) {A : Set ℝ} (hA : MeasurableSet A) :
    truncatedLaplaceLocationDensityLaw κ L θ A ≤
      ENNReal.ofReal (Real.exp (κ * |θ - η|)) *
          truncatedLaplaceLocationDensityLaw κ L η A +
        ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L |θ - η|) := by
  rcases le_total η θ with hηθ | hθη
  · have hnonneg : 0 ≤ θ - η := sub_nonneg.mpr hηθ
    have hθL' : θ - η ≤ 2 * L := by
      simpa [abs_of_nonneg hnonneg] using hθL
    simpa [abs_of_nonneg hnonneg] using
      truncatedLaplaceLocationDensityLaw_event_le_of_ge_of_two_radius κ L θ η hκ hL
        hnonneg hθL' hA
  · have hnonneg : 0 ≤ η - θ := sub_nonneg.mpr hθη
    have hθL' : η - θ ≤ 2 * L := by
      simpa [abs_of_nonpos (sub_nonpos.mpr hθη)] using hθL
    have hbound :=
      truncatedLaplaceLocationDensityLaw_event_le_of_ge_of_two_radius κ L (-θ) (-η)
        hκ hL (by simpa [sub_eq_add_neg] using hnonneg)
        (by convert hθL' using 1 <;> ring) (hA.preimage measurable_neg)
    have hθref := truncatedLaplaceLocationDensityLaw_reflect κ L θ hκ hL hA
    have hηref := truncatedLaplaceLocationDensityLaw_reflect κ L η hκ hL hA
    change truncatedLaplaceLocationDensityLaw κ L θ A ≤
      ENNReal.ofReal (Real.exp (κ * |θ - η|)) *
          truncatedLaplaceLocationDensityLaw κ L η A +
        ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L |θ - η|)
    rw [← hθref, ← hηref] at hbound
    have hbound' : truncatedLaplaceLocationDensityLaw κ L θ A ≤
        ENNReal.ofReal (Real.exp (κ * (η - θ))) *
            truncatedLaplaceLocationDensityLaw κ L η A +
          ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L (η - θ)) := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm] using hbound
    simpa [abs_of_nonpos (sub_nonpos.mpr hθη)] using hbound'

/-- The exposed-boundary estimate in either direction.  The distance is kept
explicit in the statement so that the endpoint `|θ - η| = L` is available to
callers without an informal support argument. -/
theorem truncatedLaplaceLocationDensityLaw_event_le
    (κ L θ η : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hθL : |θ - η| ≤ L) {A : Set ℝ} (hA : MeasurableSet A) :
    truncatedLaplaceLocationDensityLaw κ L θ A ≤
      ENNReal.ofReal (Real.exp (κ * |θ - η|)) *
          truncatedLaplaceLocationDensityLaw κ L η A +
        ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L |θ - η|) := by
  apply truncatedLaplaceLocationDensityLaw_event_le_of_two_radius κ L θ η hκ hL
  nlinarith
  exact hA

/-- The centered truncated-Laplace noise kernel. -/
def truncatedLaplaceKernel (κ L : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (truncatedLaplaceLaw κ L)).map
    (fun p : ℝ × ℝ => p.1 + p.2)

theorem truncatedLaplaceKernel_isMarkov (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    IsMarkovKernel (truncatedLaplaceKernel κ L) := by
  letI : IsProbabilityMeasure (truncatedLaplaceLaw κ L) :=
    truncatedLaplaceLaw_isProbability κ L hκ hL
  unfold truncatedLaplaceKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem truncatedLaplaceKernel_apply (κ L x : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    truncatedLaplaceKernel κ L x =
      (truncatedLaplaceLaw κ L).map (fun z : ℝ => x + z) := by
  letI : IsProbabilityMeasure (truncatedLaplaceLaw κ L) :=
    truncatedLaplaceLaw_isProbability κ L hκ hL
  rw [truncatedLaplaceKernel, Kernel.map_apply _ (by fun_prop),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- A query followed by centered truncated-Laplace noise. -/
def truncatedLaplaceRelease {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) (κ L : ℝ)
    (hκ : 0 < κ) (hL : 0 < L) : Mechanism X ℝ n := by
  letI : IsMarkovKernel (truncatedLaplaceKernel κ L) :=
    truncatedLaplaceKernel_isMarkov κ L hκ hL
  exact
    { kernel := (truncatedLaplaceKernel κ L).comap q hq
      markov := inferInstance }

@[simp] theorem truncatedLaplaceRelease_apply {X : Type*} [MeasurableSpace X]
    {n : ℕ} (q : Dataset X n → ℝ) (hq : Measurable q) (κ L : ℝ)
    (hκ : 0 < κ) (hL : 0 < L) (S : Dataset X n) :
    (truncatedLaplaceRelease q hq κ L hκ hL).kernel S =
      truncatedLaplaceLocationDensityLaw κ L (q S) := by
  rw [truncatedLaplaceRelease, Kernel.comap_apply,
    truncatedLaplaceKernel_apply κ L (q S) hκ hL,
    truncatedLaplaceLocationLaw_eq_map κ L (q S) hκ hL]

/-! The same interface with the exact support-strip condition needed when the
shift crosses the origin.  The old theorem above is retained for callers that
use the sharper one-radius hypothesis. -/
theorem isApproxDP_truncatedLaplaceRelease_of_sensitivity_of_two_radius
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {κ L ε δ : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (_hε : 0 ≤ ε) (_hδ : 0 ≤ δ)
    (hsens : ∀ S T : Dataset X n, Adjacent S T →
      |q S - q T| ≤ 2 * L ∧ κ * |q S - q T| ≤ ε ∧
        truncatedLaplaceBoundaryMass κ L |q S - q T| ≤ δ) :
    IsApproxDP (truncatedLaplaceRelease q hq κ L hκ hL) ε δ := by
  intro S T hST A hA
  rw [truncatedLaplaceRelease_apply q hq κ L hκ hL S,
    truncatedLaplaceRelease_apply q hq κ L hκ hL T]
  rcases hsens S T hST with ⟨hd, he, hδ⟩
  have hshift := truncatedLaplaceLocationDensityLaw_event_le_of_two_radius κ L
    (q S) (q T) hκ hL hd hA
  have hfactor : ENNReal.ofReal (Real.exp (κ * |q S - q T|)) ≤
      approxDPFactor ε := by
    rw [approxDPFactor]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)
  have hmul := mul_le_mul_right' hfactor
    (truncatedLaplaceLocationDensityLaw κ L (q T) A)
  have hdef : ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L
      |q S - q T|) ≤ approxDPDefect δ := by
    exact ENNReal.ofReal_le_ofReal hδ
  calc
    truncatedLaplaceLocationDensityLaw κ L (q S) A ≤
        ENNReal.ofReal (Real.exp (κ * |q S - q T|)) *
          truncatedLaplaceLocationDensityLaw κ L (q T) A +
            ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L |q S - q T|) := hshift
    _ ≤ approxDPFactor ε * truncatedLaplaceLocationDensityLaw κ L (q T) A +
          approxDPDefect δ := by
      exact add_le_add hmul hdef

/-- Approximate DP for a scalar query with explicitly bounded displacement,
exponential factor, and exposed-boundary defect. -/
theorem isApproxDP_truncatedLaplaceRelease_of_sensitivity
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {κ L ε δ : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (_hε : 0 ≤ ε) (_hδ : 0 ≤ δ)
    (hsens : ∀ S T : Dataset X n, Adjacent S T →
      |q S - q T| ≤ L ∧ κ * |q S - q T| ≤ ε ∧
        truncatedLaplaceBoundaryMass κ L |q S - q T| ≤ δ) :
    IsApproxDP (truncatedLaplaceRelease q hq κ L hκ hL) ε δ := by
  apply isApproxDP_truncatedLaplaceRelease_of_sensitivity_of_two_radius q hq
    hκ hL _hε _hδ
  intro S T hST
  rcases hsens S T hST with ⟨hd, he, hδ⟩
  exact ⟨hd.trans (by nlinarith [hL]), he, hδ⟩

end FormalDP
