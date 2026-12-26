import FormalDP.Papers.PreciseEfficiency.Applications.GaussianDPClipping
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetMean
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits
import FormalDP.Statistics.Models.GaussianLocation
import FormalDP.Analysis.Asymptotics

/-! The actual private bounded-statistic release and its Gaussian local risk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

private def gaussianDPMidpoint (f : ℝ → ℝ) : ℝ :=
  (sInf (range f) + sSup (range f)) / 2

private def gaussianDPNormalized (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f t - gaussianDPMidpoint f) / scalarOscillation f

private theorem gaussianDPNormalized_abs_le (f : ℝ → ℝ)
    (hu : BddAbove (range f)) (hl : BddBelow (range f)) (x : ℝ) :
    |gaussianDPNormalized f x| ≤ 1 / 2 := by
  have hxlo := csInf_le hl (mem_range_self x)
  have hxhi := le_csSup hu (mem_range_self x)
  by_cases hd : scalarOscillation f = 0
  · simp [gaussianDPNormalized, hd]
  · have hD := lt_of_le_of_ne (scalarOscillation_nonneg f hu hl) (Ne.symm hd)
    rw [gaussianDPNormalized, abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
    unfold gaussianDPMidpoint scalarOscillation
    constructor <;> linarith

private theorem gaussianDPNormalized_restore (f : ℝ → ℝ)
    (hu : BddAbove (range f)) (hl : BddBelow (range f)) (x : ℝ) :
    gaussianDPMidpoint f + scalarOscillation f * gaussianDPNormalized f x = f x := by
  by_cases hd : scalarOscillation f = 0
  · have hxlo := csInf_le hl (mem_range_self x)
    have hxhi := le_csSup hu (mem_range_self x)
    unfold scalarOscillation at hd
    have hwidth : scalarOscillation f = 0 := hd
    rw [hwidth, zero_mul, add_zero]
    unfold gaussianDPMidpoint
    linarith
  · rw [gaussianDPNormalized]
    field_simp [hd]
    ring

private def gaussianDPUnitStatistic (f : ℝ → ℝ) (hf : Measurable f)
    (hu : BddAbove (range f)) (hl : BddBelow (range f)) (θ₀ : ℝ) :
    UnitDiameterStatistic ℝ (E 1) :=
  dpUnitScalarStatistic (fun x => gaussianDPNormalized f (x - θ₀))
    (((hf.comp (measurable_id.sub_const θ₀)).sub_const (gaussianDPMidpoint f)).div_const _)
    (fun x => gaussianDPNormalized_abs_le f hu hl (x - θ₀))

/-- The source's sample mean of the fixed correction, at the known center,
with independent calibrated noise at its actual global range width. -/
def gaussianDPBoundedStatisticMechanism (f : ℝ → ℝ) (hf : Measurable f)
    (hu : BddAbove (range f)) (hl : BddBelow (range f)) (θ₀ : ℝ)
    (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : EstimatorKernel ℝ n 1 :=
  dpFiniteBudgetAffineMeanMechanism (gaussianDPUnitStatistic f hf hu hl θ₀)
    (scalarE1 (θ₀ + gaussianDPMidpoint f)) (scalarOscillation f) n ε δ hε hδ

theorem gaussianDPBoundedStatisticMechanism_isApproxDP (f : ℝ → ℝ) (hf : Measurable f)
    (hu : BddAbove (range f)) (hl : BddBelow (range f)) (θ₀ : ℝ)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (gaussianDPBoundedStatisticMechanism f hf hu hl θ₀ n ε δ hε hδ) ε δ :=
  dpFiniteBudgetAffineMeanMechanism_isApproxDP _ _ _ n hε hδ

/-- Positive-scale output law. The raw canonical noise has the source
distribution after dividing its normalized form by the finite-sample scale. -/
theorem gaussianDPBoundedStatisticMechanism_release_law {f : ℝ → ℝ} (hf : Measurable f)
    (hu : BddAbove (range f)) (hl : BddBelow (range f)) (θ₀ : ℝ)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) (S : Dataset ℝ n) :
    (gaussianDPBoundedStatisticMechanism f hf hu hl θ₀ n ε δ hε hδ).kernel S =
      (dpFiniteBudgetNormalizedNoise ε δ hε hδ).law.map
        (fun z => scalarE1 (θ₀ + (n : ℝ)⁻¹ * ∑ i, f (S i - θ₀)) +
          (scalarOscillation f / dpTau n ε δ) • z) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : (n : ℝ) * gaussianDPMidpoint f +
      scalarOscillation f * (∑ i, gaussianDPNormalized f (S i - θ₀)) =
      ∑ i, f (S i - θ₀) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => gaussianDPNormalized_restore f hu hl (S i - θ₀))
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] using h
  unfold gaussianDPBoundedStatisticMechanism dpFiniteBudgetAffineMeanMechanism
  rw [Mechanism.postprocess_apply, dpFiniteBudgetMeanMechanism_of_positive_scale _ hn hε hδ hγ,
    FiniteDimensionalCenteredNoise.mechanism_apply,
    FiniteDimensionalCenteredNoise.noiseKernel_apply,
    FiniteDimensionalCenteredNoise.translatedLaw,
    FiniteDimensionalCenteredNoise.scaledNoise_law,
    FiniteDimensionalCenteredNoise.scaledLaw]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  apply PiLp.ext
  intro i
  fin_cases i
  simp [Function.comp_def, empiricalMean, gaussianDPUnitStatistic, dpUnitScalarStatistic,
    scalarE1, EuclideanSpace.basisFun_apply]
  rw [← hs]
  field_simp [hn0]
  ring

private theorem gaussianDPMoment_memLp (f : ℝ → ℝ) (hf : Measurable f)
    (hu : BddAbove (range f)) (hl : BddBelow (range f)) (θ : ℝ) :
    MemLp f 2 (gaussianReal θ 1) := by
  apply MemLp.of_bound hf.aestronglyMeasurable (max |sInf (range f)| |sSup (range f)|)
  refine ae_of_all _ fun x => ?_
  have h₁ := csInf_le hl (mem_range_self x)
  have h₂ := le_csSup hu (mem_range_self x)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (sInf (range f)), le_max_left |sInf (range f)| |sSup (range f)|],
    h₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private theorem gaussianDPMoment_eval_law (θ : E 1) :
    (gaussianLocationLaw θ 1).map (fun x => x 0) = gaussianReal (θ 0) 1 := by
  rw [gaussianLocationLaw_eq_coordinateGaussian]
  unfold coordinateGaussian
  rw [Measure.map_map (by fun_prop) (euclideanCoordinateEquiv 1).measurable]
  convert (measurePreserving_eval (fun i : Fin 1 => gaussianReal (θ i) 1) 0).map_eq using 2
  · rfl
  · congr 1
    funext i
    congr 1
    ext
    norm_num

private theorem gaussianDPMoment_eq (f : ℝ → ℝ) (hf : Measurable f) (θ : E 1) :
    (∫ x : E 1, f (x 0) ∂gaussianLocationLaw θ 1) = ∫ x, f x ∂gaussianReal (θ 0) 1 := by
  rw [← gaussianDPMoment_eval_law θ, integral_map (by fun_prop) hf.aestronglyMeasurable]

private theorem gaussianDPMoment_hasDerivAt (f : ℝ → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    HasDerivAt (fun θ => ∫ x, f x ∂gaussianReal θ 1)
      (∫ x : ℝ, x * f x ∂gaussianReal 0 1) 0 := by
  let hσ : (0 : ℝ) < 1 := zero_lt_one
  let M := gaussianLocationDQM 1 1 hσ
  let e : E 1 := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let g : E 1 → ℝ := fun x => f (x 0)
  have hg : Measurable g := hf.comp (by fun_prop)
  have hd := M.boundedExpectation_hasLineDerivAt g hg.aestronglyMeasurable B
    (ae_of_all _ (fun x => hB (x 0))) ⟨0, trivial⟩ e
  have hlaw (t : E 1) :
      (gaussianLocationReference 1).withDensity (fun x => (M.density t x : ℝ≥0∞)) =
        gaussianLocationLaw t 1 := gaussianLocationDQM_law ⟨t, trivial⟩ hσ
  change HasDerivAt (fun t : ℝ => ∫ x, g x
      ∂(gaussianLocationReference 1).withDensity (fun y => M.density (0 + t • e) y))
    (∫ x, g x * ⟪(M.score ⟨0, trivial⟩).toFun x, e⟫
      ∂(gaussianLocationReference 1).withDensity (fun y => M.density 0 y)) 0 at hd
  simp_rw [hlaw] at hd
  have hscore (x : E 1) : ⟪(M.score ⟨0, trivial⟩).toFun x, e⟫ = x 0 := by
    rw [show ((M.score ⟨0, trivial⟩).toFun x) = x by
      simp [M, gaussianLocationDQM_score, gaussianLocationScore]]
    simpa [e] using EuclideanSpace.inner_basisFun_real (Fin 1) x 0
  simp_rw [hscore, mul_comm (g _), g] at hd
  rw [gaussianDPMoment_eq (fun x => x * f x) (by fun_prop)] at hd
  simp_rw [gaussianDPMoment_eq f hf] at hd
  simpa [e, EuclideanSpace.basisFun_apply] using hd

private theorem gaussianDPMoment_continuous (f : ℝ → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    Continuous (fun θ => ∫ x, f x ∂gaussianReal θ 1) := by
  let M := gaussianLocationDQM 1 1 zero_lt_one
  let g : E 1 → ℝ := fun x => f (x 0)
  have hg : Measurable g := hf.comp (by fun_prop)
  have hm := continuousOn_univ.mp (M.boundedExpectation_continuousOn g hg.aestronglyMeasurable B
    (ae_of_all _ (fun x => hB (x 0))))
  have he (t : E 1) :
      (gaussianLocationReference 1).withDensity (fun x => (M.density t x : ℝ≥0∞)) =
        gaussianLocationLaw t 1 := gaussianLocationDQM_law ⟨t, trivial⟩ zero_lt_one
  have h' : Continuous (fun t : ℝ => ∫ x, g x
      ∂(gaussianLocationReference 1).withDensity (fun y => M.density (scalarE1 t) y)) := by
    exact hm.comp (by unfold scalarE1; fun_prop : Continuous scalarE1)
  simp_rw [he, g, gaussianDPMoment_eq f hf] at h'
  simpa [scalarE1, EuclideanSpace.basisFun_apply] using h'

/-- Exact sampling, noise, and bias contributions under the Gaussian law. -/
theorem gaussianDPBoundedStatisticMechanism_squaredRisk {f : ℝ → ℝ} (hf : Measurable f)
    (hu : BddAbove (range f)) (hl : BddBelow (range f)) (θ₀ θ : ℝ)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (gaussianDPBoundedStatisticMechanism f hf hu hl θ₀ n ε δ hε hδ)
      (iidLaw (gaussianReal θ 1) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 θ)) =
      ENNReal.ofReal (variance f (gaussianReal (θ - θ₀) 1) / n + scalarOscillation f ^ 2 *
        (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2 +
        ((∫ x, f x ∂gaussianReal (θ - θ₀) 1) - (θ - θ₀)) ^ 2) := by
  let g := fun x => gaussianDPNormalized f (x - θ₀)
  have hg : Measurable g :=
    (((hf.comp (measurable_id.sub_const θ₀)).sub_const (gaussianDPMidpoint f)).div_const _)
  let P := gaussianReal θ 1
  have hrestore : (fun x : ℝ => f (x - θ₀)) =
      fun x => gaussianDPMidpoint f + scalarOscillation f * g x :=
    funext fun x => (gaussianDPNormalized_restore f hu hl (x - θ₀)).symm
  have hsens (x : ℝ) : |g x| ≤ 1 / 2 := gaussianDPNormalized_abs_le f hu hl (x - θ₀)
  have hgi : Integrable g P := by
    exact Integrable.of_bound hg.aestronglyMeasurable _ (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using hsens x)
  have hvar : scalarOscillation f ^ 2 * variance g P =
      variance f (gaussianReal (θ - θ₀) 1) := by
    rw [← gaussianReal_map_sub_const, variance_map hf.aemeasurable (by fun_prop),
      Function.comp_def, hrestore, variance_const_add (hg.const_mul _).aestronglyMeasurable,
      variance_const_mul]
  have hm : (∫ x, f x ∂gaussianReal (θ - θ₀) 1) =
      gaussianDPMidpoint f + scalarOscillation f * (∫ x, g x ∂P) := by
    rw [← gaussianReal_map_sub_const, integral_map (by fun_prop) hf.aestronglyMeasurable,
      hrestore, integral_add (integrable_const _) (hgi.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  have hvec : scalarE1 θ - scalarE1 (θ₀ + gaussianDPMidpoint f) -
      scalarOscillation f • scalarE1 (∫ x, g x ∂P) =
      scalarE1 ((θ - θ₀) - ∫ x, f x ∂gaussianReal (θ - θ₀) 1) := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [scalarE1, EuclideanSpace.basisFun_apply, hm]
    ring
  have hnorm (x : ℝ) : ‖scalarE1 x‖ ^ 2 = x ^ 2 := by
    unfold scalarE1
    rw [norm_smul, (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0,
      mul_one, Real.norm_eq_abs, sq_abs]
  have hr := dpFiniteBudgetAffineMeanMechanism_squaredRisk
    (gaussianDPUnitStatistic f hf hu hl θ₀) (scalarE1 (θ₀ + gaussianDPMidpoint f))
    (scalarE1 θ) (scalarOscillation f) P hn hε hδ hγ
  change mechanismRisk (gaussianDPBoundedStatisticMechanism f hf hu hl θ₀ n ε δ hε hδ)
    (iidLaw P n) (fun z => ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 2)) = _ at hr
  unfold gaussianDPUnitStatistic at hr
  erw [dpUnitScalarStatistic_trace, dpUnitScalarStatistic_mean] at hr
  change _ = ENNReal.ofReal (scalarOscillation f ^ 2 * variance g P / n + _ +
    ‖scalarE1 θ - scalarE1 (θ₀ + gaussianDPMidpoint f) -
      scalarOscillation f • scalarE1 (∫ x, g x ∂P)‖ ^ 2) at hr
  have hsq : ((θ - θ₀) - (∫ x, f x ∂gaussianReal (θ - θ₀) 1)) ^ 2 =
      ((∫ x, f x ∂gaussianReal (θ - θ₀) 1) - (θ - θ₀)) ^ 2 := by ring
  rw [hvar, hvec, hnorm, hsq] at hr
  have hq : quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 θ) =
      fun z => ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 2) := by
    funext z
    simp [quadraticLoss]
  rw [hq]
  exact hr

private theorem gaussianDPBoundedStatistic_bias_window {f : ℝ → ℝ} (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B)
    (h0 : (∫ x, f x ∂gaussianReal 0 1) = 0)
    (h1 : (∫ x, x * f x ∂gaussianReal 0 1) = 1)
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (hσ0 : Tendsto σ atTop (𝓝 0))
    (hσpos : ∀ᶠ n in atTop, 0 < σ n) :
    ∃ R : ℕ → ℝ≥0, Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (R n : ℝ) * σ n) atTop (𝓝 0) ∧
      ∀ e > 0, ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (R n : ℝ) * σ n →
        |(∫ x, f x ∂gaussianReal t 1) - t| ≤ e * σ n := by
  let m : ℝ → ℝ := (fun t => ∫ x, f x ∂gaussianReal t 1) - id
  have hm : HasDerivAt m 0 0 := by
    simpa only [h1, sub_self] using (gaussianDPMoment_hasDerivAt f hf B hB).sub (hasDerivAt_id 0)
  let v : E 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hv (x : E 1) : v x = x 0 := by
    change ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0, x⟫ = x 0
    rw [real_inner_comm]
    exact EuclideanSpace.inner_basisFun_real (Fin 1) x 0
  have hmd : HasFDerivAt (fun x : E 1 => scalarE1 (m (v x)))
      (0 : E 1 →L[ℝ] E 1) 0 := by
    have hmv : HasFDerivAt m (0 : ℝ →L[ℝ] ℝ) (v 0) := by
      simpa using hm.hasFDerivAt
    simpa [scalarE1] using
      (hmv.comp 0 v.hasFDerivAt).smul_const (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  obtain ⟨R, hR, hphys, hrem⟩ := HasFDerivAt.exists_slowWindow_remainder hmd σ hσ hσ0
  have hnorm (t : ℝ) : ‖scalarE1 t‖ = |t| := by
    simp [scalarE1, norm_smul, Real.norm_eq_abs]
  refine ⟨R, hR, hphys, fun e he => ?_⟩
  filter_upwards [hrem e he, hσpos] with n hn hs
  intro t ht
  have ht' : ‖scalarE1 (t / σ n)‖ ≤ (R n : ℝ) := by
    rw [hnorm, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact ht
  have hcoord : v (σ n • scalarE1 (t / σ n)) = t := by
    rw [map_smul, hv]
    simp [scalarE1, EuclideanSpace.basisFun_apply]
    field_simp [hs.ne']
  have hcenter : m 0 = 0 := by simp [m, h0]
  have hp := hn (scalarE1 (t / σ n)) ht'
  rw [zero_add, hcoord, map_zero v, hcenter, show scalarE1 0 = 0 by simp [scalarE1],
    zero_apply, smul_zero, sub_zero, sub_zero, hnorm] at hp
  exact hp

private theorem gaussianDPVariance_continuous {f : ℝ → ℝ} (hf : Measurable f)
    (hu : BddAbove (range f)) (hl : BddBelow (range f))
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    Continuous (fun t : ℝ => variance f (gaussianReal t 1)) := by
  have h₂ (x : ℝ) : ‖f x ^ 2‖ ≤ B ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) _
  have hm := gaussianDPMoment_continuous f hf B hB
  have hsq := gaussianDPMoment_continuous (fun x => f x ^ 2) (by fun_prop) (B ^ 2) h₂
  convert hsq.sub (hm.pow 2) using 1
  funext t
  exact variance_eq_sub (gaussianDPMoment_memLp f hf hu hl t)

/-- For every fixed bounded calibrated statistic the original finite-budget
release attains the sum of its sampling variance and sharp noise variance on
a sufficiently slowly expanding local window. -/
theorem exists_gaussianDPBoundedStatistic_attainment {f : ℝ → ℝ} (hf : Measurable f)
    (hu : BddAbove (range f)) (hl : BddBelow (range f)) (θ₀ : ℝ)
    (h0 : (∫ x, f x ∂gaussianReal 0 1) = 0)
    (h1 : (∫ x, x * f x ∂gaussianReal 0 1) = 1)
    (ε δ : ℕ → ℝ) {κ lam : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    ∃ R : ℕ → ℝ≥0, Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (gaussianDPBoundedStatisticMechanism f hf hu hl θ₀ n
        (ε n) (δ n) (hε n) (hδ n)) (ε n) (δ n)) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ : ℝ => gaussianReal θ 1) scalarE1
          (gaussianDPBoundedStatisticMechanism f hf hu hl θ₀ n (ε n) (δ n) (hε n) (hδ n))
          (ContinuousLinearMap.id ℝ (E 1))
          {θ | |θ - θ₀| ≤ (R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n))})
        atTop (𝓝 (ENNReal.ofReal (gaussianDPClipObjective lam (scalarProfileMoment κ) f))) := by
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let B := max |sInf (range f)| |sSup (range f)|
  have hB (x : ℝ) : ‖f x‖ ≤ B := by
    have h₁ := csInf_le hl (mem_range_self x)
    have h₂ := le_csSup hu (mem_range_self x)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (sInf (range f)), le_max_left |sInf (range f)| |sSup (range f)|],
      h₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hσ (n : ℕ) : 0 ≤ σ n := Real.sqrt_nonneg _
  have hσ0 : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp
      (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hnpos : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [hnpos, hγ] with n hn hgn
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hgn)
  obtain ⟨R, hR, hphys, hbias⟩ :=
    gaussianDPBoundedStatistic_bias_window hf B hB h0 h1 σ hσ hσ0 hσpos
  refine ⟨R, hR, hphys, fun n =>
    gaussianDPBoundedStatisticMechanism_isApproxDP f hf hu hl θ₀ n (hε n) (hδ n), ?_⟩
  let W := ContinuousLinearMap.id ℝ (E 1)
  let M := fun n => gaussianDPBoundedStatisticMechanism f hf hu hl θ₀ n
    (ε n) (δ n) (hε n) (hδ n)
  let U := fun n => {θ : ℝ | |θ - θ₀| ≤ (R n : ℝ) * σ n}
  let risk := fun n θ => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    mechanismRisk (M n) (iidLaw (gaussianReal θ 1) n) (quadraticLoss W (scalarE1 θ))
  let S := fun n => dpSamplingShare n (ε n) (δ n)
  let V := fun t => variance f (gaussianReal t 1)
  let b := fun t => (∫ x, f x ∂gaussianReal t 1) - t
  let D := scalarOscillation f
  let N := fun n => (dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n)).secondMoment
  let a := fun n => S n * V 0 + (1 - S n) * D ^ 2 * N n
  let C := gaussianDPClipObjective lam (scalarProfileMoment κ) f
  have hb0 : b 0 = 0 := by simp [b, h0]
  have hV0 : V 0 = ∫ x, f x ^ 2 ∂gaussianReal 0 1 := by
    dsimp [V]
    rw [variance_eq_sub (gaussianDPMoment_memLp f hf hu hl 0), h0]
    norm_num [Pi.pow_apply]
  have ha : Tendsto a atTop (𝓝 C) := by
    have hS := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hlam
    have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto
      ε δ hε hδ hγ hε0 hκ hκ0 hκ1
    rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hN
    have h := (hS.mul_const (V 0)).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hS)
      |>.mul_const (D ^ 2) |>.mul hN)
    change Tendsto a atTop _ at h
    rw [hV0] at h
    convert h using 1
    unfold C gaussianDPClipObjective D
    have hlam0 : 0 ≤ lam := ge_of_tendsto hlam
      (Eventually.of_forall fun n => by unfold dpLambda; positivity)
    field_simp [show 1 + lam ≠ 0 by positivity]
    ring
  have hform (n : ℕ) (hn : 0 < n) (hgn : dpGamma (ε n) (δ n) ≠ 0) (θ : ℝ) :
      risk n θ = ENNReal.ofReal (S n * V (θ - θ₀) + (1 - S n) * D ^ 2 * N n +
        ((dpSigmaSq n (ε n) (δ n))⁻¹) * b (θ - θ₀) ^ 2) := by
    dsimp [risk, M, W]
    rw [gaussianDPBoundedStatisticMechanism_squaredRisk hf hu hl θ₀ θ
      hn (hε n) (hδ n) hgn, ← ENNReal.ofReal_mul (by
        exact inv_nonneg.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hgn).le)]
    congr 1
    rw [show 1 - S n = (dpSigmaSq n (ε n) (δ n))⁻¹ / (dpTau n (ε n) (δ n)) ^ 2
      from (dpNoiseWeight_eq_one_sub_dpSamplingShare hn hgn).symm]
    unfold S V b D N dpSamplingShare
    ring
  have hcentral : ∀ᶠ n in atTop, risk n θ₀ = ENNReal.ofReal (a n) := by
    filter_upwards [hnpos, hγ] with n hn hgn
    rw [hform n hn hgn θ₀, sub_self, hb0]
    simp [a]
  have hθ₀ (n : ℕ) : θ₀ ∈ U n := by
    simpa [U] using mul_nonneg (R n).coe_nonneg (hσ n)
  change Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    worstCaseQuadraticRisk (fun θ : ℝ => gaussianReal θ 1) scalarE1 (M n) W (U n))
    atTop (𝓝 (ENNReal.ofReal C))
  have hs (n : ℕ) : ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk (fun θ : ℝ => gaussianReal θ 1) scalarE1 (M n) W (U n) =
      ⨆ θ ∈ U n, risk n θ := by
    simp only [worstCaseQuadraticRisk, ENNReal.mul_iSup, risk, iidQuadraticRisk, quadraticRisk, iSup_subtype]
  simp_rw [hs]
  apply tendsto_of_le_liminf_of_limsup_le _ _ (by isBoundedDefault) (by isBoundedDefault)
  · have hl := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha).liminf_eq
    rw [← hl]
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hcentral] with n hn
    dsimp only [Function.comp_apply]
    rw [← hn]
    exact le_iSup_of_le θ₀ (le_iSup (fun _ : θ₀ ∈ U n => risk n θ₀) (hθ₀ n))
  · apply ENNReal.le_of_forall_pos_le_add
    intro ξ hξ _
    let e : ℝ := min ((ξ : ℝ) / 2) 1
    have he : 0 < e := lt_min (by positivity) zero_lt_one
    have he1 : e ≤ 1 := min_le_right _ _
    have he2 : e + e ^ 2 ≤ ξ := by
      have hhalf : e ≤ (ξ : ℝ) / 2 := min_le_left _ _
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]
    have hV := gaussianDPVariance_continuous hf hu hl B hB
    have hVevent : ∀ᶠ n in atTop, ∀ θ ∈ U n, V (θ - θ₀) ≤ V 0 + e := by
      have hcont : ContinuousAt V 0 := hV.continuousAt
      obtain ⟨q, hq, hqV⟩ := Metric.continuousAt_iff.mp hcont e he
      filter_upwards [hphys.eventually (gt_mem_nhds hq)] with n hn θ hθ
      have ht : dist (θ - θ₀) 0 < q := by
        rw [Real.dist_eq, sub_zero]
        exact hθ.trans_lt hn
      have hh := abs_lt.mp (by simpa [Real.dist_eq] using hqV ht)
      linarith [hh.2]
    have hmajor : ∀ᶠ n in atTop, (⨆ θ ∈ U n, risk n θ) ≤
        ENNReal.ofReal (a n + ξ) := by
      filter_upwards [hnpos, hγ, hVevent, hbias e he] with n hn hgn hVs hbs
      apply iSup₂_le
      intro θ hθ
      rw [hform n hn hgn θ]
      apply ENNReal.ofReal_le_ofReal
      have hsamp : 0 ≤ S n ∧ S n ≤ 1 := by
        change 0 ≤ dpSamplingShare n (ε n) (δ n) ∧ dpSamplingShare n (ε n) (δ n) ≤ 1
        rw [dpSamplingShare_eq_lambda_div_one_add hn (hε n) (hδ n) hgn]
        have hlamN : 0 ≤ dpLambda n (ε n) (δ n) := by unfold dpLambda; positivity
        exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
      have hB2 : (dpSigmaSq n (ε n) (δ n))⁻¹ * b (θ - θ₀) ^ 2 ≤ e ^ 2 := by
        have htemp : b (θ - θ₀) ^ 2 ≤ (e * σ n) ^ 2 := by
          rw [← sq_abs (b (θ - θ₀))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbs _ hθ) 2
        have hsq : σ n ^ 2 = dpSigmaSq n (ε n) (δ n) :=
          Real.sq_sqrt (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hgn).le
        rw [mul_pow, hsq] at htemp
        exact (inv_mul_le_iff₀ (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hgn)).2
          (by simpa only [mul_comm] using htemp)
      have hVout : S n * V (θ - θ₀) ≤ S n * V 0 + e := by
        have h' := mul_le_mul_of_nonneg_left (hVs θ hθ) hsamp.1
        rw [mul_add] at h'
        exact h'.trans (add_le_add le_rfl (mul_le_of_le_one_left he.le hsamp.2))
      dsimp [a]
      linarith
    have hlt := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ha.add_const (ξ : ℝ))).limsup_eq
    have hC : 0 ≤ C := by
      unfold C gaussianDPClipObjective
      have hlam0 : 0 ≤ lam := ge_of_tendsto hlam
        (Eventually.of_forall fun n => by unfold dpLambda; positivity)
      exact div_nonneg
        (add_nonneg (mul_nonneg hlam0 (integral_nonneg fun _ => sq_nonneg _))
          (mul_nonneg (scalarProfileMoment_pos hκ0 hκ1).le (sq_nonneg _))) (by positivity)
    have hupp := (limsup_le_limsup hmajor (by isBoundedDefault) (by isBoundedDefault)).trans_eq hlt
    have heq : ENNReal.ofReal (C + (ξ : ℝ)) = ENNReal.ofReal C + ξ := by
      rw [ENNReal.ofReal_add hC ξ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact hupp.trans_eq heq

/-- The actual clipped release in Proposition 5.5 attains its closed-form
risk constant, with the exact per-sample original privacy budgets. -/
theorem exists_gaussianDPOptimalClip_attainment (θ₀ : ℝ)
    (ε δ : ℕ → ℝ) {κ lam c : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hlam0 : 0 < lam) (hc : IsGaussianDPClipThreshold lam (scalarProfileMoment κ) c) :
    ∃ (hf : Measurable (gaussianDPOptimalClip c))
      (hu : BddAbove (range (gaussianDPOptimalClip c)))
      (hl : BddBelow (range (gaussianDPOptimalClip c))) (R : ℕ → ℝ≥0),
      Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP
        (gaussianDPBoundedStatisticMechanism (gaussianDPOptimalClip c) hf hu hl θ₀ n
          (ε n) (δ n) (hε n) (hδ n)) (ε n) (δ n)) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ : ℝ => gaussianReal θ 1) scalarE1
          (gaussianDPBoundedStatisticMechanism (gaussianDPOptimalClip c) hf hu hl θ₀ n
            (ε n) (δ n) (hε n) (hδ n)) (ContinuousLinearMap.id ℝ (E 1))
          {θ | |θ - θ₀| ≤ (R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n))})
        atTop (𝓝 (ENNReal.ofReal (lam / ((1 + lam) * gaussianDPClipMass c)))) := by
  obtain ⟨hf, h0, h1, _⟩ := gaussianDPOptimalClip_calibration hc.1
  have hb (x : ℝ) : |gaussianDPOptimalClip c x| ≤ c / |gaussianDPClipMass c| := by
    unfold gaussianDPOptimalClip
    rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [hc.1]) (min_le_right _ _)⟩
  have hu : BddAbove (range (gaussianDPOptimalClip c)) :=
    ⟨_, fun _ ⟨x, hx⟩ => hx ▸ (le_abs_self _).trans (hb x)⟩
  have hl : BddBelow (range (gaussianDPOptimalClip c)) :=
    ⟨_, fun _ ⟨x, hx⟩ => hx ▸ (abs_le.mp (hb x)).1⟩
  refine ⟨hf, hu, hl, ?_⟩
  simpa only [gaussianDPClipObjective_optimal hlam0 hc] using
    exists_gaussianDPBoundedStatistic_attainment hf hu hl θ₀ h0 h1 ε δ hε hδ
      hτ hε0 hκ hκ0 hκ1 hlam

end FormalDP
