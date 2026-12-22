import FormalDP.Papers.PreciseEfficiency.Applications.GaussianDPAdditiveLower
import FormalDP.Papers.PreciseEfficiency.Applications.GaussianDPClippingAttainment

/-! Proposition 5.5, joining the unique clipping threshold, the prescribed
finite-budget mechanism, and the arbitrary-additive-noise converse. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace FormalDP

/-- `prop:gaussian-transition-bounds`. This theorem compares fixed bounded
statistics with independent noise, under the original record replacement
budgets. The attained value is on the manuscript's effective risk scale. -/
theorem gaussianDPClipping_efficiency (θ₀ : ℝ)
    (ε δ : ℕ → ℝ) {κ lam : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hlam0 : 0 < lam) :
    ∃ c, IsGaussianDPClipThreshold lam (scalarProfileMoment κ) c ∧
      (∀ b, IsGaussianDPClipThreshold lam (scalarProfileMoment κ) b → b = c) ∧
      let C := ENNReal.ofReal (lam / ((1 + lam) * gaussianDPClipMass c))
      (∃ (R : ℕ → ℝ≥0) (Est : (n : ℕ) → EstimatorKernel ℝ n 1),
        Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
        Tendsto (fun n => (R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        (∀ n, dpGamma (ε n) (δ n) = 0 →
          ∃ z : E 1, ∀ S : Dataset ℝ n, (Est n).kernel S = Measure.dirac z) ∧
        (∀ n, 0 < n → dpGamma (ε n) (δ n) ≠ 0 → ∀ S : Dataset ℝ n,
          (Est n).kernel S = (dpFiniteBudgetRawNoiseLaw (ε n) (δ n) (hε n) (hδ n)).map
            (fun z => scalarE1 (θ₀ + dpScalarSampleMean (fun x => gaussianDPOptimalClip c (x - θ₀)) S +
              (2 * c / gaussianDPClipMass c) / n * z))) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ : ℝ => gaussianReal θ 1) scalarE1
            (Est n) (ContinuousLinearMap.id ℝ (E 1))
            {θ | |θ - θ₀| ≤ (R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n))})
          atTop (𝓝 C)) ∧
      (∀ (f : ℝ → ℝ) (hf : Measurable f) (hu : BddAbove (range f)) (hl : BddBelow (range f)),
        (∫ x, f x ∂gaussianReal 0 1) = 0 → (∫ x, x * f x ∂gaussianReal 0 1) = 1 →
        ∀ (N : ℕ → ProbabilityMeasure ℝ) (W : ℕ → Set ℝ),
        (∀ᶠ n in atTop, IsApproxDP
          (dpScalarAdditiveMeanMechanism (n := n) (fun x => f (x - θ₀))
            (hf.comp (by fun_prop)) θ₀ (N n)) (ε n) (δ n)) →
        (∀ᶠ n in atTop, θ₀ ∈ W n) →
        C ≤ liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          ⨆ (θ : ℝ) (_ : θ ∈ W n), mechanismRisk
            (dpScalarAdditiveMeanMechanism (fun x => f (x - θ₀))
              (hf.comp (by fun_prop)) θ₀ (N n)) (iidLaw (gaussianReal θ 1) n)
            (fun z => ENNReal.ofReal ((z - θ) ^ 2))) atTop) := by
  obtain ⟨c, hc, huniq⟩ := gaussianDPClipThreshold_existsUnique hlam0
    (scalarProfileMoment_pos hκ0 hκ1)
  refine ⟨c, hc, huniq, ?_, ?_⟩
  · have hε0 := ((dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ).1
    obtain ⟨hf, hu, hl, R, hR, hshr, hpriv, hlim⟩ :=
      exists_gaussianDPOptimalClip_attainment θ₀ ε δ hε hδ hτ hε0 hκ hκ0 hκ1 hlam hlam0 hc
    refine ⟨R, _, hR, hshr, hpriv, ?_, ?_, hlim⟩
    · intro n hzero
      simp only [gaussianDPBoundedStatisticMechanism, dpFiniteBudgetAffineMeanMechanism,
        dpFiniteBudgetMeanMechanism, hzero, or_true, if_true, Mechanism.postprocess_apply,
        Mechanism.deterministic, Kernel.deterministic_apply, Measure.map_dirac]
      exact ⟨_, fun _ => rfl⟩
    · intro n hn hgn S
      have hosc := (gaussianDPOptimalClip_calibration hc.1).2.2.2
      have hreadout : Measurable (fun z : ℝ => scalarE1
          (θ₀ + dpScalarSampleMean (fun x => gaussianDPOptimalClip c (x - θ₀)) S +
            (2 * c / gaussianDPClipMass c) / n * z)) :=
        scalarE1_measurable.comp (by fun_prop)
      rw [gaussianDPBoundedStatisticMechanism_release_law hf hu hl θ₀ hn (hε n) (hδ n) hgn S,
        dpFiniteBudgetRawNoiseLaw, Measure.map_map hreadout (by fun_prop), hosc]
      congr 1
      funext z
      apply PiLp.ext
      intro i
      fin_cases i
      simp [dpScalarSampleMean, scalarE1, EuclideanSpace.basisFun_apply]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [dpTau_eq]
      field_simp
  · intro f hf hu hl hmean hcal N W hDP hW
    exact gaussianDPClipping_risk_liminf f hf hu hl hmean hcal θ₀ N ε δ hε hδ hγ hτ
      hκ hκ0 hκ1 hlam0 hlam hc hDP W hW

end FormalDP
