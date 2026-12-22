import FormalDP.Papers.FiniteSample.FederatedAttainment
import FormalDP.Papers.FiniteSample.FederatedCommonMeanLower
import FormalDP.Papers.FiniteSample.FederatedPrevalenceModel
import FormalDP.Papers.FiniteSample.FederatedSeeds

/-! Matching rates in the full public-transcript model. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Nonempty ι]

section Bridge
variable {X : ι → Type} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {Θ : Type v}

private theorem multiplicative_attainable
    (laws : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (target : Θ → ℝ)
    [∀ t i, IsProbabilityMeasure (laws t i)] (ε δ d slope : ι → ℝ)
    (f : ∀ i, X i → ℝ) (hf : ∀ i, Measurable (f i))
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i) (hd : ∀ i, 0 < d i)
    (hsens : ∀ i x y, |f i x - f i y| ≤ d i)
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (r : ℝ)
    (hR : ∀ t,
      let μ := (Measure.pi (laws t)).bind (federatedMultiplicativeReport n ε d slope f hf)
      Integrable (fun y => (g y - target t)^2) μ ∧
        (∫ y, (g y - target t)^2 ∂μ) ≤ r) :
    FederatedParallelAttainable laws target ε δ r := by
  refine federatedParallelAttainable_of_local laws target ε δ (fun _ => (0 : ℝ))
    (fun _ => federatedMultiplicativeSeed)
    (fun i => federatedMultiplicativeSeedMap (n := n i) (f i) (d i) (ε i) (slope i))
    (fun i => federatedMultiplicativeSeedMap_measurable (f i) (hf i) (d i) (ε i) (slope i))
    g hg r ?_ ?_
  · intro i
    rw [federatedMultiplicative_parallelSite_eq n ε d slope f hf i]
    exact isApproxDP_mono _ (federatedMultiplicativeSiteRelease_isApproxDP _ _ (hn i)
      (hd i) (hε i) (hsens i)) le_rfl (hδ i)
  · intro t
    dsimp only
    simp_rw [federatedMultiplicative_parallelSite_eq n ε d slope f hf]
    rw [← independentSiteKernel_product_bind]
    exact hR t

private theorem additive_attainable
    (laws : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (target : Θ → ℝ)
    [∀ t i, IsProbabilityMeasure (laws t i)] (ε δ : ι → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) (f : ∀ i, X i → Icc (0 : ℝ) 1) (hf : ∀ i, Measurable (f i))
    (g : ((i : FederatedAdditiveSite δ p) →
      Fin (shiftedBinomialCeilWidth (min (1 / 2) (δ i.val))) × ℕ) → ℝ)
    (hg : Measurable g) (r : ℝ)
    (hR : ∀ t,
      let μ := (Measure.pi (laws t)).bind (federatedActiveAdditiveReport n δ p f hf)
      Integrable (fun y => (g y - target t)^2) μ ∧
        (∫ y, (g y - target t)^2 ∂μ) ≤ r) :
    FederatedParallelAttainable laws target ε δ r := by
  refine federatedParallelAttainable_of_decoded laws target ε δ (fun _ => (false, 0, 0))
    (fun i => federatedOptionalAdditiveSeedLaw (n i) (δ i) ((p i).linear 1))
    (fun i => federatedOptionalAdditiveSeedMap (f i) (δ i) ((p i).linear 1))
    (fun i => federatedOptionalAdditiveSeedMap_measurable (f i) (hf i) (δ i) ((p i).linear 1))
    ?_ (fun t => (Measure.pi (laws t)).bind (federatedActiveAdditiveReport n δ p f hf))
    (federatedOptionalAdditiveDecode δ p) (federatedOptionalAdditiveDecode_measurable δ p)
    (fun t => federatedOptionalAdditive_parallelOutput_map_eq n δ p f hf (laws t)) g hg r hR
  intro i
  exact (federatedOptionalAdditive_parallelSite_isApproxDP n δ (fun j => (p j).linear 1) f hf i).mono
    (fun _ _ h => h) (hε i) le_rfl

end Bridge

/-- One exchange suffices for the common-mean upper bound. The matching lower
bound for arbitrary publicly adaptive protocols is `commonMeanRisk_rate_lower`. -/
theorem federatedCommonMean_rate_upper :
    ∃ C > (0 : ℝ), ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
      [MeasurableSingletonClass ι] [Nonempty ι], ∀ (n : ι → ℕ) (ε δ : ι → ℝ) (h : ℝ),
      (∀ i, 0 < n i) → (∀ i, 0 ≤ ε i) → (∀ i, δ i ∈ Icc (0 : ℝ) 1) → 0 ≤ h → h ≤ 1 →
      let b (i : ι) := federatedMultiplicativeWeight (n i) (ε i)
      let w (i : ι) := federatedFisherWeight (n i) (δ i)
      let a (i : ι) := federatedTransportWeight (n i) (δ i)
      FederatedParallelAttainable
        (fun V : FederatedCommonMeanPopulation n h => V.siteLaw) FederatedCommonMeanPopulation.mean
        ε δ (C * federatedCappedRadius b w a h ^ 2) := by
  obtain ⟨Ca, hCa, hAdd⟩ := federatedCommonMean_additive_upper
  refine ⟨4 * max 1 (max 33 Ca), by positivity, ?_⟩
  intro ι _ _ _ _ _ n ε δ h hn hε hδ hh hh1
  let b (i : ι) := federatedMultiplicativeWeight (n i) (ε i)
  let w (i : ι) := federatedFisherWeight (n i) (δ i)
  let a (i : ι) := federatedTransportWeight (n i) (δ i)
  let laws (V : FederatedCommonMeanPopulation n h) := V.siteLaw
  let target (V : FederatedCommonMeanPopulation n h) := V.mean
  have hb (i : ι) : 0 ≤ b i := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hw (i : ι) : 0 ≤ w i := mul_nonneg (by positivity)
    (le_min zero_le_one (mul_nonneg (hδ i).1 (Real.sqrt_nonneg _)))
  have ha (i : ι) : 0 ≤ a i := mul_nonneg (by positivity) (hδ i).1
  refine federatedUpper_from_branch_bounds (FederatedParallelAttainable laws target ε δ)
    (federatedParallelAttainable_mono laws target ε δ) b w a hb hw ha h 33 Ca hh
    (federatedParallelAttainable_center laws target ε δ hε 0 h (fun V => by simpa using V.mean_mem))
    ?_ ?_
  · intro hB
    obtain ⟨g, hg, hR⟩ := federatedCommonMean_multiplicative_upper n ε hn hε hh hB
    refine multiplicative_attainable laws target ε δ (fun _ => 2) (fun _ => 1)
      (fun _ x => x.val) (fun _ => measurable_subtype_coe) hn hε (fun i => (hδ i).1)
      (fun _ => by norm_num) ?_ g hg _ fun V => ?_
    · intro i x y
      rw [abs_le]
      exact ⟨by linarith [x.property.1, y.property.2], by linarith [x.property.2, y.property.1]⟩
    · have hRisk := hR V.mean V.mean_mem
        (fun i j => (V.marginal i j : Measure CentralScalarRecord)) V.marginal_mean
      rw [one_div] at hRisk
      exact hRisk
  · intro r hr hroot
    obtain ⟨g, hg, hR⟩ := hAdd n hn δ hδ h r ⟨hh, hh1⟩ hr hroot.ge
    exact additive_attainable laws target ε δ hε (fun _ => commonMeanRoundedAffine)
      (fun _ => boundedMeanRoundingProbability) (fun _ => boundedMeanRoundingProbability_measurable)
      g hg _ fun V => hR V.mean V.mean_mem
        (fun i j => (V.marginal i j : Measure CentralScalarRecord)) V.marginal_mean

/-- A single exchange attains the prevalence upper bound on the full interval.
No midpoint restriction is needed by either attaining release. -/
theorem federatedPrevalence_rate_upper :
    ∃ C > (0 : ℝ), ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
      [MeasurableSingletonClass ι] [Nonempty ι], ∀ (n : ι → ℕ) (ε δ : ι → ℝ)
      (p : ι → ℝ →ᵃ[ℝ] ℝ) (θ₀ h : ℝ),
      (∀ i, 0 < n i) → (∀ i, 0 ≤ ε i) → (∀ i, δ i ∈ Icc (0 : ℝ) 1) → 0 ≤ h →
      ∀ (hp : ∀ θ ∈ Icc (θ₀ - h) (θ₀ + h), ∀ i, p i θ ∈ Icc (0 : ℝ) 1),
      let s (i : ι) := |(p i).linear 1|
      let b (i : ι) := s i ^ 2 * federatedMultiplicativeWeight (n i) (ε i)
      let w (i : ι) := s i ^ 2 * federatedFisherWeight (n i) (δ i)
      let a (i : ι) := s i * federatedTransportWeight (n i) (δ i)
      FederatedParallelAttainable (federatedPrevalenceSiteLaw n p θ₀ h hp) Subtype.val ε δ
        (C * federatedCappedRadius b w a h ^ 2) := by
  obtain ⟨Ca, hCa, hAdd⟩ := federatedPrevalence_additive_upper
  refine ⟨4 * max 1 (max 33 Ca), by positivity, ?_⟩
  intro ι _ _ _ _ _ n ε δ p θ₀ h hn hε hδ hh hp
  let s (i : ι) := |(p i).linear 1|
  let b (i : ι) := s i ^ 2 * federatedMultiplicativeWeight (n i) (ε i)
  let w (i : ι) := s i ^ 2 * federatedFisherWeight (n i) (δ i)
  let a (i : ι) := s i * federatedTransportWeight (n i) (δ i)
  let laws := federatedPrevalenceSiteLaw n p θ₀ h hp
  let target (θ : Icc (θ₀ - h) (θ₀ + h)) := θ.val
  have hb (i : ι) : 0 ≤ b i := mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
    (le_min zero_le_one (by positivity)))
  have hw (i : ι) : 0 ≤ w i := mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
    (le_min zero_le_one (mul_nonneg (hδ i).1 (Real.sqrt_nonneg _))))
  have ha (i : ι) : 0 ≤ a i := mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (hδ i).1)
  refine federatedUpper_from_branch_bounds (FederatedParallelAttainable laws target ε δ)
    (federatedParallelAttainable_mono laws target ε δ) b w a hb hw ha h 33 Ca hh
    (federatedParallelAttainable_center laws target ε δ hε θ₀ h (fun θ => θ.property)) ?_ ?_
  · intro hB
    have he : (∑ i, federatedMultiplicativeWeight (n i) (ε i) * ((p i).linear 1)^2) = ∑ i, b i := by
      apply Finset.sum_congr rfl
      intro i _
      unfold b s
      rw [sq_abs, mul_comm]
    obtain ⟨g, hg, hR⟩ := federatedPrevalence_multiplicative_upper n ε p hn hε θ₀ hh hp
      (by rwa [he])
    refine multiplicative_attainable laws target ε δ (fun _ => 1) (fun i => (p i).linear 1)
      (fun _ => diagnosticBitValue) (fun _ => diagnosticBitValue_measurable) hn hε
      (fun i => (hδ i).1) (fun _ => by norm_num) ?_ g hg _ fun θ => ?_
    · intro i x y
      cases x <;> cases y <;> norm_num [diagnosticBitValue]
    · have hRisk := hR θ.val θ.property
      rw [he, one_div] at hRisk
      exact hRisk
  · intro r hr hroot
    obtain ⟨g, hg, hR⟩ := hAdd n hn δ hδ p θ₀ h r hh hr hp hroot.ge
    exact additive_attainable laws target ε δ hε (fun i => prevalenceRoundedAffine (p i))
      (fun _ => prevalenceRoundingProbability) (fun _ => prevalenceRoundingProbability_measurable)
      g hg _ (fun θ => hR θ.val θ.property)

end FormalDP
end
