import FormalDP.Privacy.IndependentSiteProduct
import FormalDP.PrivateStatistics.BernoulliRounding
import FormalDP.PrivateStatistics.ShiftedBinomialRiskTransfer

/-! The one-round additive private estimator for affine rounded site means. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Classical

namespace FormalDP

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The one-round report consists of a public offset and count bin for each
independently rounded site. -/
def federatedShiftedBinomialReport (n : ι → ℕ) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i)) :
    Kernel ((i : ι) → Dataset (X i) (n i))
      ((i : ι) → Fin (shiftedBinomialCeilWidth (δ i)) × ℕ) :=
  independentSiteKernel (fun i => (bernoulliRoundedMechanism
    (shiftedBinaryCountRelease (n i) (shiftedBinomialCeilWidth (δ i)) (shiftedBinomialCeilWidth_pos (hδ i)))
    (r i) (hr i)).kernel)

instance (n : ι → ℕ) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i)) :
    IsMarkovKernel (federatedShiftedBinomialReport n δ hδ r hr) := by
  unfold federatedShiftedBinomialReport
  infer_instance

/-- Local replacement privacy applies to the entire one-round report under
the original affected site's additive budget. -/
theorem federatedShiftedBinomialReport_isApproxDP (n : ι → ℕ) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i)) (i : ι) :
    IsApproxDPKernel (federatedShiftedBinomialReport n δ hδ r hr)
      (fun s t => Adjacent (s i) (t i) ∧ ∀ j, j ≠ i → s j = t j) 0 (δ i) := by
  unfold federatedShiftedBinomialReport
  let K (j : ι) : Kernel (Dataset (X j) (n j)) (Fin (shiftedBinomialCeilWidth (δ j)) × ℕ) :=
    (bernoulliRoundedMechanism (shiftedBinaryCountRelease (n j) (shiftedBinomialCeilWidth (δ j))
      (shiftedBinomialCeilWidth_pos (hδ j))) (r j) (hr j)).kernel
  letI (j : ι) : IsMarkovKernel (K j) := by dsimp [K]; infer_instance
  have hDP : IsApproxDPKernel (K i) Adjacent 0 (δ i) :=
    roundedShiftedBinomialMechanism_isApproxDP (n i) (hδ i) (r i) (hr i)
  exact independentSiteKernel_isApproxDP K i Adjacent hDP

/-- Exact experiment identity for independent sites and independent records
with heterogeneous raw laws. -/
theorem federatedShiftedBinomialReport_law (n : ι → ℕ) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i))
    (P : ∀ i, Fin (n i) → Measure (X i)) [∀ i j, IsProbabilityMeasure (P i j)]
    (q : ι → Icc (0:ℝ) 1) (hm : ∀ i j, ∫ x, (r i x).val ∂(P i j) = (q i).val) :
    (Measure.pi (fun i => Measure.pi (P i))).bind (federatedShiftedBinomialReport n δ hδ r hr) =
      Measure.pi (fun i => shiftedBinomialLaw (n i) (shiftedBinomialCeilWidth (δ i))
        (shiftedBinomialCeilWidth_pos (hδ i)) (q i)) := by
  unfold federatedShiftedBinomialReport
  rw [independentSiteKernel_product_bind]
  congr 1
  funext i
  exact roundedShiftedBinomialMechanism_product_law (n i) (shiftedBinomialCeilWidth (δ i))
    (shiftedBinomialCeilWidth_pos (hδ i)) (P i) (r i) (hr i) (q i) (hm i)

universe u v

/-- One-round additive attainment on the entire parameter interval. The
estimator depends only on the public design and privacy budgets, and the
risk is uniform over all independent raw laws with these rounded means. -/
theorem federatedShiftedBinomial_additive_upper :
    ∃ C > (0:ℝ), ∀ {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, MeasurableSpace (X i)],
      ∀ (n : ι → ℕ), (∀ i, 0 < n i) →
      ∀ (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i), (∀ i, δ i ≤ 1/2) →
      ∀ (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i))
      (p : ι → ℝ →ᵃ[ℝ] ℝ) (u₀ h s : ℝ), 0 ≤ h → 0 < s →
      (∀ u ∈ Icc (u₀-h) (u₀+h), ∀ i, p i u ∈ Icc (1/4:ℝ) (3/4)) →
      1 ≤ shiftedBinomialProductProfile n δ p s →
      ∃ f : ((i : ι) → Fin (shiftedBinomialCeilWidth (δ i)) × ℕ) → ℝ, Measurable f ∧
      ∀ u ∈ Icc (u₀-h) (u₀+h),
        ∀ (P : ∀ i, Fin (n i) → Measure (X i)) [∀ i j, IsProbabilityMeasure (P i j)],
        (∀ i j, ∫ x, (r i x).val ∂(P i j) = p i u) →
        Integrable (fun y => (f y-u)^2) ((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedShiftedBinomialReport n δ hδ r hr)) ∧
        (∫ y, (f y-u)^2 ∂((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedShiftedBinomialReport n δ hδ r hr))) ≤ C * min (h^2) (s^2) := by
  obtain ⟨C,hC,hEst⟩ := shiftedBinomialProduct_estimator_risk
  refine ⟨C,hC,?_⟩
  intro ι _ X _ n hn δ hδ hδ' r hr p u₀ h s hh hs hp hprofile
  obtain ⟨f,hf⟩ := hEst n hn δ hδ hδ' p u₀ h s hh hs hp hprofile
  refine ⟨shiftedBinomialReportEstimator f, shiftedBinomialReportEstimator_measurable f, ?_⟩
  intro u hu P _ hm
  let q (i : ι) : Icc (0:ℝ) 1 := ⟨p i u, by obtain ⟨h1,h2⟩ := hp u hu i; exact ⟨by linarith, by linarith⟩⟩
  rw [federatedShiftedBinomialReport_law n δ hδ r hr P q hm]
  obtain ⟨hi,he⟩ := shiftedBinomialProductRisk_integrable_eq_integral
    (fun i => shiftedBinomialCeilWidth_pos (hδ i)) q f u
  exact ⟨hi,he.trans_le (hf u hu)⟩

theorem shiftedBinomialProductProfile_capped {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (δ : ι → ℝ) (hδ₀ : ∀ i, 0 ≤ δ i) (hδ : ∀ i, δ i ≤ 1)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) :
    shiftedBinomialProductProfile n δ p t ≤
      2 * shiftedBinomialProductProfile n (fun i => min (1/2) (δ i)) p t := by
  unfold shiftedBinomialProductProfile
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let d := min (1/2:ℝ) (δ i)
  let ρ := Real.sqrt (n i:ℝ)
  let x := |((p i).linear 1)| * t
  have hx : 0 ≤ x := mul_nonneg (abs_nonneg _) ht
  have hd : δ i ≤ 2*d := by
    by_cases h : δ i ≤ 1/2
    · dsimp [d]
      rw [min_eq_right h]
      linarith only [hδ₀ i]
    · dsimp [d]
      rw [min_eq_left (le_of_not_ge h)]
      linarith only [hδ i]
  have hρ := Real.sqrt_nonneg (n i:ℝ)
  have h1 : min 1 (δ i*ρ) ≤ 2*min 1 (d*ρ) := by
    by_cases ha : d*ρ ≤ 1
    · rw [min_eq_right ha]
      exact (min_le_right _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_right hd hρ])
    · rw [min_eq_left (le_of_not_ge ha)]
      exact (min_le_left _ _).trans (by norm_num)
  change min ((n i:ℝ)*min 1 (δ i*ρ)*x^2) ((n i:ℝ)*δ i*x) ≤
      2*min ((n i:ℝ)*min 1 (d*ρ)*x^2) ((n i:ℝ)*d*x)
  by_cases h : (n i:ℝ)*min 1 (d*ρ)*x^2 ≤ (n i:ℝ)*d*x
  · rw [min_eq_left h]
    apply (min_le_left _ _).trans
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n i))) (sq_nonneg x)]
  · rw [min_eq_right (le_of_not_ge h)]
    apply (min_le_right _ _).trans
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (n i))) hx]

/-- Capping site allowances at one half at most doubles the profile's
separation scale when the original profile reaches one. -/
theorem shiftedBinomialProductProfile_capped_reaches_one {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (δ : ι → ℝ) (hδ₀ : ∀ i, 0 ≤ δ i) (hδ₁ : ∀ i, δ i ≤ 1)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) {s : ℝ} (hs : 0 < s) (h : 1 ≤ shiftedBinomialProductProfile n δ p s) :
    1 ≤ shiftedBinomialProductProfile n (fun i => min (1/2) (δ i)) p (2*s) := by
  have h₁ := h.trans (shiftedBinomialProductProfile_capped n δ hδ₀ hδ₁ p hs.le)
  have h₂ := shiftedBinomialProductProfile_grows n (fun i => min (1/2) (δ i))
    (fun i => le_min (by norm_num) (hδ₀ i)) p hs (show s ≤ 2*s by linarith only [hs])
  have hcoef : (2*s)/s = 2 := by field_simp
  rw [hcoef] at h₂
  exact h₁.trans h₂

/-- The calibrated release with each allowance capped at one half remains
private at the original larger site allowances. -/
theorem federatedShiftedBinomialReport_capped_isApproxDP (n : ι → ℕ)
    (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i)) (i : ι) :
    IsApproxDPKernel (federatedShiftedBinomialReport n (fun j => min (1/2) (δ j))
      (fun j => lt_min (by norm_num) (hδ j)) r hr)
      (fun s t => Adjacent (s i) (t i) ∧ ∀ j, j ≠ i → s j = t j) 0 (δ i) :=
  IsApproxDPKernel.mono
    (federatedShiftedBinomialReport_isApproxDP n (fun j => min (1/2) (δ j))
      (fun j => lt_min (by norm_num) (hδ j)) r hr i)
    (fun _ _ e => e) le_rfl (min_le_right _ _)

/-- The actual one-round additive estimator, expressed at any unit threshold
of the original uncapped site profile. -/
theorem federatedShiftedBinomial_capped_additive_upper :
    ∃ C > (0:ℝ), ∀ {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, MeasurableSpace (X i)],
      ∀ (n : ι → ℕ), (∀ i, 0 < n i) →
      ∀ (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i), (∀ i, δ i ≤ 1) →
      ∀ (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i))
      (p : ι → ℝ →ᵃ[ℝ] ℝ) (u₀ h s : ℝ), 0 ≤ h → 0 < s →
      (∀ u ∈ Icc (u₀-h) (u₀+h), ∀ i, p i u ∈ Icc (1/4:ℝ) (3/4)) →
      1 ≤ shiftedBinomialProductProfile n δ p s →
      ∃ f : ((i : ι) → Fin (shiftedBinomialCeilWidth (min (1/2) (δ i))) × ℕ) → ℝ, Measurable f ∧
      ∀ u ∈ Icc (u₀-h) (u₀+h),
        ∀ (P : ∀ i, Fin (n i) → Measure (X i)) [∀ i j, IsProbabilityMeasure (P i j)],
        (∀ i j, ∫ x, (r i x).val ∂(P i j) = p i u) →
        Integrable (fun y => (f y-u)^2) ((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedShiftedBinomialReport n (fun j => min (1/2) (δ j))
            (fun j => lt_min (by norm_num) (hδ j)) r hr)) ∧
        (∫ y, (f y-u)^2 ∂((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedShiftedBinomialReport n (fun j => min (1/2) (δ j))
            (fun j => lt_min (by norm_num) (hδ j)) r hr))) ≤ C * min (h^2) (s^2) := by
  obtain ⟨C,hC,hEst⟩ := federatedShiftedBinomial_additive_upper
  refine ⟨4*C, by positivity, ?_⟩
  intro ι _ X _ n hn δ hδ hδ' r hr p u₀ h s hh hs hp hprofile
  have hcap := shiftedBinomialProductProfile_capped_reaches_one n δ (fun i => (hδ i).le) hδ' p hs hprofile
  obtain ⟨f,hf,hR⟩ := hEst n hn (fun j => min (1/2) (δ j))
    (fun j => lt_min (by norm_num) (hδ j)) (fun _ => min_le_left _ _) r hr p u₀ h (2*s) hh
      (by positivity) hp hcap
  refine ⟨f,hf,?_⟩
  intro u hu P _ hmean
  obtain ⟨hi,hrisk⟩ := hR u hu P hmean
  refine ⟨hi,hrisk.trans ?_⟩
  have hmin : min (h^2) ((2*s)^2) ≤ 4*min (h^2) (s^2) := by
    by_cases hsmall : h^2 ≤ s^2
    · rw [min_eq_left hsmall]
      exact (min_le_left _ _).trans (by nlinarith only [sq_nonneg h])
    · rw [min_eq_right (le_of_not_ge hsmall)]
      exact (min_le_right _ _).trans (by ring_nf; rfl)
  have hmul := mul_le_mul_of_nonneg_left hmin hC.le
  linarith only [hmul]

end FormalDP
end
