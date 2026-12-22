import FormalDP.Papers.FiniteSample.FederatedRates
import FormalDP.PrivateStatistics.FederatedAdditiveUpper

/-! Additive site selection and affine models for common means and prevalence. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Classical
open scoped ENNReal

namespace FormalDP

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Only positive-allowance sites with a nonconstant rounded mean contribute
to the additive profile. -/
abbrev FederatedAdditiveSite (δ : ι → ℝ) (p : ι → ℝ →ᵃ[ℝ] ℝ) :=
  {i : ι // 0 < δ i ∧ (p i).linear 1 ≠ 0}

theorem shiftedBinomialProductProfile_active_eq (n : ι → ℕ) (δ : ι → ℝ)
    (hδ : ∀ i, 0 ≤ δ i) (p : ι → ℝ →ᵃ[ℝ] ℝ) (t : ℝ) :
    shiftedBinomialProductProfile (ι := FederatedAdditiveSite δ p)
      (fun i => n i.val) (fun i => δ i.val) (fun i => p i.val) t =
        shiftedBinomialProductProfile n δ p t := by
  classical
  let P := fun i : ι => 0 < δ i ∧ (p i).linear 1 ≠ 0
  let f (i : ι) := min ((n i:ℝ) * min 1 (δ i * Real.sqrt (n i:ℝ)) * (|(p i).linear 1| * t)^2)
    ((n i:ℝ) * δ i * (|(p i).linear 1| * t))
  have hz : ∑ i : {i // ¬ P i}, f i.val = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hp : 0 < δ i.val
    · have hi : (p i.val).linear 1 = 0 := by
        by_contra h
        exact i.property ⟨hp,h⟩
      simp [f, hi]
    · have hi : δ i.val = 0 := le_antisymm (le_of_not_gt hp) (hδ i.val)
      simp [f,hi]
  have h := Fintype.sum_subtype_add_sum_subtype P f
  rw [hz, add_zero] at h
  exact h

private theorem map_pi_subtype_selection {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)] (S : ι → Prop) [DecidablePred S] :
    (Measure.pi P).map (fun x (i : Subtype S) => x i.val) = Measure.pi (fun i : Subtype S => P i.val) := by
  apply (Measure.pi_eq (μ := fun i : Subtype S => P i.val) ?_).symm
  intro A hA
  have hm : Measurable (fun (x : ∀ i, X i) (i : Subtype S) => x i.val) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA)]
  let B (i : ι) : Set (X i) := if hi : S i then A ⟨i,hi⟩ else univ
  have he : (fun (x : ∀ i, X i) (i : Subtype S) => x i.val) ⁻¹' Set.univ.pi A =
      Set.univ.pi B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro h i
      unfold B
      split_ifs with hi
      · exact h ⟨i,hi⟩
      · exact mem_univ _
    · intro h i
      simpa only [B, dif_pos i.property] using h i.val
  rw [he, Measure.pi_pi]
  have hid (i : Subtype S) : P i.val (B i.val) = P i.val (A i) := by simp only [B, dif_pos i.property]
  have ho (i : {i // ¬ S i}) : P i.val (B i.val) = 1 := by simp [B, i.property]
  rw [← Fintype.prod_subtype_mul_prod_subtype S (fun i => P i (B i))]
  simp [hid, ho]

/-- The full database release omits sites with zero allowance or zero slope.
The included sites use their original allowance capped at one half. -/
def federatedActiveAdditiveReport (n : ι → ℕ) (δ : ι → ℝ) (p : ι → ℝ →ᵃ[ℝ] ℝ)
    (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i)) :
    Kernel ((i : ι) → Dataset (X i) (n i))
      ((i : FederatedAdditiveSite δ p) → Fin (shiftedBinomialCeilWidth (min (1/2) (δ i.val))) × ℕ) :=
  (federatedShiftedBinomialReport
    (ι := FederatedAdditiveSite δ p) (fun i => n i.val) (fun i => min (1/2) (δ i.val))
    (fun i => lt_min (by norm_num) i.property.1) (fun i => r i.val) (fun i => hr i.val)).comap
      (fun x i => x i.val) (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))

instance (n : ι → ℕ) (δ : ι → ℝ) (p : ι → ℝ →ᵃ[ℝ] ℝ)
    (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i)) :
    IsMarkovKernel (federatedActiveAdditiveReport n δ p r hr) := by
  unfold federatedActiveAdditiveReport
  infer_instance

theorem federatedActiveAdditiveReport_isApproxDP (n : ι → ℕ)
    (δ : ι → ℝ)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i)) (i : ι) :
    IsApproxDPKernel (federatedActiveAdditiveReport n δ p r hr)
      (fun s t => Adjacent (s i) (t i) ∧ ∀ j, j ≠ i → s j = t j) 0 (δ i) := by
  intro s t hst A hA
  simp only [federatedActiveAdditiveReport, Kernel.comap_apply]
  by_cases hi : 0 < δ i ∧ (p i).linear 1 ≠ 0
  · have h := federatedShiftedBinomialReport_capped_isApproxDP
      (ι := FederatedAdditiveSite δ p) (fun i => n i.val) (fun i => δ i.val) (fun i => i.property.1)
      (fun i => r i.val) (fun i => hr i.val) ⟨i, hi⟩
    apply h _ _ ⟨hst.1, fun j hj => hst.2 j.val (fun e => hj (Subtype.ext e))⟩ _ hA
  · have he : (fun j : FederatedAdditiveSite δ p => s j.val) = fun j : FederatedAdditiveSite δ p => t j.val := by
      funext j
      exact hst.2 j.val (fun hj => hi (hj ▸ j.property))
    rw [he]
    simp only [approxDPFactor, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact le_add_right le_rfl

private theorem activeReport_bind_eq (n : ι → ℕ) (δ : ι → ℝ) (p : ι → ℝ →ᵃ[ℝ] ℝ)
    (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i))
    (P : ∀ i, Fin (n i) → Measure (X i)) [∀ i j, IsProbabilityMeasure (P i j)] :
    (Measure.pi (fun i => Measure.pi (P i))).bind (federatedActiveAdditiveReport n δ p r hr) =
      (Measure.pi (fun i : FederatedAdditiveSite δ p => Measure.pi (P i.val))).bind
        (federatedShiftedBinomialReport (fun i : FederatedAdditiveSite δ p => n i.val)
          (fun i => min (1/2) (δ i.val)) (fun i => lt_min (by norm_num) i.property.1)
          (fun i => r i.val) (fun i => hr i.val)) := by
  ext A hA
  let K := federatedShiftedBinomialReport (fun i : FederatedAdditiveSite δ p => n i.val)
    (fun i => min (1/2) (δ i.val)) (fun i => lt_min (by norm_num) i.property.1)
    (fun i => r i.val) (fun i => hr i.val)
  let g (x : (i : ι) → Dataset (X i) (n i)) (i : FederatedAdditiveSite δ p) := x i.val
  have hg : Measurable g := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _)]
  change (∫⁻ x, K (g x) A ∂Measure.pi (fun i => Measure.pi (P i))) =
    ∫⁻ x, K x A ∂Measure.pi (fun i : FederatedAdditiveSite δ p => Measure.pi (P i.val))
  rw [← lintegral_map (K.measurable_coe hA) hg,
    map_pi_subtype_selection (fun i => Measure.pi (P i)) (fun i => 0 < δ i ∧ (p i).linear 1 ≠ 0)]

universe u v

/-- The one-round additive upper bound with the whole database as input,
the original uncapped profile, and any mix of active and inactive sites. -/
theorem federatedActiveAdditive_risk :
    ∃ C > (0:ℝ), ∀ {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, MeasurableSpace (X i)],
      ∀ (n : ι → ℕ), (∀ i, 0 < n i) →
      ∀ (δ : ι → ℝ), (∀ i, δ i ∈ Icc (0:ℝ) 1) →
      ∀ (r : ∀ i, X i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i))
      (p : ι → ℝ →ᵃ[ℝ] ℝ) (u₀ h s : ℝ), 0 ≤ h → 0 < s →
      (∀ u ∈ Icc (u₀-h) (u₀+h), ∀ i, p i u ∈ Icc (1/4:ℝ) (3/4)) →
      1 ≤ shiftedBinomialProductProfile n δ p s →
      ∃ f : ((i : FederatedAdditiveSite δ p) → Fin (shiftedBinomialCeilWidth (min (1/2) (δ i.val))) × ℕ) → ℝ,
      Measurable f ∧ ∀ u ∈ Icc (u₀-h) (u₀+h),
        ∀ (P : ∀ i, Fin (n i) → Measure (X i)) [∀ i j, IsProbabilityMeasure (P i j)],
        (∀ i : FederatedAdditiveSite δ p, ∀ j, ∫ x, (r i.val x).val ∂(P i.val j) = p i.val u) →
        Integrable (fun y => (f y-u)^2) ((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedActiveAdditiveReport n δ p r hr)) ∧
        (∫ y, (f y-u)^2 ∂((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedActiveAdditiveReport n δ p r hr))) ≤ C * min (h^2) (s^2) := by
  obtain ⟨C,hC,hEst⟩ := federatedShiftedBinomial_capped_additive_upper
  refine ⟨C,hC,?_⟩
  intro ι _ X _ n hn δ hδ r hr p u₀ h s hh hs hp hprofile
  let A := FederatedAdditiveSite δ p
  have hprof : 1 ≤ shiftedBinomialProductProfile (ι := A)
      (fun i => n i.val) (fun i => δ i.val) (fun i => p i.val) s := by
    rw [shiftedBinomialProductProfile_active_eq n δ (fun i => (hδ i).1) p s]
    exact hprofile
  obtain ⟨f,hfm,hf⟩ := hEst (ι := A) (X := fun i => X i.val) (fun i => n i.val) (fun i => hn i.val)
    (fun i => δ i.val) (fun i => i.property.1) (fun i => (hδ i.val).2)
    (fun i => r i.val) (fun i => hr i.val) (fun i => p i.val) u₀ h s hh hs
    (fun u hu i => hp u hu i.val) hprof
  refine ⟨f,hfm,?_⟩
  intro u hu P _ hmean
  rw [activeReport_bind_eq n δ p r hr P]
  exact hf u hu (fun i => P i.val) hmean

/-- The rounded common-mean success probability is affine with slope one fourth. -/
def commonMeanRoundedAffine : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (1/2) (3/4)

theorem commonMeanRoundedAffine_apply (u : ℝ) : commonMeanRoundedAffine u = 1/2+u/4 := by
  rw [commonMeanRoundedAffine, AffineMap.lineMap_apply_ring']
  ring

theorem commonMeanRoundedAffine_slope : commonMeanRoundedAffine.linear 1 = 1/4 := by
  simp [commonMeanRoundedAffine, AffineMap.lineMap_linear]
  norm_num

theorem commonMeanRoundedAffine_mem {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    commonMeanRoundedAffine u ∈ Icc (1/4:ℝ) (3/4) := by
  rw [commonMeanRoundedAffine_apply]
  exact ⟨by linarith only [hu.1], by linarith only [hu.2]⟩

/-- The augmented rounding used in the prevalence release composes with
the original affine diagnostic success probability. -/
def prevalenceRoundedAffine (raw : ℝ →ᵃ[ℝ] ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ ℝ (1/4) + (1/2:ℝ) • raw

theorem prevalenceRoundedAffine_apply (raw : ℝ →ᵃ[ℝ] ℝ) (u : ℝ) :
    prevalenceRoundedAffine raw u = 1/4+raw u/2 := by
  simp [prevalenceRoundedAffine]
  ring

theorem prevalenceRoundedAffine_slope (raw : ℝ →ᵃ[ℝ] ℝ) :
    (prevalenceRoundedAffine raw).linear 1 = raw.linear 1 / 2 := by
  simp [prevalenceRoundedAffine, AffineMap.add_linear, AffineMap.smul_linear]
  ring

theorem prevalenceRoundedAffine_mem (raw : ℝ →ᵃ[ℝ] ℝ) {u : ℝ} (hu : raw u ∈ Icc (0:ℝ) 1) :
    prevalenceRoundedAffine raw u ∈ Icc (1/4:ℝ) (3/4) := by
  rw [prevalenceRoundedAffine_apply]
  exact ⟨by linarith only [hu.1], by linarith only [hu.2]⟩

/-- Rounded slopes multiply the parameter separation in both terms of the
original additive profile. -/
theorem shiftedBinomialProductProfile_eq_federatedRateProfile (n : ι → ℕ) (δ : ι → ℝ)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) (t : ℝ) :
    shiftedBinomialProductProfile n δ p t =
      federatedRateProfile (fun _ => 0)
        (fun i => |(p i).linear 1|^2 * federatedFisherWeight (n i) (δ i))
        (fun i => |(p i).linear 1| * federatedTransportWeight (n i) (δ i)) t := by
  unfold shiftedBinomialProductProfile federatedRateProfile federatedFisherWeight federatedTransportWeight
  apply Finset.sum_congr rfl
  intro i _
  rw [zero_mul, zero_add]
  congr 1 <;> ring

/-- Comparing at the rescaled target distance recovers the unrounded
additive profile, including its zero-slope and zero-budget entries. -/
theorem shiftedBinomialProductProfile_rescale (n : ι → ℕ) (δ s : ι → ℝ)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) {a : ℝ} (ha : 0 < a)
    (hp : ∀ i, |(p i).linear 1| = a*s i) (t : ℝ) :
    shiftedBinomialProductProfile n δ p (t/a) =
      federatedRateProfile (fun _ => 0)
        (fun i => (s i)^2 * federatedFisherWeight (n i) (δ i))
        (fun i => s i * federatedTransportWeight (n i) (δ i)) t := by
  unfold shiftedBinomialProductProfile federatedRateProfile federatedFisherWeight federatedTransportWeight
  apply Finset.sum_congr rfl
  intro i _
  have h : |(p i).linear 1| * (t/a) = s i*t := by
    rw [hp]
    field_simp
  rw [h, zero_mul, zero_add]
  congr 1 <;> ring

theorem commonMeanRoundedAffine_profile (n : ι → ℕ) (δ : ι → ℝ) (t : ℝ) :
    shiftedBinomialProductProfile n δ (fun _ => commonMeanRoundedAffine) (t/(1/4)) =
      federatedRateProfile (fun _ => 0)
        (fun i => federatedFisherWeight (n i) (δ i))
        (fun i => federatedTransportWeight (n i) (δ i)) t := by
  have hs (i : ι) : |commonMeanRoundedAffine.linear 1| = (1/4:ℝ) * (fun _ : ι => 1) i := by
    rw [commonMeanRoundedAffine_slope]
    norm_num
  simpa using shiftedBinomialProductProfile_rescale n δ (fun _ => 1) (fun _ => commonMeanRoundedAffine)
    (show (0:ℝ) < 1/4 by norm_num) hs t

theorem prevalenceRoundedAffine_profile (n : ι → ℕ) (δ : ι → ℝ)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) (t : ℝ) :
    shiftedBinomialProductProfile n δ (fun i => prevalenceRoundedAffine (p i)) (t/(1/2)) =
      federatedRateProfile (fun _ => 0)
        (fun i => |(p i).linear 1|^2 * federatedFisherWeight (n i) (δ i))
        (fun i => |(p i).linear 1| * federatedTransportWeight (n i) (δ i)) t := by
  apply shiftedBinomialProductProfile_rescale _ _ _ _ (by norm_num)
  intro i
  rw [prevalenceRoundedAffine_slope, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  ring

private theorem enlargedSquaredCutoff_le {h s k : ℝ} (hk : 1 ≤ k) :
    min (h^2) ((k*s)^2) ≤ k^2 * min (h^2) (s^2) := by
  by_cases h' : h^2 ≤ s^2
  · rw [min_eq_left h']
    have hk' : (1:ℝ) ≤ k^2 := by nlinarith only [hk, sq_nonneg (k-1)]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left (sq_nonneg _) hk')
  · rw [min_eq_right (le_of_not_ge h')]
    exact (min_le_right _ _).trans_eq (by ring)

/-- Additive one-round attainment for arbitrary independent bounded records
with common mean, at the unrounded profile's unit threshold. -/
theorem federatedCommonMean_additive_upper :
    ∃ C > (0:ℝ), ∀ {ι : Type u} [Fintype ι], ∀ (n : ι → ℕ), (∀ i, 0 < n i) →
      ∀ (δ : ι → ℝ), (∀ i, δ i ∈ Icc (0:ℝ) 1) →
      ∀ h s : ℝ, h ∈ Icc (0:ℝ) 1 → 0 < s →
      1 ≤ federatedRateProfile (fun _ => 0)
        (fun i => federatedFisherWeight (n i) (δ i)) (fun i => federatedTransportWeight (n i) (δ i)) s →
      ∃ f : ((i : FederatedAdditiveSite δ (fun _ => commonMeanRoundedAffine)) →
          Fin (shiftedBinomialCeilWidth (min (1/2) (δ i.val))) × ℕ) → ℝ, Measurable f ∧
      ∀ θ ∈ Icc (-h) h,
        ∀ (P : ∀ i, Fin (n i) → Measure (Icc (-1:ℝ) 1)) [∀ i j, IsProbabilityMeasure (P i j)],
        (∀ i j, ∫ x, x.val ∂(P i j) = θ) →
        Integrable (fun y => (f y-θ)^2) ((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedActiveAdditiveReport n δ (fun _ => commonMeanRoundedAffine)
            (fun _ => boundedMeanRoundingProbability) (fun _ => boundedMeanRoundingProbability_measurable))) ∧
        (∫ y, (f y-θ)^2 ∂((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedActiveAdditiveReport n δ (fun _ => commonMeanRoundedAffine)
            (fun _ => boundedMeanRoundingProbability) (fun _ => boundedMeanRoundingProbability_measurable)))) ≤
          C * min (h^2) (s^2) := by
  obtain ⟨C,hC,hEst⟩ := federatedActiveAdditive_risk
  refine ⟨16*C, by positivity, ?_⟩
  intro ι _ n hn δ hδ h s hh hs hprofile
  have hprof : 1 ≤ shiftedBinomialProductProfile n δ (fun _ => commonMeanRoundedAffine) (s/(1/4)) := by
    rw [commonMeanRoundedAffine_profile]
    exact hprofile
  have hp (u : ℝ) (hu : u ∈ Icc (0-h) (0+h)) (i : ι) :
      commonMeanRoundedAffine u ∈ Icc (1/4:ℝ) (3/4) :=
    commonMeanRoundedAffine_mem ⟨by linarith only [hu.1, hh.2], by linarith only [hu.2, hh.2]⟩
  obtain ⟨f,hfm,hf⟩ := hEst (X := fun _ => Icc (-1:ℝ) 1) n hn δ hδ
    (fun _ => boundedMeanRoundingProbability) (fun _ => boundedMeanRoundingProbability_measurable)
    (fun _ => commonMeanRoundedAffine) 0 h (s/(1/4)) hh.1 (by positivity) hp hprof
  refine ⟨f,hfm,?_⟩
  intro θ hθ P _ hm
  have hθ' : θ ∈ Icc (0-h) (0+h) := by simpa using hθ
  obtain ⟨hi,hr⟩ := hf θ hθ' P (fun i j => by rw [boundedMeanRoundingProbability_mean, hm,
    commonMeanRoundedAffine_apply])
  refine ⟨hi,hr.trans ?_⟩
  have hcut := enlargedSquaredCutoff_le (h := h) (s := s) (k := 4) (by norm_num)
  have he : s/(1/4) = 4*s := by ring
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hcut hC.le]

/-- Additive one-round attainment throughout the prevalence interval. The
interior condition is imposed on the newly rounded probabilities, and follows
from the original probabilities belonging to the closed unit interval. -/
theorem federatedPrevalence_additive_upper :
    ∃ C > (0:ℝ), ∀ {ι : Type u} [Fintype ι], ∀ (n : ι → ℕ), (∀ i, 0 < n i) →
      ∀ (δ : ι → ℝ), (∀ i, δ i ∈ Icc (0:ℝ) 1) →
      ∀ (p : ι → ℝ →ᵃ[ℝ] ℝ) (θ₀ h s : ℝ), 0 ≤ h → 0 < s →
      ∀ hp : ∀ θ ∈ Icc (θ₀-h) (θ₀+h), ∀ i, p i θ ∈ Icc (0:ℝ) 1,
      1 ≤ federatedRateProfile (fun _ => 0)
        (fun i => |(p i).linear 1|^2 * federatedFisherWeight (n i) (δ i))
        (fun i => |(p i).linear 1| * federatedTransportWeight (n i) (δ i)) s →
      ∃ f : ((i : FederatedAdditiveSite δ (fun j => prevalenceRoundedAffine (p j))) →
          Fin (shiftedBinomialCeilWidth (min (1/2) (δ i.val))) × ℕ) → ℝ, Measurable f ∧
      ∀ θ (hθ : θ ∈ Icc (θ₀-h) (θ₀+h)),
        Integrable (fun y => (f y-θ)^2)
          ((Measure.pi (fun i => bernoulliSampleLaw (n i) ⟨p i θ, hp θ hθ i⟩)).bind
            (federatedActiveAdditiveReport n δ (fun i => prevalenceRoundedAffine (p i))
              (fun _ => prevalenceRoundingProbability) (fun _ => prevalenceRoundingProbability_measurable))) ∧
        (∫ y, (f y-θ)^2 ∂((Measure.pi (fun i => bernoulliSampleLaw (n i) ⟨p i θ, hp θ hθ i⟩)).bind
          (federatedActiveAdditiveReport n δ (fun i => prevalenceRoundedAffine (p i))
            (fun _ => prevalenceRoundingProbability) (fun _ => prevalenceRoundingProbability_measurable)))) ≤
          C * min (h^2) (s^2) := by
  obtain ⟨C,hC,hEst⟩ := federatedActiveAdditive_risk
  refine ⟨4*C, by positivity, ?_⟩
  intro ι _ n hn δ hδ p θ₀ h s hh hs hp hprofile
  have hprof : 1 ≤ shiftedBinomialProductProfile n δ (fun i => prevalenceRoundedAffine (p i)) (s/(1/2)) := by
    rw [prevalenceRoundedAffine_profile]
    exact hprofile
  obtain ⟨f,hfm,hf⟩ := hEst (X := fun _ => Bool) n hn δ hδ
    (fun _ => prevalenceRoundingProbability) (fun _ => prevalenceRoundingProbability_measurable)
    (fun i => prevalenceRoundedAffine (p i)) θ₀ h (s/(1/2)) hh (by positivity)
    (fun u hu i => prevalenceRoundedAffine_mem (p i) (hp u hu i)) hprof
  refine ⟨f,hfm,?_⟩
  intro θ hθ
  let q (i : ι) : Icc (0:ℝ) 1 := ⟨p i θ, hp θ hθ i⟩
  let P (i : ι) (_ : Fin (n i)) := bernoulliMeasure true false (q i)
  have hmean (i : FederatedAdditiveSite δ (fun j => prevalenceRoundedAffine (p j))) (j : Fin (n i.val)) :
      (∫ x, (prevalenceRoundingProbability x).val ∂(P i.val j)) = prevalenceRoundedAffine (p i.val) θ := by
    rw [prevalenceRoundedAffine_apply]
    exact prevalenceRoundingProbability_mean (q i.val)
  obtain ⟨hi,hr⟩ := hf θ hθ P hmean
  refine ⟨hi,hr.trans ?_⟩
  have hcut := enlargedSquaredCutoff_le (h := h) (s := s) (k := 2) (by norm_num)
  have he : s/(1/2) = 2*s := by ring
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hcut hC.le]

end FormalDP
end
