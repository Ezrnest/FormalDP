import FormalDP.Papers.FiniteSample.BernoulliPairRelease
import FormalDP.PrivateStatistics.BernoulliHellinger
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease

/-! Fisher information of the same parameter-independent pair release. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace FormalDP

open PublicTranscript

/-- The tagged one-site release restricted to actual Bernoulli records. -/
def bernoulliPairMechanism (n : ℕ) (ε δ : ℝ) : Mechanism Bool BernoulliPairMessage n :=
  (⟨bernoulliPairLocalKernel n ε δ, inferInstance⟩ : Mechanism CentralScalarRecord BernoulliPairMessage n)
    |>.mapRecords bernoulliPairRecord (measurable_of_finite _)

theorem bernoulliPairMechanism_private (n : ℕ) (hn : 0 < n) (ε δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : IsApproxDP (bernoulliPairMechanism n ε δ) ε δ := by
  unfold bernoulliPairMechanism
  apply Mechanism.mapRecords_isApproxDP _ _ _ hε hδ
  exact bernoulliPairRelease_private n hn ε δ hε

private theorem bernoulliPairMechanism_law (n : ℕ) (ε δ : ℝ) (p : Icc (0:ℝ) 1) :
    (bernoulliSampleLaw n p).bind (bernoulliPairMechanism n ε δ).kernel =
      (bernoulliPairSample n p).bind (bernoulliPairLocalKernel n ε δ) := by
  rw [bernoulliPairSample_eq_map]
  have hF : Measurable (fun (S : Dataset Bool n) i => bernoulliPairRecord (S i)) :=
    measurable_pi_lambda _ (fun i => (measurable_of_finite bernoulliPairRecord).comp (measurable_pi_apply i))
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map ((bernoulliPairLocalKernel n ε δ).measurable_coe hA) hF]
  rfl

private theorem bernoulliPairFisher_from_local_separation {Y : Type*} [MeasurableSpace Y]
    {n : ℕ} (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    (p : Icc (0:ℝ) 1) (hp : 0 < p.val) (hp' : p.val < 1) (κ : ℝ)
    (hsep : ∃ r > (0:ℝ), ∀ q : Icc (0:ℝ) 1, p.val < q.val → q.val < p.val+r →
      κ * (q.val-p.val)^2 ≤
        squaredHellinger (((bernoulliSampleLaw n p).map bernoulliPositiveCount).bind K)
          (((bernoulliSampleLaw n q).map bernoulliPositiveCount).bind K)) :
    4*κ ≤ bernoulliCountOutputFisher K p.val := by
  by_contra! hlt
  let B := (4*κ + bernoulliCountOutputFisher K p.val)/2
  have hB₀ : bernoulliCountOutputFisher K p.val < B := by unfold B; linarith
  have hB₁ : B < 4*κ := by unfold B; linarith
  have hNu := (continuousAt_bernoulliCountOutputFisher K hp hp').eventually_lt
    (continuousAt_const (y := B)) hB₀
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp hNu
  obtain ⟨r, hr, hsep⟩ := hsep
  let t := min s (min r (1-p.val))/2
  have ht : 0 < t := half_pos (lt_min hs (lt_min hr (sub_pos.mpr hp')))
  have hts : t < s := (half_lt_self (lt_min hs (lt_min hr (sub_pos.mpr hp')))).trans_le (min_le_left _ _)
  have htr : t < r := (half_lt_self (lt_min hs (lt_min hr (sub_pos.mpr hp')))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have ht1 : t < 1-p.val := (half_lt_self (lt_min hs (lt_min hr (sub_pos.mpr hp')))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  let q : Icc (0:ℝ) 1 := ⟨p.val+t, by linarith, by linarith⟩
  have hqt : q.val-p.val = t := by simp [q]
  have hq : q.val < 1 := by dsimp [q]; linarith
  have hpq : p.val < q.val := by dsimp [q]; linarith
  let η := min p.val (1-q.val)
  have hη : 0 < η := lt_min hp (sub_pos.mpr hq)
  have hI (u : ℝ) (hu : u ∈ Icc p.val q.val) : bernoulliCountOutputFisher K u ≤ B := by
    have hu' : u ∈ Metric.ball p.val s := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith only [hu.2, hts, hqt]
    exact (hs' hu').le
  have hupper := hellingerSq_le_countOutputFisher_segment K p q hη (min_le_left _ _)
    (show q.val ≤ 1-η by have h : η ≤ 1-q.val := min_le_right _ _; linarith) hpq.le hI
  let L (u : Icc (0:ℝ) 1) := ((bernoulliSampleLaw n u).map bernoulliPositiveCount).bind K
  have hac (u : Icc (0:ℝ) 1) : L u ≪ bernoulliCountOutputReference K := by
    unfold L
    rw [bernoulliCountOutputLaw_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hs := hsep q hpq (by linarith only [htr, hqt])
  rw [squaredHellinger_eq (hac p) (hac q)] at hs
  have hfin := hs.trans hupper
  rw [hqt] at hfin
  nlinarith only [hfin, mul_pos (sub_pos.mpr hB₁) (sq_pos_of_pos ht)]

/-- The same pair-separation mechanism attains the quadratic local
information scale uniformly at all interior Bernoulli probabilities. -/
theorem bernoulliPairMechanism_fisher_weights_attainment :
    ∃ c > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → δ ≤ 1 →
      ∀ p : Icc (0:ℝ) 1, 0 < p.val → p.val < 1 →
        c * (federatedMultiplicativeWeight n ε + federatedFisherWeight n δ) ≤
          bernoulliCountOutputFisher (bernoulliCountKernel (bernoulliPairMechanism n ε δ)) p.val := by
  obtain ⟨c,hc,_,hsep⟩ := bernoulliPairLocalKernel_separates
  refine ⟨4*c, by positivity, ?_⟩
  intro n hn ε δ hε hδ hδ' p hp hp'
  let M := bernoulliPairMechanism n ε δ
  let K := bernoulliCountKernel M
  let b := federatedMultiplicativeWeight n ε
  let w := federatedFisherWeight n δ
  let a := federatedTransportWeight n δ
  let B := b+w
  have hw : w ≤ a * Real.sqrt (n:ℝ) := by
    unfold w a federatedFisherWeight federatedTransportWeight
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n)).trans_eq (by ring)
  have hnear₁ : ∀ᶠ u : ℝ in 𝓝 p.val, (u-p.val) * Real.sqrt (n:ℝ) < 1 := by
    apply (show ContinuousAt (fun u : ℝ => (u-p.val)*Real.sqrt (n:ℝ)) p.val by fun_prop).eventually_lt
      (continuousAt_const (y := (1:ℝ)))
    simp
  have hnear₂ : ∀ᶠ u : ℝ in 𝓝 p.val, B * (u-p.val)^2 < 1 := by
    apply (show ContinuousAt (fun u : ℝ => B*(u-p.val)^2) p.val by fun_prop).eventually_lt
      (continuousAt_const (y := (1:ℝ)))
    simp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hnear₁.and hnear₂)
  have hlocal : 4*(c*B) ≤ bernoulliCountOutputFisher K p.val := by
    apply bernoulliPairFisher_from_local_separation K p hp hp'
    refine ⟨r,hr,?_⟩
    intro q hpq hq
    let t := q.val-p.val
    have ht : 0 ≤ t := sub_nonneg.mpr hpq.le
    have hqball : q.val ∈ Metric.ball p.val r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht]
      linarith
    obtain ⟨hroot, hcap⟩ := hball hqball
    have hat : w*t^2 ≤ a*t := by
      have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hδ
      have hh := mul_le_mul_of_nonneg_right hw ht
      have hh' := mul_le_mul_of_nonneg_left hroot.le ha
      have hwt : w*t ≤ a := by nlinarith only [hh,hh']
      nlinarith only [mul_le_mul_of_nonneg_right hwt ht]
    have he : min 1 (bernoulliPairSiteProfile n ε δ p q) = B*t^2 := by
      change min 1 (b*|p.val-q.val|^2 + min (w*|p.val-q.val|^2) (a*|p.val-q.val|)) = _
      rw [show |p.val-q.val| = t by rw [abs_sub_comm, abs_of_nonneg ht],
        min_eq_left hat, ← add_mul, min_eq_right hcap.le]
    have hlo := hsep n hn ε δ hε hδ hδ' p q
    change _ ≤ squaredHellinger (((bernoulliSampleLaw n p).map bernoulliPositiveCount).bind K)
      (((bernoulliSampleLaw n q).map bernoulliPositiveCount).bind K)
    rw [he] at hlo
    rw [bernoulliCountKernel_output M p, bernoulliCountKernel_output M q,
      bernoulliPairMechanism_law, bernoulliPairMechanism_law]
    simpa only [mul_assoc] using hlo
  simpa only [mul_assoc] using hlocal

private theorem bernoulliJointFisherRate_le_siteWeights (n : ℕ) (ε : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (n:ℝ) * min 1 ((n:ℝ)*(Real.exp ε-1)^2 + δ*Real.sqrt (n:ℝ)) ≤
      federatedMultiplicativeWeight n ε + federatedFisherWeight n δ := by
  unfold federatedMultiplicativeWeight federatedFisherWeight
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  let x := (n:ℝ)*(Real.exp ε-1)^2
  let y := δ*Real.sqrt (n:ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := mul_nonneg hδ (Real.sqrt_nonneg _)
  change min 1 (x+y) ≤ min 1 x + min 1 y
  by_cases hb : x ≤ 1
  · rw [min_eq_right hb]
    by_cases ha : y ≤ 1
    · rw [min_eq_right ha]
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge ha)]
      exact (min_le_left _ _).trans (by linarith only [hx])
  · rw [min_eq_left (le_of_not_ge hb)]
    exact (min_le_left _ _).trans (by linarith only [le_min zero_le_one hy])

/-- The same pair-separation mechanism attains the quadratic local
information scale uniformly at all interior Bernoulli probabilities. -/
theorem bernoulliPairMechanism_fisher_attainment :
    ∃ c > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → δ ≤ 1 →
      ∀ p : Icc (0:ℝ) 1, 0 < p.val → p.val < 1 →
        c * ((n:ℝ) * min 1 ((n:ℝ)*(Real.exp ε-1)^2 + δ*Real.sqrt (n:ℝ))) ≤
          bernoulliCountOutputFisher (bernoulliCountKernel (bernoulliPairMechanism n ε δ)) p.val := by
  obtain ⟨c, hc, h⟩ := bernoulliPairMechanism_fisher_weights_attainment
  refine ⟨c, hc, ?_⟩
  intro n hn ε δ hε hδ hδ' p hp hp'
  exact (mul_le_mul_of_nonneg_left (bernoulliJointFisherRate_le_siteWeights n ε hδ) hc.le).trans
    (h n hn ε δ hε hδ hδ' p hp hp')

/-- The sum of the two capped site weights is between one and two times
the existing joint capped Fisher scale. -/
theorem bernoulliSiteFisherWeights_compare_joint (n : ℕ) (ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    let J := (n:ℝ) * min 1 ((n:ℝ)*(Real.exp ε-1)^2 + δ*Real.sqrt (n:ℝ))
    let B := federatedMultiplicativeWeight n ε + federatedFisherWeight n δ
    J ≤ B ∧ B ≤ 2*J := by
  refine ⟨bernoulliJointFisherRate_le_siteWeights n ε hδ, ?_⟩
  unfold federatedMultiplicativeWeight federatedFisherWeight
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  let x := (n:ℝ)*(Real.exp ε-1)^2
  let y := δ*Real.sqrt (n:ℝ)
  change min 1 x + min 1 y ≤ 2*min 1 (x+y)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := mul_nonneg hδ (Real.sqrt_nonneg _)
  have h₁ : min 1 x ≤ min 1 (x+y) := min_le_min le_rfl (le_add_of_nonneg_right hy)
  have h₂ : min 1 y ≤ min 1 (x+y) := min_le_min le_rfl (le_add_of_nonneg_left hx)
  linarith only [h₁,h₂]

universe u

/-- Uniform Fisher information comparison. The same
tagged site mechanism is admissible for the full competing mechanism class.
The upper bound applies to every private output channel, hence also bounds
their supremum. -/
theorem bernoulliPairMechanism_uniform_fisher :
    ∃ c > (0:ℝ), ∀ (n : ℕ), 0 < n → ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → δ < 1 →
      IsApproxDP (bernoulliPairMechanism n ε δ) ε δ ∧
      ∀ η : ℝ, 0 < η → η < 1/2 → ∀ p : Icc (0:ℝ) 1, p.val ∈ Icc η (1-η) →
        let B := federatedMultiplicativeWeight n ε + federatedFisherWeight n δ
        c * B ≤ bernoulliCountOutputFisher (bernoulliCountKernel (bernoulliPairMechanism n ε δ)) p.val ∧
        ∀ {Y : Type u} [MeasurableSpace Y] (M : Mechanism Bool Y n), IsApproxDP M ε δ →
          bernoulliCountOutputFisher (bernoulliCountKernel M) p.val ≤ (512/η^4)*B := by
  obtain ⟨c, hc, hlo⟩ := bernoulliPairMechanism_fisher_weights_attainment
  refine ⟨c, hc, ?_⟩
  intro n hn ε δ hε hδ hδ'
  refine ⟨bernoulliPairMechanism_private n hn ε δ hε hδ, ?_⟩
  intro η hη _ p hp
  refine ⟨hlo n hn ε δ hε hδ hδ'.le p (hη.trans_le hp.1) (by linarith only [hp.2,hη]), ?_⟩
  intro Y _ M hM
  have hh := bernoulliCountKernel_fisher_le M hn hη hp.1 hp.2 hM hε hδ
  rw [mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (bernoulliJointFisherRate_le_siteWeights n ε hδ)
    (by positivity))

end FormalDP
