import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.BernoulliCount
import FormalDP.Papers.PreciseEfficiency.Applications.GaussianDPClipping
import FormalDP.Statistics.Decision.Risk
import FormalDP.PrivateStatistics.Risk.ScalarProfileEquality
import FormalDP.Probability.RealAdditiveMoments
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Data.Fintype.Fin

/-! Sharp noise necessity in `eq:gauss-transition-noise-lower`. The argument
uses only record-level privacy and an additive law, so the observation
distribution and the Gaussian assumption are unnecessary here. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace FormalDP

/-- The mean of the fixed statistic, prior to the independent noise. -/
def dpScalarSampleMean {X : Type*} {n : ℕ} (f : X → ℝ) (s : Dataset X n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, f (s i)

/-- The law of the prescribed noisy empirical statistic on each dataset. -/
def dpScalarAdditiveMeanMechanism {X : Type*} [MeasurableSpace X] {n : ℕ}
    (f : X → ℝ) (hf : Measurable f) (center : ℝ) (N : ProbabilityMeasure ℝ) :
    Mechanism X ℝ n where
  kernel := (additiveNoiseKernel N).comap (fun s => center + dpScalarSampleMean f s) (by
    unfold dpScalarSampleMean
    fun_prop)
  markov := inferInstance

theorem dpScalarAdditiveMeanMechanism_apply {X : Type*} [MeasurableSpace X] {n : ℕ}
    (f : X → ℝ) (hf : Measurable f) (center : ℝ) (N : ProbabilityMeasure ℝ)
    (s : Dataset X n) :
    (dpScalarAdditiveMeanMechanism f hf center N).kernel s =
      (translatedProbabilityMeasure (center + dpScalarSampleMean f s) N : Measure ℝ) := by
  rw [dpScalarAdditiveMeanMechanism, Kernel.comap_apply, additiveNoiseKernel_apply,
    translatedProbabilityMeasure_coe]

/-- The centered law on the privacy scale. Its extended second moment is the
scaled variance, including infinite second moments. -/
def dpCenteredNoise (a : ℝ) (N : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  N.map (f := fun z => a * (z - ∫ x, x ∂(N : Measure ℝ))) (by fun_prop)

private theorem dpScalarAdditiveMean_normalize {X : Type*} [MeasurableSpace X] {n : ℕ}
    (f : X → ℝ) (hf : Measurable f) (center a baseline : ℝ)
    (N : ProbabilityMeasure ℝ) (s : Dataset X n) :
    ((dpScalarAdditiveMeanMechanism f hf center N).postprocess
      (fun z => a * (z - center - baseline - ∫ x, x ∂(N : Measure ℝ)))
      (by fun_prop)).kernel s =
      (translatedProbabilityMeasure (a * (dpScalarSampleMean f s - baseline))
        (dpCenteredNoise a N) : Measure ℝ) := by
  rw [Mechanism.postprocess_apply, dpScalarAdditiveMeanMechanism_apply]
  simp only [translatedProbabilityMeasure_coe, dpCenteredNoise, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

private def twoValuePath {X : Type*} {n : ℕ} (x y : X) (r : ℕ) : Dataset X n :=
  replacementPath (fun _ => y) (fun _ => x) r

private theorem twoValuePath_mean {X : Type*} {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (f : X → ℝ) (x y : X) :
    dpScalarSampleMean f (twoValuePath (n := n) x y r) =
      f y + (r : ℝ) / n * (f x - f y) := by
  have h (i : Fin n) : f (twoValuePath x y r i) =
      f y + if (i : ℕ) < r then f x - f y else 0 := by
    simp only [twoValuePath, replacementPath]
    split <;> ring
  unfold dpScalarSampleMean
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Fin.card_filter_val_lt, min_eq_right hr]
  simp only [nsmul_eq_mul]
  field_simp

private theorem twoValuePath_reach_le {X : Type*} {n r s : ℕ} (x y : X) (hrs : r ≤ s) :
    ApproxDPReach (twoValuePath (n := n) x y r) (twoValuePath x y s) (s - r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [Nat.add_sub_cancel_left]
  clear hrs
  induction d generalizing r with
  | zero =>
    simpa using ApproxDPReach.refl (twoValuePath (n := n) x y r)
  | succ d ih =>
    have hidx : r + (d + 1) = r + 1 + d := by omega
    rw [hidx]
    exact ApproxDPReach.step (replacementPath_step (fun _ : Fin n => y) (fun _ => x) r)
      ih

private theorem twoValuePath_reach_ge {X : Type*} {n r s : ℕ} (x y : X) (hrs : s ≤ r) :
    ApproxDPReach (twoValuePath (n := n) x y r) (twoValuePath x y s) (r - s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [Nat.add_sub_cancel_left]
  clear hrs
  induction d with
  | zero =>
    simpa using ApproxDPReach.refl (twoValuePath (n := n) x y s)
  | succ d ih =>
    apply ApproxDPReach.step _ ih
    intro i j hi hj
    exact replacementPath_step (fun _ : Fin n => y) (fun _ => x) (s + d)
      i j (Ne.symm hi) (Ne.symm hj)

private theorem twoValuePath_reach {X : Type*} {n r s : ℕ} (x y : X) :
    ApproxDPReach (twoValuePath (n := n) x y r) (twoValuePath x y s)
      (Int.natAbs ((r : ℤ) - s)) := by
  rcases le_total r s with h | h
  · convert twoValuePath_reach_le x y h using 1
    rw [← Int.natAbs_neg, neg_sub, ← Int.ofNat_sub h, Int.natAbs_natCast]
  · convert twoValuePath_reach_ge x y h using 1
    rw [← Int.ofNat_sub h, Int.natAbs_natCast]

private theorem movingTranslation_tendsto (a : ℕ → ℝ) {a₀ : ℝ}
    (Q : ℕ → ProbabilityMeasure ℝ) (Q₀ : ProbabilityMeasure ℝ)
    (ha : Tendsto a atTop (𝓝 a₀)) (hQ : Tendsto Q atTop (𝓝 Q₀)) :
    Tendsto (fun n => translatedProbabilityMeasure (a n) (Q n)) atTop
      (𝓝 (translatedProbabilityMeasure a₀ Q₀)) := by
  have he (t : ℝ) (R : ProbabilityMeasure ℝ) :
      additiveOutputProbabilityMeasure (diracProba t) R = translatedProbabilityMeasure t R := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [additiveOutputProbabilityMeasure_coe, translatedProbabilityMeasure_coe]
    change ((Measure.dirac t).prod (R : Measure ℝ)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      (R : Measure ℝ).map (fun y => t + y)
    rw [Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hd := continuous_diracProba.continuousAt.tendsto.comp ha
  simpa only [he] using additiveNoiseOutputProbabilityMeasure_tendsto
    (fun n => diracProba (a n)) Q (diracProba a₀) Q₀ hd hQ

private theorem dpAdditiveMean_scaledLimit_profile {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (hf : Measurable f) (center : ℝ) (N : ℕ → ProbabilityMeasure ℝ)
    (e d : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hd : ∀ n, 0 ≤ d n)
    (hγ : Tendsto (fun n => dpGamma (e n) (d n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (e n) (d n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (e n) (d n)) atTop (𝓝 κ)) (hκ0 : 0 ≤ κ)
    (hDP : ∀ᶠ n in atTop, IsApproxDP (dpScalarAdditiveMeanMechanism (n := n) f hf center (N n)) (e n) (d n))
    (x y : X) (u : ℕ → ℕ) (hu : StrictMono u) (Q : ProbabilityMeasure ℝ)
    (hQ : Tendsto (fun n => dpCenteredNoise (dpTau (u n) (e (u n)) (d (u n))) (N (u n)))
      atTop (𝓝 Q)) :
    ∃ K : ProfileKernel κ ℝ ℝ, ∀ t, K.kernel t = (Q : Measure ℝ).map
      (fun z => (f x - f y) * t + z) := by
  let p : Ioo (0 : ℝ) 1 := ⟨1/2, by norm_num⟩
  let F : ℝ → ℝ := fun t => (f x - f y) * t
  let Qn := fun n => dpCenteredNoise (dpTau n (e n) (d n)) (N n)
  let c := fun t n => dpBernoulliCanonicalCount p (fun k => dpTau k (e k) (d k)) t n
  let a := fun t n => F (dpBernoulliScaledCount p (fun k => dpGamma (e k) (d k)) n (c t n))
  let S := fun t n => twoValuePath (n := n) x y ((c t n).val true)
  let b := f y + p.val * (f x - f y)
  let M := fun n => (dpScalarAdditiveMeanMechanism (n := n) f hf center (N n)).postprocess
    (fun z => dpTau n (e n) (d n) * (z - center - b - ∫ x, x ∂(N n : Measure ℝ)))
    (by fun_prop)
  have hL (t : ℝ) {n : ℕ} (hn : 0 < n) :
      (M n).kernel (S t n) = (translatedProbabilityMeasure (a t n) (Qn n) : Measure ℝ) := by
    have hcount : (c t n).val true ≤ n := by
      simpa only [countRepresentative_counts] using datasetCounts_le (countRepresentative (c t n)) true
    dsimp only [M, S]
    rw [dpScalarAdditiveMean_normalize, twoValuePath_mean hn hcount]
    apply congrArg (fun z => (translatedProbabilityMeasure z (Qn n) : Measure ℝ))
    dsimp [a, F, dpBernoulliScaledCount, dpTau, b]
    field_simp
    ring
  have ha (t : ℝ) : Tendsto (fun n => a t n) atTop (𝓝 (F t)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp
      (dpBernoulliCanonicalCount_state_tendsto p e d he hd hγ hτ t)
  have hyd t := movingTranslation_tendsto (fun n => a t (u n)) (fun n => Qn (u n)) Q
    ((ha t).comp hu.tendsto_atTop) hQ
  let L := (additiveNoiseKernel Q).comap F (by dsimp [F]; fun_prop)
  have hLK (t : ℝ) :
      L t = (translatedProbabilityMeasure (F t) Q : Measure ℝ) := by
    rw [Kernel.comap_apply, additiveNoiseKernel_apply, translatedProbabilityMeasure_coe]
  refine ⟨⟨L, inferInstance, ?_⟩, fun t => hLK t⟩
  intro s t
  rw [hLK, hLK]
  have hlim := dpBernoulliCanonicalRadius_group_limits p e d he hd hγ hτ hκ hκ0 s t
  apply measure_affine_le_of_weak_tendsto_of_tendsto
    (fun n => translatedProbabilityMeasure (a s (u n)) (Qn (u n)))
    (fun n => translatedProbabilityMeasure (a t (u n)) (Qn (u n)))
    _ _ (hyd s) (hyd t) _ _ _ _ (hlim.1.comp hu.tendsto_atTop) (hlim.2.comp hu.tendsto_atTop)
    ENNReal.ofReal_ne_top
  filter_upwards [hu.tendsto_atTop.eventually (eventually_gt_atTop (0 : ℕ)),
    hu.tendsto_atTop.eventually hDP] with n hn hpriv
  intro A hA
  rw [← hL s hn, ← hL t hn]
  have hM : IsApproxDP (M (u n)) (e (u n)) (d (u n)) :=
    IsApproxDP.postprocess _ hpriv _ (by fun_prop)
  exact IsApproxDP.chain_bound (M (u n)) hM (he (u n)) (hd (u n))
    (twoValuePath_reach x y) A hA


private theorem dpScalarAdditiveNoise_pair_liminf {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (hf : Measurable f) (center : ℝ) (N : ℕ → ProbabilityMeasure ℝ)
    (e d : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hd : ∀ n, 0 ≤ d n)
    (hγ : Tendsto (fun n => dpGamma (e n) (d n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (e n) (d n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (e n) (d n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hDP : ∀ᶠ n in atTop, IsApproxDP (dpScalarAdditiveMeanMechanism (n := n) f hf center (N n)) (e n) (d n))
    (x y : X) :
    ENNReal.ofReal ((f x - f y) ^ 2 * scalarProfileMoment κ) ≤
      liminf (fun n => probabilityMeasureRealSecondMoment
        (dpCenteredNoise (dpTau n (e n) (d n)) (N n))) atTop := by
  by_cases hxy : f x - f y = 0
  · simp [hxy]
  let Qn := fun n => dpCenteredNoise (dpTau n (e n) (d n)) (N n)
  let m := fun n => probabilityMeasureRealSecondMoment (Qn n)
  let C := ENNReal.ofReal ((f x - f y) ^ 2 * scalarProfileMoment κ)
  change C ≤ liminf m atTop
  by_contra! hbad
  obtain ⟨b, hb, hbC⟩ := exists_between hbad
  have hsmall : ∃ᶠ n in atTop, m n < b :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hb
  obtain ⟨u, hu, h⟩ := extraction_of_frequently_atTop hsmall
  have hbtop : b ≠ ∞ := ne_of_lt (hbC.trans_le le_top)
  obtain ⟨v, Q, hv, hQ, hmoment⟩ :=
    probabilityMeasure_exists_subseq_tendsto_of_uniform_secondMoment_ennreal
      (Qn ∘ u) b hbtop (fun n => (h n).le)
  have hweak : Tendsto (Qn ∘ (u ∘ v)) atTop (𝓝 Q) := hQ
  obtain ⟨K, hK⟩ := dpAdditiveMean_scaledLimit_profile
    f hf center N e d he hd hγ hτ hκ hκ0 hDP x y (u ∘ v) (hu.comp hv) Q hweak
  exact (not_le_of_gt hbC)
    ((scaledAdditiveProfile_secondMoment_lower_bound (Q : Measure ℝ)
      K hK hκ0 hκ1 hxy).trans hmoment)

/-- Necessity of the sharp variance term in S7.4.1 for unrestricted independent
additive noise laws. Replacement privacy is over the full record space, and
the oscillation endpoints need not be attained. -/
theorem dpScalarAdditiveNoise_oscillation_liminf {X : Type*} [MeasurableSpace X] [Nonempty X]
    (f : X → ℝ) (hf : Measurable f) (hu : BddAbove (range f)) (hl : BddBelow (range f))
    (center : ℝ) (N : ℕ → ProbabilityMeasure ℝ)
    (e d : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hd : ∀ n, 0 ≤ d n)
    (hγ : Tendsto (fun n => dpGamma (e n) (d n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (e n) (d n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (e n) (d n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hDP : ∀ᶠ n in atTop, IsApproxDP (dpScalarAdditiveMeanMechanism (n := n) f hf center (N n)) (e n) (d n)) :
    ENNReal.ofReal (scalarOscillation f ^ 2 * scalarProfileMoment κ) ≤
      liminf (fun n => probabilityMeasureRealSecondMoment
        (dpCenteredNoise (dpTau n (e n) (d n)) (N n))) atTop := by
  let L := liminf (fun n => probabilityMeasureRealSecondMoment
    (dpCenteredNoise (dpTau n (e n) (d n)) (N n))) atTop
  change _ ≤ L
  by_cases hL : L = ∞
  · simp [hL]
  have hv := scalarProfileMoment_pos hκ0 hκ1
  have hD0 := scalarOscillation_nonneg f hu hl
  have hR : 0 ≤ L.toReal / scalarProfileMoment κ := div_nonneg ENNReal.toReal_nonneg hv.le
  have hdiam : DiameterLE f (Real.sqrt (L.toReal / scalarProfileMoment κ)) := by
    intro x y
    rw [Real.norm_eq_abs]
    have h :=
      dpScalarAdditiveNoise_pair_liminf f hf center N e d he hd hγ hτ hκ hκ0 hκ1 hDP x y
    change _ ≤ L at h
    have hh := (ENNReal.toReal_mono hL h)
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    have hs : |f x - f y| ^ 2 ≤ L.toReal / scalarProfileMoment κ := by
      rw [sq_abs, le_div_iff₀ hv]
      exact hh
    exact (Real.le_sqrt (abs_nonneg _) hR).mpr hs
  have hD := scalarOscillation_le_of_diameterLE f hdiam
  apply (ENNReal.ofReal_le_iff_le_toReal hL).mpr
  exact (le_div_iff₀ hv).mp ((Real.le_sqrt hD0 hR).mp hD)


/-- The privacy-scale moment used in the converse is the scaled extended variance. -/
theorem dpCenteredNoise_secondMoment (a : ℝ) (N : ProbabilityMeasure ℝ) :
    probabilityMeasureRealSecondMoment (dpCenteredNoise a N) =
      ENNReal.ofReal (a ^ 2) * evariance id (N : Measure ℝ) := by
  rw [probabilityMeasureRealSecondMoment, dpCenteredNoise, ProbabilityMeasure.toMeasure_map,
    lintegral_map (by fun_prop) (by fun_prop), evariance_eq_lintegral_ofReal]
  simp only [id_eq, mul_pow, ENNReal.ofReal_mul (sq_nonneg a)]
  rw [lintegral_const_mul _ (by fun_prop)]

private theorem dpScalarSampleMean_measurable {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (dpScalarSampleMean (n := n) f) := by
  unfold dpScalarSampleMean
  fun_prop

private theorem dpScalarSampleMean_moments {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 P) (hmean : ∫ x, f x ∂P = 0) {n : ℕ} (hn : 0 < n) :
    MemLp (dpScalarSampleMean f) 2 (iidLaw P n) ∧
      (∫ S, dpScalarSampleMean f S ∂iidLaw P n) = 0 ∧
      (∫ S, dpScalarSampleMean f S ^ 2 ∂iidLaw P n) = (∫ x, f x ^ 2 ∂P) / n := by
  let g : Fin n → Dataset X n → ℝ := fun i S => f (S i)
  have hm (i : Fin n) : MeasurePreserving (fun S : Dataset X n => S i) (iidLaw P n) P :=
    measurePreserving_eval (fun _ : Fin n => P) i
  have hg (i : Fin n) : MemLp (g i) 2 (iidLaw P n) := hf2.comp_measurePreserving (hm i)
  have h0 (i : Fin n) : ∫ S, g i S ∂iidLaw P n = 0 := by
    have he := integral_map (μ := iidLaw P n)
      (hm i).measurable.aemeasurable hf.aestronglyMeasurable
    rw [(hm i).map_eq] at he
    exact he.symm.trans hmean
  have hi : iIndepFun g (iidLaw P n) := (iidLaw_independent P n).comp (fun _ => f) (fun _ => hf)
  have hs : MemLp (fun S => ∑ i : Fin n, g i S) 2 (iidLaw P n) :=
    memLp_finsetSum _ (fun i _ => hg i)
  refine ⟨hs.const_mul _, ?_, ?_⟩
  · change (∫ S, (n : ℝ)⁻¹ * ∑ i : Fin n, g i S ∂iidLaw P n) = 0
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hg i).integrable (by norm_num))]
    simp only [h0, Finset.sum_const_zero, mul_zero]
  · change (∫ S, ((n : ℝ)⁻¹ * ∑ i : Fin n, g i S) ^ 2 ∂iidLaw P n) = _
    simp only [mul_pow, integral_const_mul]
    rw [independent_centered_sum_second_moment g hg hi h0]
    have h2 (i : Fin n) : (∫ S, g i S ^ 2 ∂iidLaw P n) = ∫ x, f x ^ 2 ∂P := by
      have he := integral_map (μ := iidLaw P n)
        (hm i).measurable.aemeasurable (hf.pow_const 2).aestronglyMeasurable
      rw [(hm i).map_eq] at he
      exact he.symm
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp

/-- The center risk retains the full sampling term and the extended noise
second moment, with no moment assumptions on the independent noise. -/
theorem dpScalarAdditiveMeanMechanism_centerRisk {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 P) (hmean : ∫ x, f x ∂P = 0) {n : ℕ} (hn : 0 < n)
    (center : ℝ) (N : ProbabilityMeasure ℝ) :
    mechanismRisk (dpScalarAdditiveMeanMechanism f hf center N) (iidLaw P n)
      (fun z => ENNReal.ofReal ((z - center) ^ 2)) =
      ENNReal.ofReal ((∫ x, f x ^ 2 ∂P) / n) + probabilityMeasureRealSecondMoment N := by
  let m := dpScalarSampleMean (n := n) f
  have hm := dpScalarSampleMean_measurable hf n
  let U : ProbabilityMeasure (Dataset X n) := ⟨iidLaw P n, inferInstance⟩
  let Q : ProbabilityMeasure ℝ := U.map (f := m) hm.aemeasurable
  have hQ : (Q : Measure ℝ) = (iidLaw P n).map m := by
    rw [ProbabilityMeasure.toMeasure_map]
    rfl
  obtain ⟨hM2, hM0, hMv⟩ := dpScalarSampleMean_moments P hf hf2 hmean hn
  have hQ0 : ∫ x : ℝ, x ∂(Q : Measure ℝ) = 0 := by
    rw [hQ, integral_map hm.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x) _)]
    exact hM0
  have hQ2 : probabilityMeasureRealSecondMoment Q = ENNReal.ofReal ((∫ x, f x ^ 2 ∂P) / n) := by
    rw [probabilityMeasureRealSecondMoment, hQ, lintegral_map (by fun_prop) hm,
      ← ofReal_integral_eq_lintegral_ofReal hM2.integrable_sq
        (ae_of_all _ (fun _ => sq_nonneg _)), hMv]
  have hR : mechanismRisk (dpScalarAdditiveMeanMechanism f hf center N) (iidLaw P n)
      (fun z => ENNReal.ofReal ((z - center) ^ 2)) =
      probabilityMeasureRealSecondMoment (additiveOutputProbabilityMeasure Q N) := by
    rw [probabilityMeasureRealSecondMoment, additiveOutputProbabilityMeasure_coe]
    change _ = ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2)
      ∂((Q : Measure ℝ).prod (N : Measure ℝ)).map (fun p : ℝ × ℝ => p.1 + p.2)
    rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop), hQ,
      lintegral_map (by fun_prop) hm]
    unfold mechanismRisk
    apply lintegral_congr
    intro S
    rw [dpScalarAdditiveMeanMechanism_apply, translatedProbabilityMeasure_coe,
      lintegral_map (by fun_prop) (by fun_prop)]
    apply lintegral_congr
    intro z
    congr 2
    change center + dpScalarSampleMean f S + z - center = m S + z
    dsimp [m]
    ring
  rw [hR, additiveOutputProbabilityMeasure_realSecondMoment_eq_extended Q N
    (hQ2 ▸ ENNReal.ofReal_ne_top) hQ0, hQ2]


private theorem dpNoiseVariance_le_secondMoment (N : ProbabilityMeasure ℝ) :
    evariance id (N : Measure ℝ) ≤ probabilityMeasureRealSecondMoment N := by
  rw [evariance_def' measurable_id.aestronglyMeasurable, probabilityMeasureRealSecondMoment]
  simp_rw [id_eq, ← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _)]
  exact tsub_le_self

/-- Every actual additive release satisfying DP has local risk at least the
statistic objective. The proof only uses that the risk window contains the
reference point, and allows additive laws with infinite variance. -/
theorem gaussianDPAdditiveMean_objective_liminf
    (f : ℝ → ℝ) (hf : Measurable f) (hu : BddAbove (range f)) (hl : BddBelow (range f))
    (hmean : ∫ x, f x ∂gaussianReal 0 1 = 0) (center : ℝ) (N : ℕ → ProbabilityMeasure ℝ)
    (e d : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hd : ∀ n, 0 ≤ d n)
    (hγ : Tendsto (fun n => dpGamma (e n) (d n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (e n) (d n)) atTop atTop)
    {κ lam : ℝ} (hκ : Tendsto (fun n => dpKappa (e n) (d n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hlam0 : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (e n) (d n)) atTop (𝓝 lam))
    (hDP : ∀ᶠ n in atTop, IsApproxDP
      (dpScalarAdditiveMeanMechanism (n := n) (fun x => f (x - center))
        (hf.comp (by fun_prop)) center (N n)) (e n) (d n))
    (W : ℕ → Set ℝ) (hW : ∀ᶠ n in atTop, center ∈ W n) :
    ENNReal.ofReal (gaussianDPClipObjective lam (scalarProfileMoment κ) f) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (e n) (d n))⁻¹) *
        ⨆ (θ : ℝ) (_ : θ ∈ W n), mechanismRisk
          (dpScalarAdditiveMeanMechanism (fun x => f (x - center))
            (hf.comp (by fun_prop)) center (N n)) (iidLaw (gaussianReal θ 1) n)
          (fun z => ENNReal.ofReal ((z - θ) ^ 2))) atTop := by
  let g : ℝ → ℝ := fun x => f (x - center)
  have hg : Measurable g := hf.comp (by fun_prop)
  have hrange : range g = range f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x - center, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x + center, by simp [g]⟩
  have hnp := dpScalarAdditiveNoise_oscillation_liminf g hg (hrange ▸ hu) (hrange ▸ hl)
    center N e d he hd hγ hτ hκ hκ0 hκ1 hDP
  have hos : scalarOscillation g = scalarOscillation f := by simp only [scalarOscillation, hrange]
  rw [hos] at hnp
  let A := ∫ x, f x ^ 2 ∂gaussianReal 0 1
  let B := scalarOscillation f ^ 2 * scalarProfileMoment κ
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  have hB0 : 0 ≤ B := mul_nonneg (sq_nonneg _) (scalarProfileMoment_pos hκ0 hκ1).le
  have hgm : MeasurePreserving (fun x : ℝ => x - center) (gaussianReal center 1) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_sub_const, sub_self]
  have hf2 : MemLp f 2 (gaussianReal 0 1) := by
    apply MemLp.of_bound hf.aestronglyMeasurable
      (max |sInf (range f)| |sSup (range f)|)
    refine ae_of_all _ fun x => ?_
    have h₁ := csInf_le hl (mem_range_self x)
    have h₂ := le_csSup hu (mem_range_self x)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (sInf (range f)), le_max_left |sInf (range f)| |sSup (range f)|],
      h₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hg2 : MemLp g 2 (gaussianReal center 1) := hf2.comp_measurePreserving hgm
  have hg0 : ∫ x, g x ∂gaussianReal center 1 = 0 := by
    rw [← hmean, ← hgm.map_eq, integral_map hgm.measurable.aemeasurable hf.aestronglyMeasurable]
  have hgA : (∫ x, g x ^ 2 ∂gaussianReal center 1) = A := by
    unfold A
    rw [← hgm.map_eq, integral_map hgm.measurable.aemeasurable
      (hf.pow_const 2).aestronglyMeasurable]
  let α : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (dpSamplingShare n (e n) (d n) * A)
  let β : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal
    ((dpSigmaSq n (e n) (d n))⁻¹ / (dpTau n (e n) (d n)) ^ 2)
  let Q : ℕ → ℝ≥0∞ := fun n => probabilityMeasureRealSecondMoment
    (dpCenteredNoise (dpTau n (e n) (d n)) (N n))
  have hγevent := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop e d he hd hτ
  have hα : Tendsto α atTop (𝓝 (ENNReal.ofReal (lam / (1 + lam) * A))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((dpSamplingShare_tendsto_of_lambda e d he hd hγevent hlam).mul_const A)
  have hβ : Tendsto β atTop (𝓝 (ENNReal.ofReal (1 / (1 + lam)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (dpNoiseWeight_tendsto_of_lambda e d he hd hγevent hlam)
  have ht : (fun n => α n + β n * Q n) ≤ᶠ[atTop]
      (fun n => ENNReal.ofReal ((dpSigmaSq n (e n) (d n))⁻¹) *
        ⨆ (θ : ℝ) (_ : θ ∈ W n), mechanismRisk
          (dpScalarAdditiveMeanMechanism g hg center (N n)) (iidLaw (gaussianReal θ 1) n)
          (fun z => ENNReal.ofReal ((z - θ) ^ 2))) := by
    filter_upwards [hW, hγevent, eventually_gt_atTop (0 : ℕ)] with n hn hnγ hn0
    have htau : dpTau n (e n) (d n) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (ne_of_gt hn0)) hnγ
    have hscale0 : 0 ≤ (dpSigmaSq n (e n) (d n))⁻¹ := by unfold dpSigmaSq; positivity
    have hcenter := dpScalarAdditiveMeanMechanism_centerRisk (gaussianReal center 1) hg hg2 hg0
      hn0 center (N n)
    rw [hgA] at hcenter
    refine le_trans ?_ (mul_le_mul' le_rfl (le_iSup_of_le center (le_iSup_of_le hn le_rfl)))
    rw [hcenter, mul_add, ← ENNReal.ofReal_mul hscale0]
    have ha : α n = ENNReal.ofReal ((dpSigmaSq n (e n) (d n))⁻¹ * (A / n)) := by
      unfold α dpSamplingShare
      congr 1
      ring
    rw [ha]
    apply add_le_add_right
    unfold Q β
    rw [dpCenteredNoise_secondMoment, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg hscale0 (sq_nonneg _))]
    have hw : ((dpSigmaSq n (e n) (d n))⁻¹ / (dpTau n (e n) (d n)) ^ 2) *
        (dpTau n (e n) (d n)) ^ 2 = (dpSigmaSq n (e n) (d n))⁻¹ := by
      field_simp
    rw [hw]
    exact mul_le_mul_right (dpNoiseVariance_le_secondMoment (N n)) _
  have hnoise : ENNReal.ofReal (B / (1 + lam)) ≤ liminf (fun n => β n * Q n) atTop := by
    have hmul := ENNReal.le_liminf_mul (u := β) (v := Q) (f := atTop)
    rw [hβ.liminf_eq] at hmul
    refine le_trans ?_ hmul
    rw [show B / (1 + lam) = 1 / (1 + lam) * B by ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (1 + lam))]
    exact mul_le_mul_right hnp _
  let a₀ := ENNReal.ofReal (lam / (1 + lam) * A)
  have hall : a₀ + liminf (fun n => β n * Q n) atTop ≤
      liminf (fun n => α n + β n * Q n) atTop := by
    apply ENNReal.le_of_forall_pos_le_add
    intro r hr _
    have hlt : a₀ < a₀ + (r : ENNReal) :=
      ENNReal.lt_add_right ENNReal.ofReal_ne_top (ne_of_gt (ENNReal.coe_pos.mpr hr))
    have hev := (hα.add (tendsto_const_nhds (x := (r : ENNReal)))).eventually (Ioi_mem_nhds hlt)
    rw [add_comm a₀,
      ← liminf_add_const atTop (fun n => β n * Q n) a₀ (by isBoundedDefault) (by isBoundedDefault),
      ← liminf_add_const atTop (fun n => α n + β n * Q n) (r : ENNReal)
        (by isBoundedDefault) (by isBoundedDefault)]
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hev] with n hn
    change a₀ < α n + (r : ENNReal) at hn
    exact (add_le_add_right hn.le _).trans_eq (by ac_rfl)
  have hreal : gaussianDPClipObjective lam (scalarProfileMoment κ) f =
      lam / (1 + lam) * A + B / (1 + lam) := by
    unfold gaussianDPClipObjective A B
    ring
  rw [hreal, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ((add_le_add_right hnoise _).trans hall).trans (liminf_le_liminf ht
    (by isBoundedDefault) (by isBoundedDefault))

/-- Proposition 5.5, converse for every fixed calibrated statistic and every
independent additive law satisfying the original privacy budgets. -/
theorem gaussianDPClipping_risk_liminf
    (f : ℝ → ℝ) (hf : Measurable f) (hu : BddAbove (range f)) (hl : BddBelow (range f))
    (hmean : ∫ x, f x ∂gaussianReal 0 1 = 0)
    (hcal : ∫ x, x * f x ∂gaussianReal 0 1 = 1)
    (center : ℝ) (N : ℕ → ProbabilityMeasure ℝ)
    (e d : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hd : ∀ n, 0 ≤ d n)
    (hγ : Tendsto (fun n => dpGamma (e n) (d n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (e n) (d n)) atTop atTop)
    {κ lam c : ℝ} (hκ : Tendsto (fun n => dpKappa (e n) (d n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hlam0 : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (e n) (d n)) atTop (𝓝 lam))
    (hc : IsGaussianDPClipThreshold lam (scalarProfileMoment κ) c)
    (hDP : ∀ᶠ n in atTop, IsApproxDP
      (dpScalarAdditiveMeanMechanism (n := n) (fun x => f (x - center))
        (hf.comp (by fun_prop)) center (N n)) (e n) (d n))
    (W : ℕ → Set ℝ) (hW : ∀ᶠ n in atTop, center ∈ W n) :
    ENNReal.ofReal (lam / ((1 + lam) * gaussianDPClipMass c)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (e n) (d n))⁻¹) *
        ⨆ (θ : ℝ) (_ : θ ∈ W n), mechanismRisk
          (dpScalarAdditiveMeanMechanism (fun x => f (x - center))
            (hf.comp (by fun_prop)) center (N n)) (iidLaw (gaussianReal θ 1) n)
          (fun z => ENNReal.ofReal ((z - θ) ^ 2))) atTop :=
  (ENNReal.ofReal_le_ofReal (gaussianDPClipObjective_lower hlam0
    (scalarProfileMoment_pos hκ0 hκ1) hc hf hu hl hcal)).trans
    (gaussianDPAdditiveMean_objective_liminf f hf hu hl hmean center N
      e d he hd hγ hτ hκ hκ0 hκ1 hlam0 hlam hDP W hW)

end FormalDP
