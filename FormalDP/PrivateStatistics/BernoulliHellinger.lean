import FormalDP.PrivateStatistics.FederatedTransport
import FormalDP.PrivateStatistics.BernoulliFisherUpper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrating output Fisher information along the Bernoulli experiment. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace FormalDP
namespace PublicTranscript

variable {Y : Type*} [MeasurableSpace Y] {n : ℕ}

private theorem interval_integral_sq_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) :
    (∫ u in Ioc a b, f u) ^ 2 ≤ (b - a) * ∫ u in Ioc a b, f u ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure ν := by
    constructor
    simp [ν, Real.volume_Ioc]
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ν := memLp_const _
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := ν) Real.HolderConjugate.two_two
    (by rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]; exact hf)
    (by rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]; exact h1)
  norm_num [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] at h
  have hvol : ν.real univ = b - a := by
    rw [measureReal_def]
    simp [ν, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hnorm := norm_integral_le_integral_norm (μ := ν) f
  rw [Real.norm_eq_abs] at hnorm
  have hf2 : 0 ≤ ∫ u, f u ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hh : |∫ u, f u ∂ν| ≤ Real.sqrt (∫ u, f u ^ 2 ∂ν) * Real.sqrt (b - a) := by
    apply hnorm.trans
    simpa only [Real.norm_eq_abs, integral_const, smul_eq_mul, mul_one, hvol] using h
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hh
  rw [sq_abs, mul_pow, Real.sq_sqrt hf2, Real.sq_sqrt (sub_nonneg.mpr hab),
    mul_comm] at hs
  exact hs

private theorem count_mass_lower {η u : ℝ} (hη : 0 < η) (hu : η ≤ u)
    (hu' : η ≤ 1 - u) (k : Fin (n + 1)) : η ^ n ≤ bernoulliCountMass n u k := by
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hc : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos hk
  calc
    η ^ n = η ^ k.val * η ^ (n - k.val) := by rw [← pow_add, Nat.add_sub_of_le hk]
    _ ≤ u ^ k.val * (1 - u) ^ (n - k.val) :=
      mul_le_mul (pow_le_pow_left₀ hη.le hu _) (pow_le_pow_left₀ hη.le hu' _)
        (pow_nonneg hη.le _) (pow_nonneg (hη.le.trans hu) _)
    _ ≤ bernoulliCountMass n u k := by
      unfold bernoulliCountMass
      nlinarith [mul_le_mul_of_nonneg_right hc
        (mul_nonneg (pow_nonneg (hη.le.trans hu) k.val) (pow_nonneg (hη.le.trans hu') (n - k.val)))]

private theorem count_score_abs_le {η u : ℝ} (hη : 0 < η) (hu : η ≤ u)
    (hu' : η ≤ 1 - u) (k : Fin (n + 1)) :
    |((k.val : ℝ) - n * u) / (u * (1 - u))| ≤ (n : ℝ) / η ^ 2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hk : (k.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ k.isLt)
  have hD : η ^ 2 ≤ u * (1 - u) := by
    rw [pow_two]
    exact mul_le_mul hu hu' hη.le (hη.le.trans hu)
  rw [abs_div, abs_of_nonneg ((sq_nonneg η).trans hD)]
  apply le_trans (div_le_div_of_nonneg_right ?_ ((sq_nonneg η).trans hD))
    (div_le_div_of_nonneg_left hn (by positivity) hD)
  apply abs_le.mpr
  have hu1 : u ≤ 1 := by linarith
  have hu0 : 0 ≤ u := hη.le.trans hu
  constructor
  · have := mul_le_mul_of_nonneg_left hu1 hn
    linarith [Nat.cast_nonneg (α := ℝ) k.val]
  · linarith [mul_nonneg hn hu0]

private theorem measurable_count_density_pair (K : Kernel (Fin (n + 1)) Y) :
    Measurable (fun z : ℝ × Y => bernoulliCountMixtureDensity K z.1 z.2) := by
  unfold bernoulliCountMixtureDensity bernoulliCountMass
  exact Finset.measurable_fun_sum _ (fun k _ =>
    ((measurable_const.mul (measurable_fst.pow_const k.val)).mul
      ((measurable_const.sub measurable_fst).pow_const (n - k.val))).mul
      ((measurable_bernoulliCountOutputDensity K k).comp measurable_snd))

private theorem measurable_count_derivative_pair (K : Kernel (Fin (n + 1)) Y) :
    Measurable (fun z : ℝ × Y => bernoulliCountMixtureDerivative K z.1 z.2) := by
  unfold bernoulliCountMixtureDerivative bernoulliCountMass
  exact Finset.measurable_fun_sum _ (fun k _ =>
    ((((measurable_const.mul (measurable_fst.pow_const k.val)).mul
      ((measurable_const.sub measurable_fst).pow_const (n - k.val))).mul
      ((measurable_const.sub (measurable_const.mul measurable_fst)).div
        (measurable_fst.mul (measurable_const.sub measurable_fst)))).mul
      ((measurable_bernoulliCountOutputDensity K k).comp measurable_snd)))

private theorem countMixtureDensity_ge (K : Kernel (Fin (n + 1)) Y)
    {u η : ℝ} (hη : 0 < η) (hu : η ≤ u) (hu' : η ≤ 1 - u) (y : Y) :
    η ^ n * (∑ k : Fin (n + 1), bernoulliCountOutputDensity K k y) ≤
      bernoulliCountMixtureDensity K u y := by
  unfold bernoulliCountMixtureDensity
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (count_mass_lower hη hu hu' k) (bernoulliCountOutputDensity_nonneg K k y)

private theorem countFisherDensity_bound (K : Kernel (Fin (n + 1)) Y)
    {u η : ℝ} (hη : 0 < η) (hu : η ≤ u) (hu' : η ≤ 1 - u) (y : Y) :
    ‖(bernoulliCountMixtureDerivative K u y)^2 / bernoulliCountMixtureDensity K u y‖ ≤
      (((n : ℝ) / η^2)^2 / η^n) * (∑ k : Fin (n + 1), bernoulliCountOutputDensity K k y) := by
  let g := bernoulliCountMixtureDensity K
  let d := bernoulliCountMixtureDerivative K
  let r (z : Y) := ∑ k : Fin (n + 1), bernoulliCountOutputDensity K k z
  have hglo : η ^ n * r y ≤ g u y := countMixtureDensity_ge K hη hu hu' y
  have hr0 : 0 ≤ r y :=
    Finset.sum_nonneg (fun k _ => bernoulliCountOutputDensity_nonneg K k y)
  have hg0 : 0 ≤ g u y := (mul_nonneg (pow_nonneg hη.le _) hr0).trans hglo
  have hd : |d u y| ≤ ((n : ℝ) / η^2) * r y := by
    have hu0 := hη.trans_le hu
    have hu1 : u < 1 := by linarith [hu']
    unfold d bernoulliCountMixtureDerivative r
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k _
    have hw := bernoulliCountMass_nonneg n hu0.le hu1.le k
    have hw1 : bernoulliCountMass n u k ≤ 1 := by
      rw [← bernoulliCountMass_sum n u]
      exact Finset.single_le_sum (f := fun i : Fin (n+1) => bernoulliCountMass n u i)
        (fun i _ => bernoulliCountMass_nonneg n hu0.le hu1.le i)
        (Finset.mem_univ k)
    rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg (bernoulliCountOutputDensity_nonneg K k y)]
    apply mul_le_mul_of_nonneg_right _ (bernoulliCountOutputDensity_nonneg K k y)
    exact (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)).trans_eq (one_mul _)
      |>.trans (count_score_abs_le hη hu hu' k)
  change ‖d u y ^ 2 / g u y‖ ≤ (((n : ℝ) / η^2)^2 / η^n) * r y
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hg0)]
  by_cases hyr : r y = 0
  · have hdz : d u y = 0 := by
      have h := hd
      rw [hyr, mul_zero] at h
      exact abs_nonpos_iff.mp h
    simp [hdz, hyr]
  · have hry : 0 < r y := lt_of_le_of_ne hr0 (Ne.symm hyr)
    have hpow := pow_pos hη n
    have hden : 0 < η^n * r y := mul_pos hpow hry
    have hsq : (d u y)^2 ≤ (((n : ℝ) / η^2) * r y)^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd
    calc
      _ ≤ (((n : ℝ) / η^2) * r y)^2 / (η^n * r y) :=
        (div_le_div_of_nonneg_right hsq (hg0)).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) hden hglo)
      _ = _ := by field_simp

set_option maxHeartbeats 500000 in
/-- On the interior probability range, the Fisher information of every
fixed count channel varies continuously with the Bernoulli parameter. -/
theorem continuousAt_bernoulliCountOutputFisher (K : Kernel (Fin (n + 1)) Y)
    [IsMarkovKernel K] {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ContinuousAt (bernoulliCountOutputFisher K) p := by
  let η := min p (1-p)/2
  have hη : 0 < η := half_pos (lt_min hp (sub_pos.mpr hp'))
  have h1 : η < p := (half_lt_self (lt_min hp (sub_pos.mpr hp'))).trans_le (min_le_left _ _)
  have h2 : η < 1-p := (half_lt_self (lt_min hp (sub_pos.mpr hp'))).trans_le (min_le_right _ _)
  have hNu : Ioo η (1-η) ∈ 𝓝 p := Ioo_mem_nhds h1 (by linarith)
  let r (y : Y) := ∑ k : Fin (n+1), bernoulliCountOutputDensity K k y
  let B (y : Y) := (((n : ℝ) / η^2)^2 / η^n) * r y
  let h (u : ℝ) (y : Y) := (bernoulliCountMixtureDerivative K u y)^2 /
    bernoulliCountMixtureDensity K u y
  have hM (u : ℝ) : Measurable (h u) := by
    have hd : Measurable (bernoulliCountMixtureDerivative K u) :=
      Measurable.of_uncurry_left (f := bernoulliCountMixtureDerivative K) (measurable_count_derivative_pair K)
    have hg : Measurable (bernoulliCountMixtureDensity K u) :=
      Measurable.of_uncurry_left (f := bernoulliCountMixtureDensity K) (measurable_count_density_pair K)
    exact (hd.pow_const 2).div hg
  have hI : Integrable B (bernoulliCountOutputReference K) :=
    (integrable_finsetSum _ (fun k _ => integrable_bernoulliCountOutputDensity K k)).const_mul _
  refine continuousAt_of_dominated (bound := B)
    (Eventually.of_forall (fun u => (hM u).aestronglyMeasurable)) ?_ hI ?_
  · filter_upwards [hNu] with u hu
    exact ae_of_all _ (fun y => countFisherDensity_bound K hη
      (mem_Ioo.mp hu).1.le (by linarith only [(mem_Ioo.mp hu).2]) y)
  · exact ae_of_all _ fun y => by
      by_cases hy : r y = 0
      · have hf0 (k : Fin (n+1)) : bernoulliCountOutputDensity K k y = 0 := by
          have hh := Finset.single_le_sum (f := fun k : Fin (n+1) => bernoulliCountOutputDensity K k y)
            (fun j _ => bernoulliCountOutputDensity_nonneg K j y) (Finset.mem_univ k)
          change _ ≤ r y at hh
          rw [hy] at hh
          exact hh.antisymm (bernoulliCountOutputDensity_nonneg K k y)
        simpa only [h, bernoulliCountMixtureDerivative, hf0, mul_zero, Finset.sum_const_zero,
          zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_div] using
          (continuousAt_const (y := (0:ℝ)) (x := p))
      · have hr : 0 < r y := lt_of_le_of_ne
          (Finset.sum_nonneg (fun k _ => bernoulliCountOutputDensity_nonneg K k y)) (Ne.symm hy)
        have hpos := (mul_pos (pow_pos hη n) hr).trans_le (countMixtureDensity_ge K hη h1.le h2.le y)
        have hmass (k : Fin (n+1)) : Continuous (fun u => bernoulliCountMass n u k) := by
          unfold bernoulliCountMass
          fun_prop
        let D (u : ℝ) := ∑ k : Fin (n+1), bernoulliCountMass n u k *
          ((k.val:ℝ)-n*u) * bernoulliCountOutputDensity K k y
        have hD : Continuous D := by
          apply continuous_finsetSum
          intro k _
          exact ((hmass k).fun_mul (by fun_prop)).fun_mul continuous_const
        have hrepr : (fun u => bernoulliCountMixtureDerivative K u y) =
            (fun u : ℝ => D u / (u*(1-u))) := by
          funext u
          unfold bernoulliCountMixtureDerivative D
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro k _
          ring
        have hd : ContinuousAt (fun u => bernoulliCountMixtureDerivative K u y) p := by
          rw [hrepr]
          exact hD.continuousAt.div₀ (by fun_prop) (mul_pos hp (sub_pos.mpr hp')).ne'
        exact (hd.fun_pow 2).div₀ (hasDerivAt_bernoulliCountMixtureDensity K hp hp' y).continuousAt hpos.ne'

set_option maxHeartbeats 1000000 in
/-- A uniform Fisher bound on the segment controls the squared Hellinger
distance between the actual endpoint laws, with factor one quarter. -/
theorem hellingerSq_le_countOutputFisher_segment (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    (p q : Icc (0 : ℝ) 1) {η B : ℝ} (hη : 0 < η)
    (hp : η ≤ p.val) (hq : q.val ≤ 1 - η) (hpq : p.val ≤ q.val)
    (hB : ∀ u ∈ Icc p.val q.val, bernoulliCountOutputFisher K u ≤ B) :
    2 - 2 * transcriptAffinity (bernoulliCountOutputReference K)
      (((bernoulliSampleLaw n p).map bernoulliPositiveCount).bind K)
      (((bernoulliSampleLaw n q).map bernoulliPositiveCount).bind K) ≤
      (q.val - p.val) ^ 2 * B / 4 := by
  let μ := bernoulliCountOutputReference K
  let ν : Measure ℝ := volume.restrict (Ioc p.val q.val)
  letI : IsFiniteMeasure ν := by
    constructor
    simp [ν, Real.volume_Ioc]
  let g := bernoulliCountMixtureDensity K
  let d := bernoulliCountMixtureDerivative K
  let a (u : ℝ) (y : Y) := d u y / (2 * Real.sqrt (g u y))
  let h (u : ℝ) (y : Y) := (d u y) ^ 2 / g u y
  have hν : ν.real univ = q.val - p.val := by
    rw [measureReal_def]
    simp [ν, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hpq)]
  have hseg {u : ℝ} (hu : u ∈ Icc p.val q.val) :
      η ≤ u ∧ η ≤ 1 - u := ⟨hp.trans hu.1, by linarith [hu.2]⟩
  let r (y : Y) := ∑ k : Fin (n + 1), bernoulliCountOutputDensity K k y
  have hr0 (y : Y) : 0 ≤ r y :=
    Finset.sum_nonneg (fun k _ => bernoulliCountOutputDensity_nonneg K k y)
  have hrInt : Integrable r μ :=
    integrable_finsetSum _ (fun k _ => integrable_bernoulliCountOutputDensity K k)
  have hglo (u : ℝ) (hu : u ∈ Icc p.val q.val) (y : Y) : η ^ n * r y ≤ g u y :=
    countMixtureDensity_ge K hη (hseg hu).1 (hseg hu).2 y
  have hg0 (u : ℝ) (hu : u ∈ Icc p.val q.val) (y : Y) : 0 ≤ g u y :=
    (mul_nonneg (pow_nonneg hη.le _) (hr0 y)).trans (hglo u hu y)
  have hbound (u : ℝ) (hu : u ∈ Icc p.val q.val) (y : Y) :
      ‖h u y‖ ≤ (((n : ℝ) / η^2)^2 / η^n) * r y :=
    countFisherDensity_bound K hη (hseg hu).1 (hseg hu).2 y
  have hsq (u : ℝ) (hu : u ∈ Icc p.val q.val) (y : Y) : a u y ^ 2 = h u y / 4 := by
    unfold a h
    rw [div_pow, mul_pow, Real.sq_sqrt (hg0 u hu y), div_div, mul_comm (g u y) 4]
    norm_num
  have hm : Measurable (Function.uncurry h) :=
    ((measurable_count_derivative_pair K).pow_const 2).div (measurable_count_density_pair K)
  have hInt : Integrable (Function.uncurry h) (ν.prod μ) := by
    apply ((integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ)) ν).mul_prod
      (hrInt.const_mul (((n : ℝ) / η^2)^2 / η^n))).mono' hm.aestronglyMeasurable
    have hev : ∀ᵐ u ∂ν, u ∈ Ioc p.val q.val := ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae hev] with z hz
    change ‖h z.1 z.2‖ ≤ 1 * ((((n : ℝ) / η^2)^2 / η^n) * r z.2)
    rw [one_mul]
    exact hbound z.1 ⟨hz.1.le, hz.2⟩ z.2
  have hpoint (y : Y) :
      (Real.sqrt (g q.val y) - Real.sqrt (g p.val y)) ^ 2 ≤
        (q.val - p.val) * ∫ u, h u y / 4 ∂ν := by
    have hderiv (u : ℝ) (hu : u ∈ Icc p.val q.val) :
        HasDerivAt (fun v => Real.sqrt (g v y)) (a u y) u := by
      by_cases hy : r y = 0
      · have hz (k : Fin (n + 1)) : bernoulliCountOutputDensity K k y = 0 := by
          have hk := Finset.single_le_sum (f := fun k => bernoulliCountOutputDensity K k y)
            (fun i _ => bernoulliCountOutputDensity_nonneg K i y) (Finset.mem_univ k)
          exact le_antisymm (hk.trans_eq hy) (bernoulliCountOutputDensity_nonneg K k y)
        simpa [a, g, d, bernoulliCountMixtureDensity, bernoulliCountMixtureDerivative, hz] using
          hasDerivAt_const u (0 : ℝ)
      · have hry := lt_of_le_of_ne (hr0 y) (Ne.symm hy)
        have hgpos := (mul_pos (pow_pos hη n) hry).trans_le (hglo u hu y)
        have hu0 := hη.trans_le (hseg hu).1
        have hu1 : u < 1 := by linarith [(hseg hu).2]
        exact (hasDerivAt_bernoulliCountMixtureDensity K hu0 hu1 y).sqrt hgpos.ne'
    have hc : ContinuousOn (fun u => a u y) (Icc p.val q.val) := by
      by_cases hy : r y = 0
      · have hz (k : Fin (n + 1)) : bernoulliCountOutputDensity K k y = 0 := by
          have hk := Finset.single_le_sum (f := fun k => bernoulliCountOutputDensity K k y)
            (fun i _ => bernoulliCountOutputDensity_nonneg K i y) (Finset.mem_univ k)
          exact le_antisymm (hk.trans_eq hy) (bernoulliCountOutputDensity_nonneg K k y)
        simpa [a, g, d, bernoulliCountMixtureDensity, bernoulliCountMixtureDerivative, hz] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc p.val q.val))
      · have hry := lt_of_le_of_ne (hr0 y) (Ne.symm hy)
        have hgpos (u : ℝ) (hu : u ∈ Icc p.val q.val) :=
          (mul_pos (pow_pos hη n) hry).trans_le (hglo u hu y)
        unfold a
        apply ContinuousOn.div₀
        · unfold d bernoulliCountMixtureDerivative bernoulliCountMass
          apply continuousOn_finsetSum
          intro k _
          have hcoef : Continuous (fun u : ℝ => (n.choose k : ℝ) * u^k.val * (1-u)^(n-k.val)) := by
            fun_prop
          refine ((hcoef.continuousOn.fun_mul ((by fun_prop : Continuous (fun u : ℝ => (k.val : ℝ) - n*u)).continuousOn.div₀
            (by fun_prop : Continuous (fun u : ℝ => u*(1-u))).continuousOn ?_))).fun_mul continuousOn_const
          intro u hu
          exact (mul_pos (hη.trans_le (hseg hu).1) (hη.trans_le (hseg hu).2)).ne'
        · refine continuousOn_const.fun_mul (Real.continuous_sqrt.comp_continuousOn
            (fun u hu => ?_))
          exact (hasDerivAt_bernoulliCountMixtureDensity K (hη.trans_le (hseg hu).1)
            (by linarith [(hseg hu).2]) y).continuousAt.continuousWithinAt
        · intro u hu
          exact (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hgpos u hu))).ne'
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hpq] using hderiv)
      ((by simpa only [uIcc_of_le hpq] using hc :
        ContinuousOn (fun u => a u y) (uIcc p.val q.val)).intervalIntegrable)
    rw [intervalIntegral.integral_of_le hpq] at hFTC
    have hMem : MemLp (fun u => a u y) 2 ν := by
      have hmeas : Measurable (fun u => a u y) := by
        have hd : Measurable (fun u => d u y) :=
          Measurable.of_uncurry_right (f := bernoulliCountMixtureDerivative K) (measurable_count_derivative_pair K)
        have hg : Measurable (fun u => g u y) :=
          Measurable.of_uncurry_right (f := bernoulliCountMixtureDensity K) (measurable_count_density_pair K)
        exact hd.div ((measurable_const (a := (2 : ℝ))).fun_mul hg.sqrt)
      apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
      have hi := (by simpa only [uIcc_of_le hpq] using hc.fun_pow 2 :
        ContinuousOn (fun u => a u y ^ 2) (uIcc p.val q.val)).intervalIntegrable (μ := volume)
      simpa only [ν, uIoc_of_le hpq, IntegrableOn] using hi.1
    rw [← hFTC]
    refine (interval_integral_sq_le hpq hMem).trans_eq ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc p.val q.val) measurableSet_Ioc] with u hu
    exact hsq u ⟨hu.1.le, hu.2⟩ y
  let P := ((bernoulliSampleLaw n p).map bernoulliPositiveCount).bind K
  let Q := ((bernoulliSampleLaw n q).map bernoulliPositiveCount).bind K
  have hP : P = μ.withDensity (fun y => ENNReal.ofReal (g p.val y)) :=
    bernoulliCountOutputLaw_withDensity K p
  have hQ : Q = μ.withDensity (fun y => ENNReal.ofReal (g q.val y)) :=
    bernoulliCountOutputLaw_withDensity K q
  letI : IsProbabilityMeasure ((bernoulliSampleLaw n p).map bernoulliPositiveCount) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ((bernoulliSampleLaw n q).map bernoulliPositiveCount) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure P := by unfold P; infer_instance
  letI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hpac : P ≪ μ := by rw [hP]; exact withDensity_absolutelyContinuous μ _
  have hqac : Q ≪ μ := by rw [hQ]; exact withDensity_absolutelyContinuous μ _
  have hRN (z : Icc (0 : ℝ) 1) (hz : z.val ∈ Icc p.val q.val) :
      (fun y => ((((bernoulliSampleLaw n z).map bernoulliPositiveCount).bind K).rnDeriv μ y).toReal)
        =ᵐ[μ] g z.val := by
    rw [bernoulliCountOutputLaw_withDensity K z]
    filter_upwards [Measure.rnDeriv_withDensity μ (measurable_bernoulliCountMixtureDensity K z).ennreal_ofReal]
      with y hy
    rw [hy, ENNReal.toReal_ofReal (hg0 _ hz y)]
  have hrootInt (u : ℝ) (hu : u ∈ Icc p.val q.val) :
      MemLp (fun y => Real.sqrt (g u y)) 2 μ := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.measurable.comp
      (measurable_bernoulliCountMixtureDensity K u)).aestronglyMeasurable).mpr ?_
    have hi : Integrable (g u) μ := integrable_finsetSum _
      (fun k _ => (integrable_bernoulliCountOutputDensity K k).const_mul _)
    exact hi.congr (ae_of_all _ fun y => (Real.sq_sqrt (hg0 _ hu y)).symm)
  change 2 - 2 * transcriptAffinity μ P Q ≤ _
  rw [hellingerSq_density hpac hqac]
  have heq :
      (∫ y, (Real.sqrt ((P.rnDeriv μ y).toReal) - Real.sqrt ((Q.rnDeriv μ y).toReal))^2 ∂μ) =
      ∫ y, (Real.sqrt (g q.val y) - Real.sqrt (g p.val y))^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hRN p ⟨le_rfl, hpq⟩, hRN q ⟨hpq, le_rfl⟩] with y hy hy'
    rw [hy, hy']
    ring
  rw [heq]
  have hli : Integrable (fun y => (Real.sqrt (g q.val y) - Real.sqrt (g p.val y)) ^ 2) μ :=
    ((hrootInt _ ⟨hpq, le_rfl⟩).sub (hrootInt _ ⟨le_rfl, hpq⟩)).integrable_sq
  have hin : Integrable (fun y => ∫ u, h u y / 4 ∂ν) μ :=
    (hInt.div_const 4).integral_prod_right
  calc
    _ ≤ ∫ y, (q.val - p.val) * (∫ u, h u y / 4 ∂ν) ∂μ :=
      integral_mono hli (hin.const_mul _) hpoint
    _ = (q.val - p.val) * (∫ u, (∫ y, h u y ∂μ) / 4 ∂ν) := by
      rw [integral_const_mul]
      congr 1
      rw [← integral_integral_swap (hInt.div_const 4)]
      simp_rw [integral_div]
    _ ≤ (q.val - p.val) ^ 2 * B / 4 := by
      have hb : (∫ u, (∫ y, h u y ∂μ) / 4 ∂ν) ≤ (q.val - p.val) * (B / 4) := by
        rw [← hν, ← smul_eq_mul, ← integral_const]
        apply integral_mono_ae (hInt.integral_prod_left.div_const 4) (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc p.val q.val) measurableSet_Ioc]
          with u hu
        exact div_le_div_of_nonneg_right (hB u ⟨hu.1.le, hu.2⟩) (by norm_num)
      exact (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hpq)).trans_eq (by ring)

private theorem min_one_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (x + y) ≤ min 1 x + min 1 y := by
  by_cases h1 : x ≤ 1
  · by_cases h2 : y ≤ 1
    · rw [min_eq_right h1, min_eq_right h2]
      exact min_le_right _ _
    · rw [min_eq_right h1, min_eq_left (le_of_not_ge h2)]
      exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge h1)]
    exact (min_le_left _ _).trans (by have : 0 ≤ min 1 y := le_min zero_le_one hy; linarith)

set_option maxHeartbeats 500000 in
private theorem hellingerSq_le_bernoulli_mixed_of_le {μ : Measure Y} [IsFiniteMeasure μ]
    {ε δ η : ℝ} (M : Mechanism Bool Y n) (hn : 0 < n)
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (p q : Icc (0 : ℝ) 1) (hp : η ≤ p.val) (hq : q.val ≤ 1 - η) (hpq : p.val ≤ q.val)
    (hdom : ∀ S, M.kernel S ≪ μ) :
    let t := q.val - p.val
    let b := (n : ℝ) * min 1 ((n : ℝ) * (Real.exp ε - 1)^2)
    let ω := (n : ℝ) * min 1 (δ * Real.sqrt n)
    let a := (n : ℝ) * δ
    2 - 2 * transcriptAffinity μ
      ((bernoulliSampleLaw n p).bind M.kernel) ((bernoulliSampleLaw n q).bind M.kernel) ≤
      (128 / η^4) * (b * t^2 + min (ω * t^2) (a * t)) := by
  dsimp only
  let P := (bernoulliSampleLaw n p).bind M.kernel
  let Q := (bernoulliSampleLaw n q).bind M.kernel
  let K := bernoulliCountKernel M
  let F := bernoulliCountOutputReference K
  let C := 128 / η^4
  let t := q.val - p.val
  let v := Real.exp ε - 1
  let ρ := Real.sqrt (n : ℝ)
  let b := (n : ℝ) * min 1 ((n : ℝ) * v ^ 2)
  let ω := (n : ℝ) * min 1 (δ * ρ)
  let a := (n : ℝ) * δ
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : 1 ≤ ρ := by simpa [ρ] using Real.sqrt_le_sqrt hn1
  have hρ2 : ρ ^ 2 = n := Real.sq_sqrt hn0
  have ht0 : 0 ≤ t := sub_nonneg.mpr hpq
  have hC : 0 < C := by unfold C; positivity
  have hC16 : 16 ≤ C := by
    have hη4 : η ^ 4 ≤ 1 := by exact (pow_le_one₀ hη.le (by linarith))
    apply (le_div_iff₀ (pow_pos hη _)).mpr
    linarith
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hω0 : 0 ≤ ω := by unfold ω; positivity
  have ha0 : 0 ≤ a := mul_nonneg hn0 hδ
  have hdomP (u : Icc (0 : ℝ) 1) : (bernoulliSampleLaw n u).bind M.kernel ≪ μ := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hA0
    rw [Measure.bind_apply hA M.kernel.aemeasurable]
    simp_rw [show ∀ S, M.kernel S A = 0 from fun S => hdom S hA0, lintegral_zero]
  have hOut (u : Icc (0 : ℝ) 1) :
      ((bernoulliSampleLaw n u).map bernoulliPositiveCount).bind K =
        (bernoulliSampleLaw n u).bind M.kernel := bernoulliCountKernel_output M u
  have hdomF (u : Icc (0 : ℝ) 1) : (bernoulliSampleLaw n u).bind M.kernel ≪ F := by
    rw [← hOut u, bernoulliCountOutputLaw_withDensity K u]
    exact withDensity_absolutelyContinuous _ _
  letI : IsProbabilityMeasure P := by unfold P; infer_instance
  letI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have href : transcriptAffinity μ P Q = transcriptAffinity F P Q :=
    transcriptAffinity_reference_eq (hdomP p) (hdomP q) (hdomF p) (hdomF q)
  have hpath {B : ℝ} (hB : ∀ u ∈ Icc p.val q.val, bernoulliCountOutputFisher K u ≤ B) :
      2 - 2 * transcriptAffinity μ P Q ≤ t^2 * B / 4 := by
    rw [href, show P = _ from (hOut p).symm, show Q = _ from (hOut q).symm]
    exact hellingerSq_le_countOutputFisher_segment K p q hη hp hq hpq hB
  have hraw : 2 - 2 * transcriptAffinity μ P Q ≤ C * (n : ℝ) * t^2 := by
    have h := hpath (B := 4 * C * (n : ℝ)) (fun u hu => by
      have hu1 : η ≤ u := hp.trans hu.1
      have hu2 : η ≤ 1 - u := by linarith [hu.2]
      have hD : η^2 ≤ u * (1 - u) := by
        rw [pow_two]
        exact mul_le_mul hu1 hu2 hη.le (hη.le.trans hu1)
      have hcomp : (n : ℝ) / η^2 ≤ 4 * C * (n : ℝ) := by
        have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le (by linarith)
        have haux : (1 : ℝ) / η^2 ≤ 512 / η^4 := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hη2)]
        calc
          _ = ((1 : ℝ) / η^2) * (n : ℝ) := by ring
          _ ≤ (512 / η^4) * (n : ℝ) := mul_le_mul_of_nonneg_right haux hn0
          _ = _ := by unfold C; ring
      exact (bernoulliCountOutputFisher_le_raw K (hη.trans_le hu1)
        (by linarith)).trans ((div_le_div_of_nonneg_left hn0 (by positivity) hD).trans hcomp))
    convert h using 1; ring
  have hpriv : 2 - 2 * transcriptAffinity μ P Q ≤ C * (b * t^2 + ω * t^2) := by
    have h := hpath (B := 4 * C * (b + ω)) (fun u hu => by
      have hu1 : η ≤ u := hp.trans hu.1
      have hu2 : u ≤ 1 - η := hu.2.trans hq
      have hv := bernoulliCountKernel_fisher_le M hn hη hu1 hu2 hM hε hδ
      have hfac : (512 / η^4) * (n : ℝ) * min 1 ((n : ℝ) * v^2 + δ * ρ) ≤
          4 * C * (b + ω) := by
        rw [show 4 * C * (b + ω) =
            (512 / η^4) * (n : ℝ) * (min 1 ((n : ℝ) * v^2) + min 1 (δ * ρ)) by
          unfold b ω C
          ring]
        exact mul_le_mul_of_nonneg_left
          (min_one_add_le ((n : ℝ) * v^2) (δ * ρ)
            (mul_nonneg hn0 (sq_nonneg _)) (mul_nonneg hδ hρ))
          (by positivity)
      exact hv.trans hfac)
    convert h using 1; ring
  change _ ≤ C * (b * t^2 + min (ω * t^2) (a * t))
  by_cases hsmall : ω * t^2 ≤ a * t
  · rw [min_eq_left hsmall]
    exact hpriv
  rw [min_eq_right (le_of_not_ge hsmall)]
  by_cases hb : 1 ≤ (n : ℝ) * v^2
  · have he : b = n := by unfold b; rw [min_eq_left hb, mul_one]
    rw [he]
    exact hraw.trans (by nlinarith [mul_nonneg hC.le (mul_nonneg ha0 ht0)])
  · have ht : 0 < t := by
      by_contra! ht'
      have he := le_antisymm ht' ht0
      simp [he] at hsmall
    have ha : 0 < a := by
      by_contra! ha'
      have he := le_antisymm ha' ha0
      have hδz : δ = 0 := (mul_eq_zero.mp he).resolve_left (by positivity)
      simp [a, ω, hδz] at hsmall
    have hω : ω ≤ a * ρ := by
      unfold ω a
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hn0
    have hρt : 1 ≤ ρ * t := by
      have h := (lt_of_not_ge hsmall).trans_le
        (mul_le_mul_of_nonneg_right hω (sq_nonneg t))
      have hmul : a * t < (a * t) * (ρ * t) := h.trans_eq (by ring)
      exact ((lt_mul_iff_one_lt_right (mul_pos ha ht)).mp hmul).le
    have hedits : 1 ≤ (n : ℝ) * |p.val - q.val| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub]
      change 1 ≤ (n : ℝ) * t
      rw [← hρ2, pow_two, mul_assoc]
      exact one_mul (1 : ℝ) ▸ mul_le_mul hρ1 hρt zero_le_one hρ
    have hT := hellingerSq_le_bernoulli_transport_of_expected_edits_ge_one M hM hε hδ p q hdom hedits
    rw [abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub] at hT
    have heb : b = (n : ℝ)^2 * v^2 := by
      unfold b
      rw [min_eq_right (le_of_not_ge hb)]
      ring
    rw [heb]
    change 2 - 2 * transcriptAffinity μ P Q ≤ _
    apply hT.trans
    have hn₁ := mul_le_mul_of_nonneg_right hC16 (mul_nonneg
      (mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg v)) (sq_nonneg t))
    have hn₂ := mul_le_mul_of_nonneg_right (show 6 ≤ C by linarith) (mul_nonneg ha0 ht0)
    dsimp [a] at hn₂
    nlinarith

/-- For a site of binary observations at an interior success
probability, the Fisher and coupling estimates give the smaller additive
privacy term, with the pure-budget weight saturated at the raw sample size. -/
theorem hellingerSq_le_bernoulli_mixed {μ : Measure Y} [IsFiniteMeasure μ]
    {ε δ η : ℝ} (M : Mechanism Bool Y n) (hn : 0 < n)
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (p q : Icc (0 : ℝ) 1) (hp : p.val ∈ Icc η (1 - η)) (hq : q.val ∈ Icc η (1 - η))
    (hdom : ∀ S, M.kernel S ≪ μ) :
    let t := |p.val - q.val|
    let b := (n : ℝ) * min 1 ((n : ℝ) * (Real.exp ε - 1)^2)
    let ω := (n : ℝ) * min 1 (δ * Real.sqrt n)
    let a := (n : ℝ) * δ
    2 - 2 * transcriptAffinity μ
      ((bernoulliSampleLaw n p).bind M.kernel) ((bernoulliSampleLaw n q).bind M.kernel) ≤
      (128 / η^4) * (b * t^2 + min (ω * t^2) (a * t)) := by
  dsimp only
  rcases le_total p.val q.val with hpq | hqp
  · rw [abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub]
    exact hellingerSq_le_bernoulli_mixed_of_le M hn hM hε hδ hη hη1 p q hp.1 hq.2 hpq hdom
  · rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
    have he : transcriptAffinity μ
        ((bernoulliSampleLaw n p).bind M.kernel) ((bernoulliSampleLaw n q).bind M.kernel) =
        transcriptAffinity μ
          ((bernoulliSampleLaw n q).bind M.kernel) ((bernoulliSampleLaw n p).bind M.kernel) := by
      unfold transcriptAffinity
      simp_rw [mul_comm]
    rw [he]
    exact hellingerSq_le_bernoulli_mixed_of_le M hn hM hε hδ hη hη1 q p hq.1 hp.2 hqp hdom

/-- The single-site bound with the canonical finite reference obtained by
summing the output laws over all fixed datasets. -/
theorem hellingerSq_le_bernoulli_mixed_canonical
    {ε δ η : ℝ} (M : Mechanism Bool Y n) (hn : 0 < n)
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (p q : Icc (0 : ℝ) 1) (hp : p.val ∈ Icc η (1 - η)) (hq : q.val ∈ Icc η (1 - η)) :
    let ν := ∑ S : Dataset Bool n, M.kernel S
    let t := |p.val - q.val|
    let b := (n : ℝ) * min 1 ((n : ℝ) * (Real.exp ε - 1)^2)
    let ω := (n : ℝ) * min 1 (δ * Real.sqrt n)
    let a := (n : ℝ) * δ
    2 - 2 * transcriptAffinity ν
      ((bernoulliSampleLaw n p).bind M.kernel) ((bernoulliSampleLaw n q).bind M.kernel) ≤
      (128 / η^4) * (b * t^2 + min (ω * t^2) (a * t)) := by
  classical
  refine hellingerSq_le_bernoulli_mixed M hn hM hε hδ hη hη1 p q hp hq fun S => ?_
  apply Measure.absolutelyContinuous_of_le
  exact Finset.single_le_sum (f := fun S => M.kernel S)
    (fun T _ => Measure.zero_le (M.kernel T)) (Finset.mem_univ S)

end PublicTranscript
end FormalDP
