import FormalDP.PrivateStatistics.FederatedTransport
import FormalDP.PrivateStatistics.FederatedMidpoint
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-! Hellinger separation by means and by independent reports. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace FormalDP.PublicTranscript

variable {Y : Type*} [MeasurableSpace Y]

/-- Squared Hellinger distance with the convention that its maximum is two. -/
def squaredHellinger (P Q : Measure Y) : ℝ :=
  2 - 2 * transcriptAffinity (P + Q) P Q

theorem squaredHellinger_eq {P Q μ : Measure Y} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    squaredHellinger P Q = 2 - 2 * transcriptAffinity μ P Q := by
  unfold squaredHellinger
  rw [transcriptAffinity_reference_eq (Measure.AbsolutelyContinuous.rfl.add_right _)
    (Measure.AbsolutelyContinuous.rfl.add_right' _) hP hQ]

theorem squaredHellinger_nonneg (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ squaredHellinger P Q := by
  unfold squaredHellinger
  rw [hellingerSq_density (Measure.AbsolutelyContinuous.rfl.add_right _)
    (Measure.AbsolutelyContinuous.rfl.add_right' _)]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem squaredHellinger_le_two (P Q : Measure Y) : squaredHellinger P Q ≤ 2 := by
  have h : 0 ≤ transcriptAffinity (P + Q) P Q := integral_nonneg (fun _ => Real.sqrt_nonneg _)
  unfold squaredHellinger
  linarith

theorem squaredHellinger_self (P : Measure Y) [IsProbabilityMeasure P] :
    squaredHellinger P P = 0 := by
  rw [squaredHellinger_eq Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl,
    hellingerSq_density Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl]
  simp

/-- Reading a measurable function of a report cannot increase its separation. -/
theorem squaredHellinger_map_le {A : Type*} [MeasurableSpace A] {f : Y → A}
    (hf : Measurable f) (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    squaredHellinger (P.map f) (Q.map f) ≤ squaredHellinger P Q := by
  rw [squaredHellinger, squaredHellinger, ← Measure.map_add _ _ hf]
  have h := transcriptAffinity_map_mono hf (Measure.AbsolutelyContinuous.rfl.add_right Q)
    (Measure.AbsolutelyContinuous.rfl.add_right' P)
  linarith

private theorem memLp_mul_root_rnDeriv {P μ : Measure Y} [IsFiniteMeasure μ]
    [IsFiniteMeasure P] (hP : P ≪ μ) {g : Y → ℝ} (hgm : Measurable g) (hg : MemLp g 2 P) :
    MemLp (fun x => g x * Real.sqrt (P.rnDeriv μ x).toReal) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (hgm.aestronglyMeasurable.mul
      (Real.continuous_sqrt.measurable.comp
        (Measure.measurable_rnDeriv P μ).ennreal_toReal).aestronglyMeasurable)).mpr
  change Integrable (fun x => (g x * Real.sqrt (P.rnDeriv μ x).toReal)^2) μ
  simpa only [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm] using
    (integrable_toReal_rnDeriv_mul_iff hP).mpr hg.integrable_sq

private theorem centered_second_moment {P : Measure Y} [IsProbabilityMeasure P]
    {f : Y → ℝ} (hf : MemLp f 2 P) (z : ℝ) :
    (∫ x, (f x - z)^2 ∂P) = variance f P + ((∫ x, f x ∂P) - z)^2 := by
  let g (x : Y) := f x - z
  have hg : MemLp g 2 P := hf.sub (memLp_const z)
  have hv := variance_eq_sub hg
  have hmean : (∫ x, g x ∂P) = (∫ x, f x ∂P) - z := by
    simp only [g]
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _)]
    simp
  rw [variance_sub_const hf.aestronglyMeasurable, hmean] at hv
  change (∫ x, g x ^ 2 ∂P) = _
  exact (eq_sub_iff_add_eq.mp hv).symm

/-- A pair with separated means and finite sampling variances must have
separated Hellinger output laws. -/
theorem meanGap_sq_le_squaredHellinger_variance {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Y → ℝ}
    (hf : Measurable f) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q) :
    let p := ∫ x, f x ∂P
    let q := ∫ x, f x ∂Q
    (p - q)^2 ≤ squaredHellinger P Q * (2 * variance f P + 2 * variance f Q + (p - q)^2) := by
  dsimp only
  let p := ∫ x, f x ∂P
  let q := ∫ x, f x ∂Q
  let z := (p + q) / 2
  let μ := P + Q
  let r (x : Y) := Real.sqrt (P.rnDeriv μ x).toReal
  let s (x : Y) := Real.sqrt (Q.rnDeriv μ x).toReal
  let u (x : Y) := r x - s x
  let v (x : Y) := (f x - z) * (r x + s x)
  have hP : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hQ : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' _
  have hR : Measurable r := Real.continuous_sqrt.measurable.comp
    (Measure.measurable_rnDeriv P μ).ennreal_toReal
  have hS : Measurable s := Real.continuous_sqrt.measurable.comp
    (Measure.measurable_rnDeriv Q μ).ennreal_toReal
  have hr (x : Y) : r x ^ 2 = (P.rnDeriv μ x).toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hs (x : Y) : s x ^ 2 = (Q.rnDeriv μ x).toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hrL : MemLp r 2 μ :=
    (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mpr
      (Measure.integrable_toReal_rnDeriv.congr (ae_of_all _ fun x => (hr x).symm))
  have hsL : MemLp s 2 μ :=
    (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).mpr
      (Measure.integrable_toReal_rnDeriv.congr (ae_of_all _ fun x => (hs x).symm))
  have hU : MemLp u 2 μ := hrL.sub hsL
  have hcentP : MemLp (fun x => f x - z) 2 P := hfP.sub (memLp_const _)
  have hcentQ : MemLp (fun x => f x - z) 2 Q := hfQ.sub (memLp_const _)
  have hV : MemLp v 2 μ := by
    simpa only [v, r, s, mul_add, ← Pi.add_def] using
      (memLp_mul_root_rnDeriv hP (hf.sub_const z) hcentP).add
        (memLp_mul_root_rnDeriv hQ (hf.sub_const z) hcentQ)
  have hd : (∫ x, u x ^ 2 ∂μ) = squaredHellinger P Q :=
    (hellingerSq_density hP hQ).symm
  have hav : (∫ x, u x * v x ∂μ) = p - q := by
    have he (x : Y) : u x * v x =
        (P.rnDeriv μ x).toReal * (f x - z) - (Q.rnDeriv μ x).toReal * (f x - z) := by
      rw [← hr x, ← hs x]
      dsimp [u, v]
      ring
    simp_rw [he]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hP).mpr
        (hcentP.integrable (by norm_num)))
      ((integrable_toReal_rnDeriv_mul_iff hQ).mpr (hcentQ.integrable (by norm_num))),
      integral_toReal_rnDeriv_mul hP, integral_toReal_rnDeriv_mul hQ,
      integral_sub (hfP.integrable (by norm_num)) (integrable_const _),
      integral_sub (hfQ.integrable (by norm_num)) (integrable_const _)]
    simp [p, q]
  have hcent (x : Y) : v x ^ 2 ≤
      2 * ((P.rnDeriv μ x).toReal * (f x - z)^2 + (Q.rnDeriv μ x).toReal * (f x - z)^2) := by
    rw [← hr x, ← hs x]
    dsimp [v]
    have h := mul_nonneg (sq_nonneg (r x - s x)) (sq_nonneg (f x - z))
    linarith only [show
      2 * (r x ^ 2 * (f x-z)^2 + s x ^ 2 * (f x-z)^2) -
        ((f x-z)*(r x+s x))^2 = (r x-s x)^2 * (f x-z)^2 by ring, h]
  have hright :
      (∫ x, v x ^ 2 ∂μ) ≤ 2 * variance f P + 2 * variance f Q + (p-q)^2 := by
    have hpI := (integrable_toReal_rnDeriv_mul_iff hP).mpr hcentP.integrable_sq
    have hqI := (integrable_toReal_rnDeriv_mul_iff hQ).mpr hcentQ.integrable_sq
    calc
      _ ≤ ∫ x, 2 * ((P.rnDeriv μ x).toReal * (f x-z)^2 +
          (Q.rnDeriv μ x).toReal * (f x-z)^2) ∂μ :=
        integral_mono hV.integrable_sq ((hpI.add hqI).const_mul 2) hcent
      _ = _ := by
        rw [integral_const_mul, integral_add hpI hqI,
          integral_toReal_rnDeriv_mul hP, integral_toReal_rnDeriv_mul hQ,
          centered_second_moment hfP z, centered_second_moment hfQ z]
        change 2 * (variance f P + (p-z)^2 + (variance f Q + (q-z)^2)) = _
        unfold z
        ring
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := u) (g := v)
    Real.HolderConjugate.two_two (by simpa using hU) (by simpa using hV)
  norm_num [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hcs
  have hlo := norm_integral_le_integral_norm (μ := μ) (f := fun x => u x * v x)
  simp_rw [Real.norm_eq_abs, abs_mul] at hlo
  rw [hav] at hlo
  have hbound := hlo.trans hcs
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hbound
  rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)), hd] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left hright (squaredHellinger_nonneg P Q))


private theorem pi_withDensity_product {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] (μ P : ∀ i, Measure (A i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (P i)]
    (hac : ∀ i, P i ≪ μ i) :
    (Measure.pi μ).withDensity (fun x => ∏ i, (P i).rnDeriv (μ i) (x i)) = Measure.pi P := by
  classical
  symm
  apply Measure.pi_eq
  intro E hE
  let f (i : ι) := (E i).indicator ((P i).rnDeriv (μ i))
  have hf (i : ι) : Measurable (f i) := (Measure.measurable_rnDeriv _ _).indicator (hE i)
  have hm : Measurable (fun x : ∀ i, A i => ∏ i, (P i).rnDeriv (μ i) (x i)) :=
    Finset.measurable_fun_prod _ (fun i _ => (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hE),
    ← lintegral_indicator (MeasurableSet.univ_pi hE)]
  have hind (x : ∀ i, A i) :
      (Set.univ.pi E).indicator (fun y => ∏ i, (P i).rnDeriv (μ i) (y i)) x =
        ∏ i, f i (x i) := by
    classical
    by_cases h : x ∈ Set.univ.pi E
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem ((mem_univ_pi.mp h) i) _).symm
    · rw [indicator_of_notMem h]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ E i := by simpa only [mem_univ_pi, not_forall] using h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [hind]
  calc
    _ = ∏ i, ∫⁻ (x : (j : ι) → A j), f i (x i) ∂(Measure.pi μ) :=
      lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi μ) Finset.univ
        (fun i x => f i (x i)) (iIndepFun_pi (X := f) (fun i => (hf i).aemeasurable))
        (fun i => (hf i).comp (measurable_pi_apply i))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← lintegral_map (hf i) (measurable_pi_apply i)]
      change (∫⁻ x, f i x ∂((Measure.pi μ).map (Function.eval i))) = _
      rw [Measure.pi_map_eval]
      simp only [measure_univ, Finset.prod_const_one, one_smul]
      change (∫⁻ x, (E i).indicator ((P i).rnDeriv (μ i)) x ∂(μ i)) = _
      rw [lintegral_indicator (hE i), ← withDensity_apply _ (hE i),
        Measure.withDensity_rnDeriv_eq _ _ (hac i)]

set_option maxHeartbeats 500000 in
/-- Affinities multiply for finite independent products, including
heterogeneous and nondiscrete output spaces. -/
theorem squaredHellinger_pi {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] (P Q : ∀ i, Measure (A i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    squaredHellinger (Measure.pi P) (Measure.pi Q) =
      2 - 2 * ∏ i, (1 - squaredHellinger (P i) (Q i) / 2) := by
  let μ (i : ι) := midpointMeasure (P i) (Q i)
  letI (i : ι) : IsProbabilityMeasure (μ i) := by dsimp [μ]; infer_instance
  have hP (i : ι) : P i ≪ μ i :=
    (Measure.AbsolutelyContinuous.rfl.add_right (Q i)).smul_right (by norm_num)
  have hQ (i : ι) : Q i ≪ μ i :=
    (Measure.AbsolutelyContinuous.rfl.add_right' (P i)).smul_right (by norm_num)
  have hpd := pi_withDensity_product μ P hP
  have hqd := pi_withDensity_product μ Q hQ
  have hπP : Measure.pi P ≪ Measure.pi μ := by
    rw [← hpd]
    exact withDensity_absolutelyContinuous _ _
  have hπQ : Measure.pi Q ≪ Measure.pi μ := by
    rw [← hqd]
    exact withDensity_absolutelyContinuous _ _
  have hsite (i : ι) : 1 - squaredHellinger (P i) (Q i) / 2 =
      transcriptAffinity (μ i) (P i) (Q i) := by
    rw [squaredHellinger_eq (hP i) (hQ i)]
    ring
  rw [squaredHellinger_eq hπP hπQ]
  simp_rw [hsite]
  congr 1
  congr 1
  unfold transcriptAffinity
  rw [← integral_fintype_prod_eq_prod]
  apply integral_congr_ae
  have hpm : Measurable (fun x : ∀ i, A i => ∏ i, (P i).rnDeriv (μ i) (x i)) :=
    Finset.measurable_fun_prod _ (fun i _ => (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i))
  have hqm : Measurable (fun x : ∀ i, A i => ∏ i, (Q i).rnDeriv (μ i) (x i)) :=
    Finset.measurable_fun_prod _ (fun i _ => (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i))
  have hp := Measure.rnDeriv_withDensity (Measure.pi μ) hpm
  have hq := Measure.rnDeriv_withDensity (Measure.pi μ) hqm
  rw [hpd] at hp
  rw [hqd] at hq
  filter_upwards [hp, hq] with x hx hy
  change _ = ∏ i, Real.sqrt (((P i).rnDeriv (μ i) (x i)).toReal *
    ((Q i).rnDeriv (μ i) (x i)).toReal)
  rw [hx, hy, ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
    Real.sqrt_prod _ (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]

/-- A lower bound on the achieved separation at each independent site
aggregates to a saturated lower bound on the full product experiment. -/
theorem min_one_sum_le_squaredHellinger_pi {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] (P Q : ∀ i, Measure (A i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hsite : ∀ i, c * min 1 (f i) ≤ squaredHellinger (P i) (Q i)) :
    c / 2 * min 1 (∑ i, f i) ≤ squaredHellinger (Measure.pi P) (Measure.pi Q) := by
  let h (i : ι) := squaredHellinger (P i) (Q i)
  have hh (i : ι) : 0 ≤ 1 - h i/2 := by
    unfold h
    linarith only [squaredHellinger_le_two (P i) (Q i)]
  have hprod : ∏ i, (1 - h i/2) ≤ Real.exp (-(∑ i, h i)/2) := by
    rw [show -(∑ i, h i)/2 = ∑ i, -(h i)/2 by
      simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib], Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => hh i) fun i _ => by
      linarith only [Real.add_one_le_exp (-(h i)/2)]
  have hmin : min 1 (∑ i, f i) ≤ ∑ i, min 1 (f i) := by
    classical
    by_cases hbig : ∃ i, 1 ≤ f i
    · obtain ⟨i, hi⟩ := hbig
      exact (min_le_left _ _).trans <| by
        have h := Finset.single_le_sum (fun j _ => le_min zero_le_one (hf j))
          (Finset.mem_univ i)
        exact (min_eq_left hi).ge.trans h
    · have hsmall (i : ι) : f i ≤ 1 := le_of_lt (lt_of_not_ge (fun hi => hbig ⟨i, hi⟩))
      simp_rw [min_eq_right (hsmall _)]
      exact min_le_right _ _
  let x := c/2 * min 1 (∑ i, f i)
  have hx : 0 ≤ x := mul_nonneg (by positivity)
    (le_min zero_le_one (Finset.sum_nonneg (fun i _ => hf i)))
  have hx₁ : x ≤ 1 := calc
    _ ≤ c/2 * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ ≤ 1 := by linarith
  have hs : x ≤ (∑ i, h i)/2 := by
    have H := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsite i)
    rw [← Finset.mul_sum] at H
    have H' := mul_le_mul_of_nonneg_left hmin hc
    unfold x
    linarith
  have hlin : x ≤ 2 - 2 * Real.exp (-x) := by
    have hp := Real.exp_pos x
    have hex : Real.exp (-x) ≤ 1 / (1+x) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith : 0 < 1+x) (by linarith only [Real.add_one_le_exp x])
    have hratio : x/2 ≤ 1 - 1/(1+x) := by
      have hz : 0 < 1+x := by linarith
      have h : 1 / (1+x) ≤ 1 - x/2 := by
        apply (div_le_iff₀ hz).mpr
        nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx₁)]
      linarith only [h]
    linarith only [hex, hratio]
  rw [squaredHellinger_pi]
  change x ≤ 2 - 2 * ∏ i, (1 - h i / 2)
  have he := Real.exp_le_exp.mpr (by linarith only [hs] : -(∑ i, h i)/2 ≤ -x)
  linarith only [hlin, hprod, he]


/-- With a common finite support the squared Hellinger distance is computed
from the singleton masses, even on an infinite report space. -/
theorem squaredHellinger_finset [MeasurableSingletonClass Y] (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (s : Finset Y)
    (hP : P (s : Set Y) = 1) (hQ : Q (s : Set Y) = 1) :
    squaredHellinger P Q = 2 - 2 * ∑ y ∈ s, Real.sqrt (P.real {y} * Q.real {y}) := by
  classical
  let μ := P + Q
  have hL : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hR : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' _
  have hPs : P (s : Set Y)ᶜ = 0 := by
    rw [measure_compl s.finite_toSet.measurableSet (measure_ne_top _ _), measure_univ, hP, tsub_self]
  have hQs : Q (s : Set Y)ᶜ = 0 := by
    rw [measure_compl s.finite_toSet.measurableSet (measure_ne_top _ _), measure_univ, hQ, tsub_self]
  have hμ : μ.restrict (s : Set Y) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    change (P + Q) (s : Set Y)ᶜ = 0
    rw [Measure.add_apply, hPs, hQs, add_zero]
  rw [squaredHellinger_eq hL hR]
  congr 1
  congr 1
  let f (y : Y) := Real.sqrt ((P.rnDeriv μ y).toReal * (Q.rnDeriv μ y).toReal)
  change (∫ y, f y ∂μ) = _
  have he : (∫ y, f y ∂μ) = ∫ y in (s : Set Y), f y ∂μ :=
    congrArg (fun m : Measure Y => ∫ y, f y ∂m) hμ.symm
  rw [he, setIntegral_finset s IntegrableOn.finset]
  apply Finset.sum_congr rfl
  unfold f
  intro y _
  have hp : P.real {y} = μ.real {y} * (P.rnDeriv μ y).toReal := by
    have he := congrArg (fun m : Measure Y => m {y}) (Measure.withDensity_rnDeriv_eq _ _ hL).symm
    rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton] at he
    simp only [measureReal_def, he, ENNReal.toReal_mul, mul_comm]
  have hq : Q.real {y} = μ.real {y} * (Q.rnDeriv μ y).toReal := by
    have he := congrArg (fun m : Measure Y => m {y}) (Measure.withDensity_rnDeriv_eq _ _ hR).symm
    rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton] at he
    simp only [measureReal_def, he, ENNReal.toReal_mul, mul_comm]
  rw [hp, hq, show (μ.real {y} * (P.rnDeriv μ y).toReal) *
      (μ.real {y} * (Q.rnDeriv μ y).toReal) =
        (μ.real {y})^2 * ((P.rnDeriv μ y).toReal * (Q.rnDeriv μ y).toReal) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (show 0 ≤ μ.real {y} from ENNReal.toReal_nonneg), smul_eq_mul]


/-- Choose one of two reports with a fair coin and retain its branch label. -/
def fairTaggedMeasure {Z : Type*} [MeasurableSpace Z] (P : Measure Y) (Q : Measure Z) :
    Measure (Y ⊕ Z) :=
  (1/2 : ℝ≥0∞) • (P.map Sum.inl + Q.map Sum.inr)

instance {Z : Type*} [MeasurableSpace Z] (P : Measure Y) (Q : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (fairTaggedMeasure P Q) := by
  constructor
  have hp : IsProbabilityMeasure (P.map (Sum.inl : Y → Y ⊕ Z)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).mpr inferInstance
  have hq : IsProbabilityMeasure (Q.map (Sum.inr : Z → Y ⊕ Z)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).mpr inferInstance
  rw [fairTaggedMeasure, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    @measure_univ _ _ _ hp, @measure_univ _ _ _ hq]
  rw [show (1+1 : ℝ≥0∞) = 2 by norm_num, div_eq_mul_inv, one_mul,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private theorem fairTaggedMeasure_withDensity {Z : Type*} [MeasurableSpace Z]
    (P R : Measure Y) (Q S : Measure Z) [IsFiniteMeasure P] [IsFiniteMeasure R]
    [IsFiniteMeasure Q] [IsFiniteMeasure S] (hP : P ≪ R) (hQ : Q ≪ S) :
    (fairTaggedMeasure R S).withDensity (Sum.elim (P.rnDeriv R) (Q.rnDeriv S)) =
      fairTaggedMeasure P Q := by
  have hf := (Measure.measurable_rnDeriv P R).sumElim (Measure.measurable_rnDeriv Q S)
  ext E hE
  rw [withDensity_apply _ hE, ← lintegral_indicator hE]
  rw [fairTaggedMeasure, lintegral_smul_measure, lintegral_add_measure]
  rw [lintegral_map (hf.indicator hE) measurable_inl, lintegral_map (hf.indicator hE) measurable_inr]
  have hL (y : Y) :
      E.indicator (Sum.elim (P.rnDeriv R) (Q.rnDeriv S)) (Sum.inl y) =
        (Sum.inl ⁻¹' E).indicator (P.rnDeriv R) y := by
    by_cases h : Sum.inl y ∈ E <;> simp [Set.indicator, h]
  have hR (z : Z) :
      E.indicator (Sum.elim (P.rnDeriv R) (Q.rnDeriv S)) (Sum.inr z) =
        (Sum.inr ⁻¹' E).indicator (Q.rnDeriv S) z := by
    by_cases h : Sum.inr z ∈ E <;> simp [Set.indicator, h]
  simp_rw [hL, hR]
  rw [lintegral_indicator (measurable_inl hE), lintegral_indicator (measurable_inr hE),
    ← withDensity_apply _ (measurable_inl hE), ← withDensity_apply _ (measurable_inr hE),
    Measure.withDensity_rnDeriv_eq _ _ hP, Measure.withDensity_rnDeriv_eq _ _ hQ,
    fairTaggedMeasure, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.map_apply measurable_inl hE, Measure.map_apply measurable_inr hE]
  rfl

private theorem integrable_affinity_density {A : Type*} [MeasurableSpace A] (μ A₁ A₂ : Measure A) [IsFiniteMeasure μ]
    [IsFiniteMeasure A₁] [IsFiniteMeasure A₂] :
    Integrable (fun a => Real.sqrt ((A₁.rnDeriv μ a).toReal * (A₂.rnDeriv μ a).toReal)) μ := by
  let u (a : A) := (A₁.rnDeriv μ a).toReal
  let v (a : A) := (A₂.rnDeriv μ a).toReal
  have hu : Integrable u μ := Measure.integrable_toReal_rnDeriv
  have hv : Integrable v μ := Measure.integrable_toReal_rnDeriv
  refine (hu.add hv).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
    (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable)) ?_
  exact ae_of_all _ fun a => by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by change 0 ≤ u a + v a; positivity, ?_⟩
    change u a * v a ≤ (u a + v a)^2
    have h : 0 ≤ u a * v a := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    nlinarith only [h, sq_nonneg (u a), sq_nonneg (v a)]

/-- Revealing a common fair branch label makes the squared Hellinger
distance the average of the two branch distances. -/
theorem squaredHellinger_fairTaggedMeasure {Z : Type*} [MeasurableSpace Z]
    (P₁ P₂ : Measure Y) (Q₁ Q₂ : Measure Z)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    squaredHellinger (fairTaggedMeasure P₁ Q₁) (fairTaggedMeasure P₂ Q₂) =
      (squaredHellinger P₁ P₂ + squaredHellinger Q₁ Q₂)/2 := by
  let R := midpointMeasure P₁ P₂
  let S := midpointMeasure Q₁ Q₂
  let M := fairTaggedMeasure R S
  have hP₁ : P₁ ≪ R :=
    (Measure.AbsolutelyContinuous.rfl.add_right P₂).smul_right (by norm_num)
  have hP₂ : P₂ ≪ R :=
    (Measure.AbsolutelyContinuous.rfl.add_right' P₁).smul_right (by norm_num)
  have hQ₁ : Q₁ ≪ S :=
    (Measure.AbsolutelyContinuous.rfl.add_right Q₂).smul_right (by norm_num)
  have hQ₂ : Q₂ ≪ S :=
    (Measure.AbsolutelyContinuous.rfl.add_right' Q₁).smul_right (by norm_num)
  have hL := fairTaggedMeasure_withDensity P₁ R Q₁ S hP₁ hQ₁
  have hT := fairTaggedMeasure_withDensity P₂ R Q₂ S hP₂ hQ₂
  have h₁ : fairTaggedMeasure P₁ Q₁ ≪ M := hL ▸ withDensity_absolutelyContinuous _ _
  have h₂ : fairTaggedMeasure P₂ Q₂ ≪ M := hT ▸ withDensity_absolutelyContinuous _ _
  rw [squaredHellinger_eq h₁ h₂, squaredHellinger_eq hP₁ hP₂, squaredHellinger_eq hQ₁ hQ₂]
  let f (i : Y ⊕ Z) :=
    Real.sqrt ((Sum.elim (P₁.rnDeriv R) (Q₁.rnDeriv S) i).toReal *
      (Sum.elim (P₂.rnDeriv R) (Q₂.rnDeriv S) i).toReal)
  have hρ₁ := Measure.rnDeriv_withDensity M
    ((Measure.measurable_rnDeriv P₁ R).sumElim (Measure.measurable_rnDeriv Q₁ S))
  have hρ₂ := Measure.rnDeriv_withDensity M
    ((Measure.measurable_rnDeriv P₂ R).sumElim (Measure.measurable_rnDeriv Q₂ S))
  change (M.withDensity _).rnDeriv M =ᵐ[M] _ at hρ₁ hρ₂
  rw [hL] at hρ₁
  rw [hT] at hρ₂
  have hAff : transcriptAffinity M (fairTaggedMeasure P₁ Q₁) (fairTaggedMeasure P₂ Q₂) =
      ∫ i, f i ∂M := by
    unfold transcriptAffinity
    apply integral_congr_ae
    filter_upwards [hρ₁,hρ₂] with i hi hj
    rw [hi,hj]
  rw [hAff]
  have hfm : Measurable f :=
    Real.continuous_sqrt.measurable.comp
      ((((Measure.measurable_rnDeriv P₁ R).sumElim
            (Measure.measurable_rnDeriv Q₁ S)).ennreal_toReal).mul
        (((Measure.measurable_rnDeriv P₂ R).sumElim
            (Measure.measurable_rnDeriv Q₂ S)).ennreal_toReal))
  have hfL : Integrable f (R.map (Sum.inl : Y → Y ⊕ Z)) :=
    (integrable_map_measure hfm.aestronglyMeasurable measurable_inl.aemeasurable).mpr
      (integrable_affinity_density R P₁ P₂)
  have hfR : Integrable f (S.map (Sum.inr : Z → Y ⊕ Z)) :=
    (integrable_map_measure hfm.aestronglyMeasurable measurable_inr.aemeasurable).mpr
      (integrable_affinity_density S Q₁ Q₂)
  unfold M fairTaggedMeasure
  rw [integral_smul_measure, integral_add_measure hfL hfR,
    integral_map measurable_inl.aemeasurable hfL.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable hfR.aestronglyMeasurable]
  change 2 - 2 * ((1/2 : ℝ≥0∞).toReal •
    (transcriptAffinity R P₁ P₂ + transcriptAffinity S Q₁ Q₂)) = _
  norm_num [ENNReal.toReal_div]
  ring

end FormalDP.PublicTranscript
