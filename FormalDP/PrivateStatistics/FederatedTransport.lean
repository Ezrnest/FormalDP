import FormalDP.PrivateStatistics.FederatedTranscriptComparison
import FormalDP.Privacy.RecordContraction
import FormalDP.Statistics.Models.BernoulliSample
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Hellinger transport bounds from approximate privacy. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory

namespace FormalDP
namespace PublicTranscript

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ P Q : Measure Ω} [IsFiniteMeasure μ]
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The squared Hellinger distance equals the squared L² distance between the
square roots of the Radon–Nikodym densities. -/
theorem hellingerSq_density (hP : P ≪ μ) (hQ : Q ≪ μ) :
    2 - 2 * transcriptAffinity μ P Q =
      ∫ x, (Real.sqrt ((P.rnDeriv μ x).toReal) -
        Real.sqrt ((Q.rnDeriv μ x).toReal)) ^ 2 ∂μ := by
  let p (x : Ω) := (P.rnDeriv μ x).toReal
  let q (x : Ω) := (Q.rnDeriv μ x).toReal
  let k (x : Ω) := Real.sqrt (p x * q x)
  have hp : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hk : Integrable k μ := by
    have hm : Measurable k := Real.continuous_sqrt.measurable.comp
      (((Measure.measurable_rnDeriv _ _).ennreal_toReal).mul
        ((Measure.measurable_rnDeriv _ _).ennreal_toReal))
    apply (hp.add hq).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg (p x * q x))]
      change Real.sqrt (p x * q x) ≤ p x + q x
      apply Real.sqrt_le_iff.mpr
      have hp0 : 0 ≤ p x := ENNReal.toReal_nonneg
      have hq0 : 0 ≤ q x := ENNReal.toReal_nonneg
      exact ⟨add_nonneg hp0 hq0, by nlinarith [mul_nonneg hp0 hq0, sq_nonneg (p x), sq_nonneg (q x)]⟩
  have he (x : Ω) : (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 = p x + q x - 2 * k x := by
    rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
    change p x - 2 * Real.sqrt (p x) * Real.sqrt (q x) + q x = p x + q x - 2 * Real.sqrt (p x * q x)
    rw [Real.sqrt_mul ENNReal.toReal_nonneg]
    ring
  simp_rw [show (fun x => (Real.sqrt ((P.rnDeriv μ x).toReal) -
      Real.sqrt ((Q.rnDeriv μ x).toReal)) ^ 2) = (fun x => p x + q x - 2 * k x) from funext he]
  rw [integral_sub (f := fun x => p x + q x) (hp.add hq) (hk.const_mul 2),
    integral_add hp hq, integral_const_mul]
  have hp1 : (∫ x, p x ∂μ) = 1 := by simpa [p] using Measure.integral_toReal_rnDeriv hP
  have hq1 : (∫ x, q x ∂μ) = 1 := by simpa [q] using Measure.integral_toReal_rnDeriv hQ
  rw [hp1, hq1, show (1 : ℝ) + 1 = 2 by norm_num]
  rfl

private theorem root_sub_sq_le_defect {a b r : ℝ}
    (hab : b ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (r - 1) ^ 2 * b + max (a - r * b) 0 := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hrb : b ≤ r * b := by simpa using mul_le_mul_of_nonneg_right hr hb
  have hrs : Real.sqrt r ≤ r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hr0).mp
    rw [Real.sq_sqrt hr0]
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr)]
  have hcut : (Real.sqrt (r * b) - Real.sqrt b) ^ 2 ≤ (r - 1) ^ 2 * b := by
    have h := sub_le_sub_right (mul_le_mul_of_nonneg_right hrs (Real.sqrt_nonneg b)) (Real.sqrt b)
    have hnonneg : 0 ≤ Real.sqrt (r * b) - Real.sqrt b := sub_nonneg.mpr (Real.sqrt_le_sqrt hrb)
    rw [← Real.sqrt_mul hr0] at h
    have hh := (sq_le_sq₀ hnonneg (hnonneg.trans h)).mpr h
    refine hh.trans_eq ?_
    rw [show r * Real.sqrt b - Real.sqrt b = (r - 1) * Real.sqrt b by ring, mul_pow,
      Real.sq_sqrt hb]
  by_cases h : a ≤ r * b
  · have h₁ := sub_le_sub_right (Real.sqrt_le_sqrt h) (Real.sqrt b)
    have h₀ := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
    exact ((sq_le_sq₀ h₀ (h₀.trans h₁)).mpr h₁).trans
      (hcut.trans (le_add_of_nonneg_right (le_max_right _ _)))
  · have h₁ : r * b ≤ a := le_of_not_ge h
    have hm := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg b)
    have h₂ : (Real.sqrt a - Real.sqrt b) ^ 2 ≤
        (Real.sqrt (r * b) - Real.sqrt b) ^ 2 + (a - r * b) := by
      rw [sub_sq, sub_sq, Real.sq_sqrt (hb.trans hab), Real.sq_sqrt (hb.trans hrb), Real.sq_sqrt hb]
      nlinarith
    exact h₂.trans (add_le_add hcut (le_max_left _ _))

private theorem integral_pos_defect_le (hP : P ≪ μ) (hQ : Q ≪ μ) {r d : ℝ}
    (h : ∀ A, MeasurableSet A → P.real A ≤ r * Q.real A + d) :
    (∫ x, max ((P.rnDeriv μ x).toReal - r * (Q.rnDeriv μ x).toReal) 0 ∂μ) ≤ d := by
  let p (x : Ω) := (P.rnDeriv μ x).toReal
  let q (x : Ω) := (Q.rnDeriv μ x).toReal
  let A : Set Ω := {x | 0 ≤ p x - r * q x}
  have hp : Measurable p := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hq : Measurable q := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hA : MeasurableSet A := measurableSet_le measurable_const (hp.sub (measurable_const.mul hq))
  have he : (fun x => max (p x - r * q x) 0) = A.indicator (fun x => p x - r * q x) := by
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, max_eq_left hx]
    · rw [indicator_of_notMem hx, max_eq_right (le_of_not_ge hx)]
  change (∫ x, max (p x - r * q x) 0 ∂μ) ≤ d
  rw [he, integral_indicator hA, integral_sub Measure.integrable_toReal_rnDeriv.integrableOn
    (Measure.integrable_toReal_rnDeriv.const_mul r).integrableOn, integral_const_mul,
    Measure.setIntegral_toReal_rnDeriv hP A, Measure.setIntegral_toReal_rnDeriv hQ A]
  linarith [h A hA]

/-- Two-sided approximate domination controls the squared Hellinger distance.
The multiplicative departure from one contributes quadratically. -/
theorem hellingerSq_le_of_approxDomination (hP : P ≪ μ) (hQ : Q ≪ μ) {r d : ℝ}
    (hr : 1 ≤ r) (hpq : ∀ A, MeasurableSet A → P.real A ≤ r * Q.real A + d)
    (hqp : ∀ A, MeasurableSet A → Q.real A ≤ r * P.real A + d) :
    2 - 2 * transcriptAffinity μ P Q ≤ 2 * (r - 1) ^ 2 + 2 * d := by
  let p (x : Ω) := (P.rnDeriv μ x).toReal
  let q (x : Ω) := (Q.rnDeriv μ x).toReal
  have hp : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hdef₁ : Integrable (fun x => max (p x - r * q x) 0) μ :=
    (hp.sub (hq.const_mul r)).sup (integrable_const 0)
  have hdef₂ : Integrable (fun x => max (q x - r * p x) 0) μ :=
    (hq.sub (hp.const_mul r)).sup (integrable_const 0)
  have hbase : Integrable (fun x => (r - 1) ^ 2 * (p x + q x)) μ :=
    (hp.add hq).const_mul _
  have hrootMemLp {R : Measure Ω} [IsProbabilityMeasure R] :
      MemLp (fun x => Real.sqrt (R.rnDeriv μ x).toReal) 2 μ := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.measurable.comp
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal)).aestronglyMeasurable).mpr ?_
    refine (Measure.integrable_toReal_rnDeriv (μ := R) (ν := μ)).congr (ae_of_all _ fun x => ?_)
    exact (Real.sq_sqrt ENNReal.toReal_nonneg).symm
  have hleft : Integrable (fun x => (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) μ :=
    ((hrootMemLp (R := P)).sub (hrootMemLp (R := Q))).integrable_sq
  rw [hellingerSq_density hP hQ]
  calc
    _ ≤ ∫ x, ((r - 1) ^ 2 * (p x + q x) + max (p x - r * q x) 0) + max (q x - r * p x) 0 ∂μ := by
      apply integral_mono hleft ((hbase.add hdef₁).add hdef₂)
      intro x
      change (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ≤
        ((r - 1) ^ 2 * (p x + q x) + max (p x - r * q x) 0) + max (q x - r * p x) 0
      have hp0 : 0 ≤ p x := ENNReal.toReal_nonneg
      have hq0 : 0 ≤ q x := ENNReal.toReal_nonneg
      rcases le_total (q x) (p x) with h | h
      · refine (root_sub_sq_le_defect h hq0 hr).trans ?_
        nlinarith [sq_nonneg (r - 1), mul_nonneg (sq_nonneg (r - 1)) hp0, le_max_right (q x - r * p x) 0]
      · rw [show (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 =
          (Real.sqrt (q x) - Real.sqrt (p x)) ^ 2 by ring]
        refine (root_sub_sq_le_defect h hp0 hr).trans ?_
        nlinarith [sq_nonneg (r - 1), mul_nonneg (sq_nonneg (r - 1)) hq0, le_max_right (p x - r * q x) 0]
    _ ≤ 2 * (r - 1) ^ 2 + 2 * d := by
      rw [integral_add (f := fun x => (r - 1) ^ 2 * (p x + q x) + max (p x - r * q x) 0)
        (hbase.add hdef₁) hdef₂, integral_add hbase hdef₁, integral_const_mul, integral_add hp hq]
      have hp1 : (∫ x, p x ∂μ) = 1 := by simpa [p] using Measure.integral_toReal_rnDeriv hP
      have hq1 : (∫ x, q x ∂μ) = 1 := by simpa [q] using Measure.integral_toReal_rnDeriv hQ
      rw [hp1, hq1]
      linarith [integral_pos_defect_le hP hQ hpq, integral_pos_defect_le hQ hP hqp]

/-- Fixed-database comparison for the Hellinger transport bound.
Equal databases are allowed and the defect stays linear in the
number of changed records. -/
theorem hellingerSq_le_of_record_changes {X : Type*} [MeasurableSpace X]
    {n k : ℕ} (M : Mechanism X Ω n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {S T : Dataset X n} (hk : datasetChangeCount S T ≤ k)
    (hS : M.kernel S ≪ μ) (hT : M.kernel T ≪ μ) :
    2 - 2 * transcriptAffinity μ (M.kernel S) (M.kernel T) ≤
      8 * ((k : ℝ) * (Real.exp ε - 1)) ^ 2 + 6 * (k : ℝ) * δ := by
  let a := (k : ℝ) * ε
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hε
  have hre : ε ≤ Real.exp ε - 1 := by linarith [Real.add_one_le_exp ε]
  have hpos : 0 ≤ (k : ℝ) * (Real.exp ε - 1) := by
    exact mul_nonneg (Nat.cast_nonneg k) (hε.trans hre)
  have ha_le : a ≤ (k : ℝ) * (Real.exp ε - 1) :=
    mul_le_mul_of_nonneg_left hre (Nat.cast_nonneg k)
  by_cases ha : a ≤ 1
  · have hgeom : (∑ j ∈ Finset.range k, approxDPFactor ε ^ j) ≤ ENNReal.ofReal (3 * (k : ℝ)) := by
      have hj (j : ℕ) (hjk : j ∈ Finset.range k) :
          approxDPFactor ε ^ j ≤ ENNReal.ofReal 3 := by
        have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hjk).le
        rw [approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_nonneg ε), ← Real.exp_nat_mul]
        exact ENNReal.ofReal_le_ofReal
          ((Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hjk' hε).trans ha)).trans
            Real.exp_one_lt_three.le)
      calc
        _ ≤ ∑ j ∈ Finset.range k, ENNReal.ofReal 3 := Finset.sum_le_sum hj
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            show (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) by simp,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg k), mul_comm (k : ℝ)]
    have hfactor : approxDPFactor ε ^ k = approxDPFactor a := by
      rw [approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_nonneg ε), ← Real.exp_nat_mul]
      rfl
    have hdef : approxDPDefect δ * (∑ j ∈ Finset.range k, approxDPFactor ε ^ j) ≤
        ENNReal.ofReal (3 * (k : ℝ) * δ) := by
      refine (mul_le_mul_right hgeom _).trans_eq ?_
      rw [approxDPDefect, ← ENNReal.ofReal_mul hδ]
      congr 1
      ring
    have hdom (U V : Dataset X n) (hUV : ApproxDPReach U V k)
        (A : Set Ω) (hA : MeasurableSet A) :
        (M.kernel U).real A ≤ Real.exp a * (M.kernel V).real A + 3 * (k : ℝ) * δ := by
      have hd := (IsApproxDP.chain_bound_sum M hM hε hδ hUV A hA).trans
        (add_le_add (by rw [hfactor]) hdef)
      have hfin : approxDPFactor a * M.kernel V A ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hd
      rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
        approxDPFactor, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * (k : ℝ) * δ)] at hreal
      exact hreal
    have hST := approxDPReach_changeCount_le S T hk
    have hTS := approxDPReach_changeCount_le T S (by simpa only [datasetChangeCount_symm T S] using hk)
    have hH := hellingerSq_le_of_approxDomination hS hT (Real.one_le_exp ha0)
      (hdom S T hST) (hdom T S hTS)
    have hb := Real.abs_exp_sub_one_le (abs_of_nonneg ha0 ▸ ha)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ha0)), abs_of_nonneg ha0] at hb
    have hk' : (Real.exp a - 1) ^ 2 ≤ (2 * ((k : ℝ) * (Real.exp ε - 1))) ^ 2 :=
      (sq_le_sq₀ (sub_nonneg.mpr (Real.one_le_exp ha0)) (by positivity)).mpr
        (hb.trans (mul_le_mul_of_nonneg_left ha_le (by norm_num)))
    nlinarith
  · have hk' : 1 ≤ ((k : ℝ) * (Real.exp ε - 1)) ^ 2 := by
      simpa only [one_pow] using
        (sq_le_sq₀ zero_le_one hpos).mpr ((le_of_not_ge ha).trans ha_le)
    have haff : 0 ≤ transcriptAffinity μ (M.kernel S) (M.kernel T) :=
      integral_nonneg fun _ => Real.sqrt_nonneg _
    nlinarith [mul_nonneg (show 0 ≤ (6 : ℝ) * k by positivity) hδ]

section FiniteMixing

variable {I : Type*} [Fintype I]

private theorem rnDeriv_finite_mix (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (R : I → Measure Ω) [∀ i, IsProbabilityMeasure (R i)] (hR : ∀ i, R i ≪ μ) :
    (fun x => ((∑ i, ENNReal.ofReal (w i) • R i).rnDeriv μ x).toReal) =ᵐ[μ]
      fun x => ∑ i, w i * ((R i).rnDeriv μ x).toReal := by
  have hmi (i : I) : Measurable (fun x => ENNReal.ofReal (w i) * (R i).rnDeriv μ x) :=
    measurable_const.mul (Measure.measurable_rnDeriv _ _)
  have he : (∑ i, ENNReal.ofReal (w i) • R i) =
      μ.withDensity (fun x => ∑ i, ENNReal.ofReal (w i) * (R i).rnDeriv μ x) := by
    ext A hA
    rw [Measure.finsetSum_apply, withDensity_apply _ hA, lintegral_finsetSum _ (fun i _ => hmi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.smul_apply, smul_eq_mul, lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
      ← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq _ _ (hR i)]
  rw [he]
  filter_upwards [Measure.rnDeriv_withDensity μ (Finset.measurable_fun_sum _ (fun i _ => hmi i)),
    ae_all_iff.2 fun i => Measure.rnDeriv_ne_top (R i) μ] with x hx htop
  rw [hx, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htop i))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw _)]

/-- Joint averaging can only decrease squared Hellinger distance. This
affinity form applies directly to finite coupled pairs of databases. -/
theorem transcriptAffinity_finite_mix (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L R : I → Measure Ω) [∀ i, IsProbabilityMeasure (L i)] [∀ i, IsProbabilityMeasure (R i)]
    (hL : ∀ i, L i ≪ μ) (hR : ∀ i, R i ≪ μ) :
    (∑ i, w i * transcriptAffinity μ (L i) (R i)) ≤
      transcriptAffinity μ (∑ i, ENNReal.ofReal (w i) • L i) (∑ i, ENNReal.ofReal (w i) • R i) := by
  let p (i : I) (x : Ω) := ((L i).rnDeriv μ x).toReal
  let q (i : I) (x : Ω) := ((R i).rnDeriv μ x).toReal
  have hp0 (i : I) (x : Ω) : 0 ≤ p i x := ENNReal.toReal_nonneg
  have hq0 (i : I) (x : Ω) : 0 ≤ q i x := ENNReal.toReal_nonneg
  have hi {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
      (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
      Integrable (fun x => Real.sqrt (f x * g x)) μ := by
    refine (hf.add hg).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg (f x * g x))]
    change Real.sqrt (f x * g x) ≤ f x + g x
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (hf0 x) (hg0 x), ?_⟩
    nlinarith [mul_nonneg (hf0 x) (hg0 x), sq_nonneg (f x), sq_nonneg (g x)]
  have hp (i : I) : Integrable (p i) μ := Measure.integrable_toReal_rnDeriv
  have hq (i : I) : Integrable (q i) μ := Measure.integrable_toReal_rnDeriv
  have hprod (i : I) : Integrable (fun x => w i * Real.sqrt (p i x * q i x)) μ :=
    (hi (hp i) (hq i) (hp0 i) (hq0 i)).const_mul (w i)
  have htotalP : Integrable (fun x => ∑ i, w i * p i x) μ :=
    integrable_finsetSum _ (fun i _ => (hp i).const_mul (w i))
  have htotalQ : Integrable (fun x => ∑ i, w i * q i x) μ :=
    integrable_finsetSum _ (fun i _ => (hq i).const_mul (w i))
  have htotP0 (x : Ω) : 0 ≤ ∑ i, w i * p i x :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hp0 i x))
  have htotQ0 (x : Ω) : 0 ≤ ∑ i, w i * q i x :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hq0 i x))
  have hmix :
      transcriptAffinity μ (∑ i, ENNReal.ofReal (w i) • L i) (∑ i, ENNReal.ofReal (w i) • R i) =
        ∫ x, Real.sqrt ((∑ i, w i * p i x) * (∑ i, w i * q i x)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [rnDeriv_finite_mix w hw L hL, rnDeriv_finite_mix w hw R hR] with x hx hy
    rw [hx, hy]
  rw [hmix]
  have hsum : (∑ i, w i * transcriptAffinity μ (L i) (R i)) =
      ∫ x, ∑ i, w i * Real.sqrt (p i x * q i x) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hprod i)]
    exact Finset.sum_congr rfl (fun i _ => (integral_const_mul (w i) _).symm)
  rw [hsum]
  apply integral_mono (integrable_finsetSum _ (fun i _ => hprod i))
    (hi htotalP htotalQ htotP0 htotQ0)
  intro x
  have hu (i : I) : 0 ≤ w i * p i x := mul_nonneg (hw i) (hp0 i x)
  have hv (i : I) : 0 ≤ w i * q i x := mul_nonneg (hw i) (hq0 i x)
  have hc := Real.sum_sqrt_mul_sqrt_le Finset.univ hu hv
  rw [← Real.sqrt_mul (htotP0 x)] at hc
  refine le_trans (le_of_eq ?_) hc
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sqrt_mul (hw i), Real.sqrt_mul (hw i), Real.sqrt_mul (hp0 i x)]
  linear_combination -(Real.sqrt (p i x) * Real.sqrt (q i x)) * Real.sq_sqrt (hw i)

/-- Averaging a common coupling of finite databases gives a Hellinger bound
in terms of its first two moments of the replacement count. -/
theorem hellingerSq_le_of_finite_coupling {X : Type*} [MeasurableSpace X]
    {n : ℕ} (M : Mechanism X Ω n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (S T : I → Dataset X n) (k : I → ℕ)
    (hk : ∀ i, datasetChangeCount (S i) (T i) ≤ k i)
    (hS : ∀ i, M.kernel (S i) ≪ μ) (hT : ∀ i, M.kernel (T i) ≪ μ) :
    2 - 2 * transcriptAffinity μ
      (∑ i, ENNReal.ofReal (w i) • M.kernel (S i))
      (∑ i, ENNReal.ofReal (w i) • M.kernel (T i)) ≤
      8 * (Real.exp ε - 1) ^ 2 * (∑ i, w i * (k i : ℝ) ^ 2) +
        6 * δ * (∑ i, w i * (k i : ℝ)) := by
  let A (i : I) := transcriptAffinity μ (M.kernel (S i)) (M.kernel (T i))
  have hmix := transcriptAffinity_finite_mix w hw (fun i => M.kernel (S i))
    (fun i => M.kernel (T i)) hS hT
  have hFixed (i : I) : 2 - 2 * A i ≤
      8 * ((k i : ℝ) * (Real.exp ε - 1)) ^ 2 + 6 * (k i : ℝ) * δ :=
    hellingerSq_le_of_record_changes M hM hε hδ (hk i) (hS i) (hT i)
  calc
    _ ≤ 2 - 2 * ∑ i, w i * A i := by linarith
    _ = ∑ i, w i * (2 - 2 * A i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [show (∑ i, w i * 2) = 2 * ∑ i, w i by
        simp_rw [mul_comm (w _), Finset.mul_sum]]
      rw [show (∑ i, w i * (2 * A i)) = 2 * ∑ i, w i * A i by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring]
      rw [hw1, mul_one]
    _ ≤ ∑ i, w i * (8 * ((k i : ℝ) * (Real.exp ε - 1)) ^ 2 + 6 * (k i : ℝ) * δ) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hFixed i) (hw i))
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

end FiniteMixing

section BernoulliCoupling

/-- One coordinate of the monotone coupling puts its discrepancy probability
on the middle of three ordered values. -/
private def monotoneBernoulliWeight (p q : Icc (0 : ℝ) 1) (i : Fin 3) : ℝ :=
  if i = 0 then 1 - q.val else if i = 1 then q.val - p.val else p.val

private theorem monotoneBernoulliWeight_nonneg {p q : Icc (0 : ℝ) 1} (hpq : p.val ≤ q.val)
    (i : Fin 3) : 0 ≤ monotoneBernoulliWeight p q i := by
  unfold monotoneBernoulliWeight
  split_ifs
  · linarith [q.property.2]
  · linarith
  · exact p.property.1

private def monotoneBernoulliRecord (p q : Icc (0 : ℝ) 1) : Measure (Fin 3) :=
  ∑ i : Fin 3, ENNReal.ofReal (monotoneBernoulliWeight p q i) • Measure.dirac i

private theorem monotoneBernoulliRecord_probability {p q : Icc (0 : ℝ) 1} (hpq : p.val ≤ q.val) :
    IsProbabilityMeasure (monotoneBernoulliRecord p q) := by
  constructor
  rw [monotoneBernoulliRecord, Measure.finsetSum_apply, ← ENNReal.ofReal_one,
    show (∑ i, (ENNReal.ofReal (monotoneBernoulliWeight p q i) • Measure.dirac i) Set.univ) =
      ∑ i, ENNReal.ofReal (monotoneBernoulliWeight p q i) by
      apply Finset.sum_congr rfl
      intro i _
      simp [Measure.smul_apply], ← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        monotoneBernoulliWeight_nonneg hpq i)]
  congr 1
  simp [Fin.sum_univ_three, monotoneBernoulliWeight]

private theorem monotoneBernoulliRecord_map_bit {p q : Icc (0 : ℝ) 1} (hpq : p.val ≤ q.val)
    (b : Fin 3 → Bool) (r : Icc (0 : ℝ) 1)
    (hw : (∑ i : Fin 3, if b i then monotoneBernoulliWeight p q i else 0) = r.val) :
    (monotoneBernoulliRecord p q).map b = bernoulliMeasure true false r := by
  letI := monotoneBernoulliRecord_probability hpq
  letI := (Measure.isProbabilityMeasure_map_iff (μ := monotoneBernoulliRecord p q) (measurable_of_finite b).aemeasurable).mpr inferInstance
  have ht : ((monotoneBernoulliRecord p q).map b) {true} = ENNReal.ofReal r.val := by
    rw [Measure.map_apply (measurable_of_finite b) (measurableSet_singleton _),
      monotoneBernoulliRecord, Measure.finsetSum_apply, ← hw,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by
        split_ifs <;> simp [monotoneBernoulliWeight_nonneg hpq])]
    congr 1
    funext i
    by_cases h : b i = true
    · simp [Measure.smul_apply, h]
    · simp [Measure.smul_apply, h]
  have htb : (bernoulliMeasure true false r) {true} = ENNReal.ofReal r.val := by
    simp only [bernoulliMeasure_apply r (measurableSet_singleton _), mem_singleton_iff, if_true]
    exact (ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal r)).symm
  have htEq := ht.trans htb.symm
  refine Measure.ext_of_singleton fun i => ?_
  cases i
  · have hcompl : ({true} : Set Bool)ᶜ = {false} := by
      ext b
      cases b <;> simp
    rw [← hcompl, prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _), htEq]
  · exact htEq

private def leftBit (i : Fin 3) : Bool := decide (i = 2)
private def rightBit (i : Fin 3) : Bool := decide (i ≠ 0)
private def editBit (i : Fin 3) : Bool := decide (i = 1)

private theorem editBit_eq (i : Fin 3) :
    editBit i = decide (leftBit i ≠ rightBit i) := by
  fin_cases i <;> decide

private theorem monotoneBernoulliRecord_left {p q : Icc (0 : ℝ) 1} (hpq : p.val ≤ q.val) :
    (monotoneBernoulliRecord p q).map leftBit = bernoulliMeasure true false p := by
  apply monotoneBernoulliRecord_map_bit hpq
  simp [leftBit, monotoneBernoulliWeight]

private theorem monotoneBernoulliRecord_right {p q : Icc (0 : ℝ) 1} (hpq : p.val ≤ q.val) :
    (monotoneBernoulliRecord p q).map rightBit = bernoulliMeasure true false q := by
  apply monotoneBernoulliRecord_map_bit hpq
  simp [Fin.sum_univ_three, rightBit, monotoneBernoulliWeight]

private theorem monotoneBernoulliRecord_edit {p q : Icc (0 : ℝ) 1} (hpq : p.val ≤ q.val) :
    (monotoneBernoulliRecord p q).map editBit =
      bernoulliMeasure true false ⟨q.val - p.val, by
        exact ⟨sub_nonneg.mpr hpq, by linarith [p.property.1, q.property.2]⟩⟩ := by
  apply monotoneBernoulliRecord_map_bit hpq
  simp [editBit, monotoneBernoulliWeight]

private theorem bind_map_eq_finite_mix {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Fintype A] [MeasurableSingletonClass A] {ν : Measure A} [IsProbabilityMeasure ν]
    (F : A → B) (hF : Measurable F) (K : Kernel B Ω) :
    (ν.map F).bind K =
      ∑ i, ENNReal.ofReal (ν.real {i}) • K (F i) := by
  ext E hE
  rw [Measure.bind_apply hE K.measurable.aemeasurable,
    lintegral_map (Kernel.measurable_coe K hE) hF, lintegral_fintype,
    Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply, smul_eq_mul, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]

private theorem sum_measureReal_singleton_one {A : Type*} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] (ν : Measure A) [IsProbabilityMeasure ν] :
    (∑ i : A, ν.real {i}) = 1 := by
  have h := integral_fintype (μ := ν) (integrable_const (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact h.symm

private theorem binomial_secondMoment_from_centered (n : ℕ) (t : ℝ) :
    (∑ k : Fin (n + 1), bernoulliCountMass n t k * (k.val : ℝ)^2) =
      (n * t)^2 + n * t * (1 - t) := by
  have h := bernoulliCountMass_centered_secondMoment n t
  have hexp (k : Fin (n + 1)) :
      ((k.val : ℝ) - n * t)^2 * bernoulliCountMass n t k =
        bernoulliCountMass n t k * (k.val : ℝ)^2 -
          (2 * n * t) * ((k.val : ℝ) * bernoulliCountMass n t k) +
          (n * t)^2 * bernoulliCountMass n t k := by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    bernoulliCountMass_firstMoment, bernoulliCountMass_sum] at h
  linarith

/-- Transport branch of the single-site comparison for Bernoulli inputs.
The theorem gives the exact first and second mismatch moments before any
large-separation simplification. -/
private theorem hellingerSq_le_bernoulli_transport_of_le
    {n : ℕ} (M : Mechanism Bool Ω n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (p q : Icc (0 : ℝ) 1) (hpq : p.val ≤ q.val)
    (hdom : ∀ S, M.kernel S ≪ μ) :
    let t := q.val - p.val
    2 - 2 * transcriptAffinity μ
      ((bernoulliSampleLaw n p).bind M.kernel) ((bernoulliSampleLaw n q).bind M.kernel) ≤
      8 * (Real.exp ε - 1)^2 * (((n : ℝ) * t)^2 + (n : ℝ) * t * (1 - t)) +
        6 * δ * ((n : ℝ) * t) := by
  dsimp only
  let t : Icc (0 : ℝ) 1 := ⟨q.val - p.val, sub_nonneg.mpr hpq,
    by linarith [p.property.1, q.property.2]⟩
  letI := monotoneBernoulliRecord_probability hpq
  let ν := iidLaw (monotoneBernoulliRecord p q) n
  let S (x : Dataset (Fin 3) n) (i : Fin n) := leftBit (x i)
  let T (x : Dataset (Fin 3) n) (i : Fin n) := rightBit (x i)
  let D (x : Dataset (Fin 3) n) (i : Fin n) := editBit (x i)
  have hSL : ν.map S = bernoulliSampleLaw n p := by
    rw [show ν.map S = _ from iidLaw_map _ n _ (measurable_of_finite leftBit),
      monotoneBernoulliRecord_left hpq]
    rfl
  have hTL : ν.map T = bernoulliSampleLaw n q := by
    rw [show ν.map T = _ from iidLaw_map _ n _ (measurable_of_finite rightBit),
      monotoneBernoulliRecord_right hpq]
    rfl
  have hDL : ν.map D = bernoulliSampleLaw n t := by
    rw [show ν.map D = _ from iidLaw_map _ n _ (measurable_of_finite editBit),
      monotoneBernoulliRecord_edit hpq]
    rfl
  have hW : ∀ x : Dataset (Fin 3) n, 0 ≤ ν.real {x} := fun _ => ENNReal.toReal_nonneg
  have hK (x : Dataset (Fin 3) n) :
      datasetChangeCount (S x) (T x) = (bernoulliPositiveCount (D x)).val := by
    simp only [datasetChangeCount, bernoulliPositiveCount, Fintype.card_subtype]
    congr 1
    ext i
    simp [D, S, T, editBit_eq]
  have hExp (g : ℝ → ℝ) :
      (∑ x : Dataset (Fin 3) n, ν.real {x} * g (bernoulliPositiveCount (D x)).val) =
        ∑ k : Fin (n + 1), bernoulliCountMass n t.val k * g k.val := by
    let L := (bernoulliSampleLaw n t).map bernoulliPositiveCount
    have hL : ν.map (bernoulliPositiveCount ∘ D) = L := by
      rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hDL]
    letI : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
    have hmass (k : Fin (n + 1)) : L.real {k} = bernoulliCountMass n t.val k := by
      rw [measureReal_def, show L {k} = _ from bernoulliSampleLaw_map_positiveCount_singleton t k,
        ENNReal.toReal_ofReal (bernoulliCountMass_nonneg n t.property.1 t.property.2 k)]
    calc
      _ = ∫ x, g (bernoulliPositiveCount (D x)).val ∂ν := by
        rw [integral_fintype Integrable.of_finite]
        rfl
      _ = ∫ k : Fin (n + 1), g k.val ∂L := by
        rw [← hL, integral_map (measurable_of_finite _).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]
        rfl
      _ = _ := by
        rw [integral_fintype Integrable.of_finite]
        simp [hmass, smul_eq_mul]
  rw [← hSL, ← hTL, bind_map_eq_finite_mix S (measurable_of_finite _) M.kernel,
    bind_map_eq_finite_mix T (measurable_of_finite _) M.kernel]
  refine (hellingerSq_le_of_finite_coupling M hM hε hδ _ hW
    (sum_measureReal_singleton_one ν) S T _ (fun x => (hK x).le)
    (fun _ => hdom _) (fun _ => hdom _)).trans_eq ?_
  rw [hExp (fun x => x ^ 2), hExp (fun x => x), binomial_secondMoment_from_centered]
  have hfirst : (∑ k : Fin (n + 1), bernoulliCountMass n t.val k * (k.val : ℝ)) =
      n * t.val := by simpa only [mul_comm] using bernoulliCountMass_firstMoment n t.val
  rw [hfirst]

/-- Single-site transport bound for arbitrary ordered or unordered Bernoulli
parameters, expressed in terms of their absolute difference. -/
theorem hellingerSq_le_bernoulli_transport
    {n : ℕ} (M : Mechanism Bool Ω n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (p q : Icc (0 : ℝ) 1) (hdom : ∀ S, M.kernel S ≪ μ) :
    let t := |p.val - q.val|
    2 - 2 * transcriptAffinity μ
      ((bernoulliSampleLaw n p).bind M.kernel) ((bernoulliSampleLaw n q).bind M.kernel) ≤
      8 * (Real.exp ε - 1)^2 * (((n : ℝ) * t)^2 + (n : ℝ) * t * (1 - t)) +
        6 * δ * ((n : ℝ) * t) := by
  dsimp only
  rcases le_total p.val q.val with hpq | hqp
  · rw [abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub]
    exact hellingerSq_le_bernoulli_transport_of_le M hM hε hδ p q hpq hdom
  · rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
    have he : transcriptAffinity μ
        ((bernoulliSampleLaw n p).bind M.kernel) ((bernoulliSampleLaw n q).bind M.kernel) =
        transcriptAffinity μ
          ((bernoulliSampleLaw n q).bind M.kernel) ((bernoulliSampleLaw n p).bind M.kernel) := by
      unfold transcriptAffinity
      simp_rw [mul_comm]
    rw [he]
    exact hellingerSq_le_bernoulli_transport_of_le M hM hε hδ q p hqp hdom

/-- When the expected edit count exceeds one, the transport term has
the quadratic pure-budget part and the linear additive-budget part used
in the single-site mixed comparison. -/
theorem hellingerSq_le_bernoulli_transport_of_expected_edits_ge_one
    {n : ℕ} (M : Mechanism Bool Ω n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (p q : Icc (0 : ℝ) 1) (hdom : ∀ S, M.kernel S ≪ μ)
    (hedits : 1 ≤ (n : ℝ) * |p.val - q.val|) :
    let t := |p.val - q.val|
    2 - 2 * transcriptAffinity μ
      ((bernoulliSampleLaw n p).bind M.kernel) ((bernoulliSampleLaw n q).bind M.kernel) ≤
      16 * ((n : ℝ) * (Real.exp ε - 1))^2 * t^2 + 6 * ((n : ℝ) * δ) * t := by
  dsimp only
  have habs := abs_nonneg (p.val - q.val)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul : (n : ℝ) * |p.val - q.val| * (1 - |p.val - q.val|) ≤
      ((n : ℝ) * |p.val - q.val|)^2 := by
    rw [pow_two]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hn habs)
    linarith
  refine (hellingerSq_le_bernoulli_transport M hM hε hδ p q hdom).trans ?_
  have hm := mul_le_mul_of_nonneg_left hmul
    (show 0 ≤ 8 * (Real.exp ε - 1)^2 by positivity)
  linarith

end BernoulliCoupling

end PublicTranscript
end FormalDP
