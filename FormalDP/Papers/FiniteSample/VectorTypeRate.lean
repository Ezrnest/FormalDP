import FormalDP.Papers.FiniteSample.VectorTypeSharedScore
import FormalDP.Papers.FiniteSample.VectorTypeRecordComparison
import FormalDP.Papers.FiniteSample.VectorTypeGroupComparison
import FormalDP.Papers.FiniteSample.VectorScoreExperiment
import FormalDP.Papers.FiniteSample.VectorTwoLevelRate
import FormalDP.Papers.FiniteSample.VectorRounding

/-! The two-level joint score and the d=N transition sequence. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace FormalDP

variable {d m n : ℕ}

private theorem clipVectorScoreOutput_norm_le (y : E d) :
    ‖clipVectorScoreOutput y‖ ≤ Real.sqrt d := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) :=
      Finset.sum_le_sum (fun k _ => (sq_le_one_iff_abs_le_one _).mpr (clipVectorScoreOutput_abs_le y k))
    _ = d := by simp

private theorem vectorGaussianTypeHinge_counts [NeZero m]
    (M : Mechanism (VectorSignRecord d) (E d) n)
    (T : ℝ) (U : E d × E d → E d) (hU : Measurable U) {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C) :
    let P := vectorGaussianSignExperimentLaw (m := m) M
    (∑ i : Fin n, ∫ q, vectorGaussianTypeHingeWeight T U (q.1.2 i) q *
        ‖vectorGaussianTypeDirection U q‖ ∂P) =
      ∑ j : Fin m, ∫ q, (datasetCounts q.1.2 j : ℝ) * vectorGaussianTypeHingeWeight T U j q *
        ‖vectorGaussianTypeDirection U q‖ ∂P := by
  dsimp only
  let P := vectorGaussianSignExperimentLaw (m := m) M
  let v := vectorGaussianTypeDirection (m := m) (n := n) U
  let W := vectorGaussianTypeHingeWeight (m := m) (n := n) T U
  let f (i : Fin n) (j : Fin m) (q : VectorGaussianSignOutcome d m n (E d)) :=
    if q.1.2 i = j then W j q * ‖v q‖ else (0 : ℝ)
  have hv := vectorGaussianTypeDirection_measurable (m := m) (n := n) U hU
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (0,0))
  have hi (i : Fin n) (j : Fin m) : Integrable (f i j) P := by
    have hl : Measurable (fun q : VectorGaussianSignOutcome d m n (E d) => q.1.2 i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have hw := vectorGaussianTypeHingeWeight_measurable (n := n) T U hU j
    have hf : Measurable (f i j) :=
      Measurable.ite (hl (measurableSet_singleton j)) (hw.mul hv.norm) measurable_const
    refine Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun q => ?_)
    by_cases h : q.1.2 i = j
    · obtain ⟨hw₀,hw₁⟩ : 0 ≤ W j q ∧ W j q ≤ 1 :=
        standardNormalHingeStein_bounds T (vectorGaussianTypeProjection U j q)
      rw [show f i j q = W j q * ‖v q‖ from ite_eq_left h,
        norm_mul, Real.norm_of_nonneg hw₀, Real.norm_of_nonneg (norm_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw₁).trans (hC _)
    · simpa [f, h] using hC₀
  calc
    _ = ∑ i : Fin n, ∫ q, ∑ j, f i j q ∂P := by
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by simp [f, Finset.sum_ite_eq, v, W]
    _ = ∑ j : Fin m, ∑ i : Fin n, ∫ q, f i j q ∂P := by
      simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← integral_finsetSum _ (fun i _ => hi i j)]
      apply integral_congr_ae
      refine Eventually.of_forall fun q => ?_
      change (∑ i, f i j q) = (datasetCounts q.1.2 j : ℝ) * W j q * ‖v q‖
      rw [datasetCounts_eq_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : q.1.2 i = j <;> simp [f, h]

private theorem vectorTypeScore_recordCost_le {d n δ : ℝ} (hd : 0 ≤ d) (hn : 0 ≤ n)
    (hδ : 0 ≤ δ) :
    n * Real.sqrt δ + Real.sqrt (n*δ*(80*(d+n))) ≤
      10 * Real.sqrt (n*δ*(n+d)) := by
  have h₁ : n * Real.sqrt δ ≤ Real.sqrt (n*δ*(n+d)) := by
    rw [← Real.sqrt_sq hn, ← Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (mul_nonneg hn hδ) hd]
  have h₂ : Real.sqrt (n*δ*(80*(d+n))) ≤ 9 * Real.sqrt (n*δ*(n+d)) := by
    rw [show n*δ*(80*(d+n)) = 80 * (n*δ*(n+d)) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (80 : ℝ))]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      (Real.sqrt_nonneg _)
  linarith

private theorem vectorTypeScore_risk_lintegral [NeZero m]
    (M : Mechanism (VectorSignRecord d) (E d) n) (R : ℝ≥0∞)
    (hR : ∀ P : ProbabilityMeasure (VectorSignRecord d),
      mechanismRisk M (iidLaw (P : Measure (VectorSignRecord d)) n)
        (fun y => ENNReal.ofReal (‖y - ∫ x, vectorSignRecordValue x
          ∂(P : Measure (VectorSignRecord d))‖ ^ 2)) ≤ R) :
    (∫⁻ q, ENNReal.ofReal (‖clipVectorScoreOutput q.2.2 - vectorGaussianTypeCenterMean q.1.1‖ ^ 2)
      ∂vectorGaussianSignExperimentLaw (m := m) M) ≤ 2 * R + 2 * ENNReal.ofReal ((d : ℝ)/m) := by
  refine (lintegral_mono (fun q => ENNReal.ofReal_le_ofReal ?_)).trans
    (vectorGaussianSignExperiment_risk_le M R hR)
  exact clipVectorScoreOutput_loss_le (fun k => vectorGaussianTypeCenterMean q.1.1 k)
    (vectorGaussianTypeCenterMean_abs_le q.1.1) q.2.2

set_option maxHeartbeats 600000 in
/-- The two-level score inequality for the joint
law and every private release. The record defect is outside the group
exponential, which multiplies the Gaussian tail and square root of δ/a. -/
theorem vectorGaussianSignExperiment_twoLevelScore :
    ∃ C > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ {d m n : ℕ} [NeZero m]
      (hd : 0 < d) (hn : 0 < n) (M : Mechanism (VectorSignRecord d) (E d) n)
      {ε δ T r : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 < ε) (ha₂ : Real.exp ε - 1 ≤ 2)
      (hδ : 0 ≤ δ) (hmean : 1 ≤ (n : ℝ)/m) (hT : 1 ≤ T)
      (hr : 0 ≤ r) (hsmall : r ≤ c₀*d)
      (hrisk : (∫⁻ q, ENNReal.ofReal (‖clipVectorScoreOutput q.2.2 -
          vectorGaussianTypeCenterMean q.1.1‖ ^ 2)
        ∂vectorGaussianSignExperimentLaw (m := m) M) ≤ ENNReal.ofReal r),
      let a := Real.exp ε - 1
      let A := (n : ℝ)*a
      let s := (n : ℝ)*δ
      (d : ℝ) ≤ C * Real.sqrt r * ((m : ℝ)*(T+1) + A*Real.exp (C*(A/m)) *
        ((gaussianReal 0 1).real (Ioi T) + Real.sqrt (δ/a)) + Real.sqrt (s*((n : ℝ)+d))) := by
  obtain ⟨c,hc,c₀,hc₀,hshared⟩ := vectorGaussianSignExperiment_sharedScore_ge
  let C := max 10 (10/c)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 10).trans_le (le_max_left _ _)
  refine ⟨C,hC,c₀,hc₀,?_⟩
  intro d m n hm hd hn M ε δ T r hM hε ha₂ hδ hmean hT hr hsmall hrisk
  dsimp only
  let P := vectorGaussianSignExperimentLaw (m := m) M
  let G : E d → E d := clipVectorScoreOutput
  let U : E d × E d → E d := fun x => vectorGaussianTypeWeightedError (x.1, G x.2)
  let loss (q : VectorGaussianSignOutcome d m n (E d)) :=
    ‖G q.2.2 - vectorGaussianTypeCenterMean q.1.1‖ ^ 2
  have hG := clipVectorScoreOutput_measurable d
  have hGb := clipVectorScoreOutput_norm_le (d := d)
  have hU : Measurable U := vectorGaussianTypeWeightedError_measurable.comp
    (measurable_fst.prodMk (hG.comp measurable_snd))
  have hUb (x : E d × E d) : ‖U x‖ ≤ 2 * Real.sqrt d :=
    (vectorGaussianTypeWeightedError_norm_le x.1 (G x.2)).trans (by linarith [hGb x.2])
  have hl : Measurable loss :=
    ((hG.comp (measurable_snd.comp measurable_snd)).sub
      (vectorGaussianTypeCenterMean_measurable.comp (measurable_fst.comp measurable_fst))).norm.pow_const _
  have hli : Integrable loss P :=
    integrable_of_lintegral_ofReal_le loss hl (fun _ => sq_nonneg _) hrisk
  have hlr : (∫ q, loss q ∂P) ≤ r := by
    apply (ENNReal.ofReal_le_ofReal_iff hr).mp
    rw [ofReal_integral_eq_lintegral_ofReal hli (Eventually.of_forall (fun q => sq_nonneg _))]
    exact hrisk
  have hrU : (∫⁻ q, ENNReal.ofReal (‖vectorGaussianTypeDirection U q‖ ^ 2) ∂P) ≤ ENNReal.ofReal r := by
    refine le_trans ?_ hrisk
    exact lintegral_mono (fun q => ENNReal.ofReal_le_ofReal
      (vectorGaussianTypeWeightedError_norm_sq_le q.1.1 (G q.2.2)))
  have hs := hshared (m := m) M G hG hGb (hlr.trans hsmall)
  have ht := vectorGaussianSignExperiment_typeScores_le (m := m) M T
    (zero_le_one.trans hT) U hU hUb hr hrU
  have hrec := vectorGaussianSignExperiment_recordScore_le (m := m) (T := T) hd hn M hε.le hδ hr hM U hU hUb hrU
  let a := Real.exp ε - 1
  let A := (n : ℝ)*a
  let s := (n : ℝ)*δ
  let Tail := (gaussianReal 0 1).real (Ioi T) + Real.sqrt (δ/a)
  have ha : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) ha.le
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have htail : 0 ≤ Tail := add_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have hg : (∑ i : Fin n, ∫ q, vectorGaussianTypeHingeWeight T U (q.1.2 i) q *
        ‖vectorGaussianTypeDirection U q‖ ∂P) ≤
      10 * (n : ℝ) * Real.exp (10*(A/m)) * Tail * Real.sqrt r := by
    rw [vectorGaussianTypeHinge_counts (m := m) M T U hU hUb]
    calc
      _ ≤ ∑ _ : Fin m, 10 * ((n : ℝ)/m) * Real.exp (10*(A/m)) * Tail * Real.sqrt r := by
        apply Finset.sum_le_sum
        intro j _
        apply vectorGaussianTypeHinge_groupRefresh_real_le M hM hε ha₂ hδ hmean T U hU j hr
        simpa only [← ENNReal.ofReal_pow (norm_nonneg _)] using hrU
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        <;> ring
  have he : Real.exp (10*(A/m)) ≤ Real.exp (C*(A/m)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hA hm₀.le))
  have hraw : c*d ≤ 10*Real.sqrt r*((m : ℝ)*(T+1) +
      A*Real.exp (C*(A/m))*Tail + Real.sqrt (s*((n : ℝ)+d))) := by
    have hb : c*d ≤ (m : ℝ)*(T+1)*Real.sqrt r +
        (a*(10*(n : ℝ)*Real.exp (10*(A/m))*Tail*Real.sqrt r) +
          (10*Real.sqrt (s*((n : ℝ)+d)))*Real.sqrt r) :=
      hs.trans (ht.trans (add_le_add le_rfl
        (hrec.trans (add_le_add (mul_le_mul_of_nonneg_left hg ha.le)
          (mul_le_mul_of_nonneg_right (vectorTypeScore_recordCost_le (Nat.cast_nonneg d)
            (Nat.cast_nonneg n) hδ) (Real.sqrt_nonneg _))))))
    refine hb.trans ?_
    have hmain : (m : ℝ)*(T+1) ≤ 10*((m : ℝ)*(T+1)) := by
      have : 0 ≤ (m : ℝ)*(T+1) := mul_nonneg hm₀.le (by linarith)
      linarith
    have hmiddle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hA) htail
    have hcomp := mul_le_mul_of_nonneg_right hmiddle (by positivity : 0 ≤ 10*Real.sqrt r)
    have hfirst := mul_le_mul_of_nonneg_right hmain (Real.sqrt_nonneg r)
    dsimp only [A] at hcomp
    nlinarith only [hfirst,hcomp]
  change (d : ℝ) ≤ C * Real.sqrt r * ((m : ℝ)*(T+1) + A*Real.exp (C*(A/m)) *
    Tail + Real.sqrt (s*((n : ℝ)+d)))
  have hb : 0 ≤ (m : ℝ)*(T+1) + A*Real.exp (C*(A/m))*Tail +
      Real.sqrt (s*((n : ℝ)+d)) := by
    have hT₀ : 0 ≤ T := zero_le_one.trans hT
    positivity
  calc
    _ ≤ (10/c)*Real.sqrt r*((m : ℝ)*(T+1) + A*Real.exp (C*(A/m))*Tail +
        Real.sqrt (s*((n : ℝ)+d))) := by
      calc
        _ ≤ (10*Real.sqrt r*((m : ℝ)*(T+1) + A*Real.exp (C*(A/m))*Tail +
            Real.sqrt (s*((n : ℝ)+d))))/c :=
          (le_div_iff₀ hc).2 (by simpa only [mul_comm (d : ℝ) c] using hraw)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hb

set_option maxHeartbeats 700000 in
/-- A minimax lower bound in the large-L regime for
unrestricted record-level private sign-mean releases. -/
theorem vectorSignMinimaxRisk_twoLevel_largeL_lower :
    ∃ D ≥ (1 : ℝ), ∃ L₀ > (0 : ℝ), ∃ k > (0 : ℝ),
    ∀ (d n : ℕ), 0 < d → 0 < n → n ≤ d → ∀ {ε δ : ℝ},
      0 < ε → ε ≤ 1 → 0 < δ → δ < Real.exp ε - 1 →
      let A := (n : ℝ)*(Real.exp ε-1)
      let s := (n : ℝ)*δ
      let J := vectorMeanPrivacyLog d ε δ
      D*A ≤ d → L₀ ≤ min (A^2/((d : ℝ)*s)) (min J (A^2/d)) →
      ENNReal.ofReal (k*min (d : ℝ) (min ((d : ℝ)^2*J/A^2) ((d : ℝ)/s))) ≤
        vectorSignMinimaxRisk d n ε δ := by
  obtain ⟨C,hC,c₀,hc₀,hscore⟩ := vectorGaussianSignExperiment_twoLevelScore
  obtain ⟨D,hD,k,hk,hcal⟩ := vectorTwoLevelScore_largeL_risk hC hc₀
  refine ⟨D,hD,32*(C+1),by positivity,k,hk,?_⟩
  intro d n hd hn hnd ε δ hε hε₁ hδ hδa
  dsimp only
  intro hdim hL
  let a := Real.exp ε - 1
  let A := (n : ℝ)*a
  let s := (n : ℝ)*δ
  let J := vectorMeanPrivacyLog d ε δ
  let L := min (A^2/((d : ℝ)*s)) (min J (A^2/d))
  let t := L/(8*(C+1))
  let m := ⌈A/t⌉₊
  let T := 2*(C+1)*Real.sqrt t
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnd₀ : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have ha : 0 < a := hδ.trans hδa
  have ha₂ : a ≤ 2 := by
    unfold a
    linarith [(Real.exp_le_exp.mpr hε₁).trans Real.exp_one_lt_three.le]
  have hAd : A ≤ d :=
    (le_mul_of_one_le_left (mul_nonneg hn₀.le ha.le) hD).trans hdim
  have hJ : J ≤ 1 + Real.log (1/(δ/a)) := by
    unfold J vectorMeanPrivacyLog relativeGaussianLog
    rw [ite_eq_right hδ.ne', one_div_div, max_eq_right (Real.log_nonneg ((one_le_div hδ).2 hδa.le))]
    exact min_le_right _ _
  obtain ⟨_,_,_,hm,hmean,hT,_,_,_⟩ :=
    vectorTwoLevelScore_bracket hd₀ hn₀ ha ha₂ hδ hnd₀ hAd hC.le hJ hL
  change 0 < m at hm
  haveI : NeZero m := ⟨hm.ne'⟩
  unfold vectorSignMinimaxRisk vectorMeanMinimaxRisk approxDPMinimaxRisk
  apply le_iInf
  intro Q
  let M := Q.val
  let W := worstCaseQuadraticRisk (fun p : ProbabilityMeasure (VectorSignRecord d) => (p : Measure _))
    (fun p => ∫ x, vectorSignRecordValue x ∂(p : Measure _)) M
    (ContinuousLinearMap.id ℝ (E d)) univ
  change ENNReal.ofReal (k*min (d : ℝ) (min ((d : ℝ)^2*J/A^2) ((d : ℝ)/s))) ≤ W
  by_cases htop : W = ⊤
  · rw [htop]
    exact le_top
  let R := W.toReal
  let r := 2*R+2*(d : ℝ)/m
  have hr : 0 ≤ r := by unfold r R; positivity
  have hW : ENNReal.ofReal R = W := ENNReal.ofReal_toReal htop
  have hMw (p : ProbabilityMeasure (VectorSignRecord d)) :
      mechanismRisk M (iidLaw (p : Measure _) n)
        (fun y => ENNReal.ofReal (‖y - ∫ x, vectorSignRecordValue x ∂(p : Measure _)‖ ^ 2)) ≤ W := by
    have h := le_worstCaseQuadraticRisk (fun p : ProbabilityMeasure (VectorSignRecord d) => (p : Measure _))
      (fun p => ∫ x, vectorSignRecordValue x ∂(p : Measure _)) M
      (ContinuousLinearMap.id ℝ (E d)) univ p (mem_univ p)
    change mechanismRisk M (iidLaw (p : Measure _) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E d))
        (∫ x, vectorSignRecordValue x ∂(p : Measure _))) ≤ W at h
    have he : quadraticLoss (ContinuousLinearMap.id ℝ (E d))
        (∫ x, vectorSignRecordValue x ∂(p : Measure (VectorSignRecord d))) =
        fun y => ENNReal.ofReal (‖y - ∫ x, vectorSignRecordValue x ∂(p : Measure _)‖ ^ 2) := by
      funext y
      simp [quadraticLoss]
    rwa [he] at h
  have hprior : (∫⁻ q, ENNReal.ofReal (‖clipVectorScoreOutput q.2.2 -
        vectorGaussianTypeCenterMean q.1.1‖ ^ 2)
      ∂vectorGaussianSignExperimentLaw (m := m) M) ≤ ENNReal.ofReal r := by
    apply (vectorTypeScore_risk_lintegral M W hMw).trans
    rw [← hW]
    unfold r
    rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_div_assoc,
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  have hraw (hsmall : r ≤ c₀*d) : (d : ℝ) ≤ C*Real.sqrt r*((m : ℝ)*(T+1) +
      A*Real.exp (C*(A/m))*((gaussianReal 0 1).real (Ioi T)+Real.sqrt (δ/a)) +
      Real.sqrt (s*((n : ℝ)+d))) :=
    hscore hd hn M Q.property hε ha₂ hδ.le hmean hT hr hsmall hprior
  have htransfer : r ≤ 2*R + 2*(d : ℝ)/m := le_rfl
  rw [← hW]
  exact ENNReal.ofReal_le_ofReal
    (hcal hd₀ hn₀ ha ha₂ hδ hnd₀ hdim hJ hL hr htransfer hraw)

set_option maxHeartbeats 700000 in
/-- The sequence with d=N has matching unrestricted minimax risk
of order N^(2/3) sqrt(log N) on both cubes and 1/N times that on the ball. -/
theorem vectorMinimaxRisk_transitionSequence :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ) ^ (-(1/3) : ℝ) →
      δ = (n : ℝ) ^ (-(2/3) : ℝ) / Real.sqrt (Real.log n) →
      let b := (n : ℝ) ^ (2/3 : ℝ) * Real.sqrt (Real.log n)
      ENNReal.ofReal (c*b) ≤ vectorSignMinimaxRisk n n ε δ ∧
      vectorSignMinimaxRisk n n ε δ ≤ ENNReal.ofReal (2*b) ∧
      ENNReal.ofReal (c*b) ≤ vectorCubeMinimaxRisk n n ε δ ∧
      vectorCubeMinimaxRisk n n ε δ ≤ ENNReal.ofReal (2*b) ∧
      ENNReal.ofReal (c*(b/n)) ≤ vectorBallMinimaxRisk n n ε δ ∧
      vectorBallMinimaxRisk n n ε δ ≤ ENNReal.ofReal (2*(b/n)) := by
  obtain ⟨D,_,L₀,_,c,hc,hlower⟩ := vectorSignMinimaxRisk_twoLevel_largeL_lower
  refine ⟨c,hc,?_⟩
  filter_upwards [vectorTwoLevelScore_transitionSequence_calibration D L₀] with n hn ε δ ha hδ
  obtain ⟨hn,h⟩ := hn
  obtain ⟨hε,hε₁,hδ₀,hδa,hδ₁,hD,hL,hb,hcap⟩ := h ha hδ
  dsimp only
  let b := (n : ℝ) ^ (2/3 : ℝ) * Real.sqrt (Real.log n)
  let s := (n : ℝ)*δ
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := mul_pos hn₀ hδ₀
  have hs_inv : s⁻¹ = b/n := by
    rw [← show (n : ℝ)/s = b from hcap]
    field_simp
  have hl := hlower n n hn hn le_rfl hε hε₁ hδ₀ hδa hD hL
  rw [hb] at hl
  have hcub := vectorSignMinimaxRisk_eq_cube n n hε.le hδ₀.le
  have hball := vectorSignMinimaxRisk_scaled_le_ball n n hn hε.le hδ₀.le
  have hlb : ENNReal.ofReal (c*(b/n)) ≤ vectorBallMinimaxRisk n n ε δ := by
    refine (le_trans ?_ hball)
    calc
      _ = (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (c*b) := by
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hn₀,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hn₀.le)]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_right hl (n : ℝ≥0∞)⁻¹
  obtain ⟨hsu,hcu,hbu⟩ := vectorMinimaxRisk_subsampling_upper n n hn hε.le hδ₀ hδ₁
  have hu : 2*(n : ℝ)*min 1 (s⁻¹) ≤ 2*b := calc
    _ ≤ 2*(n : ℝ)*s⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = 2*b := by rw [← show (n : ℝ)/s = b from hcap, div_eq_mul_inv]; ring
  have hub : 2*min 1 (s⁻¹) ≤ 2*(b/n) := by
    rw [← hs_inv]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  refine ⟨hl,hsu.trans (ENNReal.ofReal_le_ofReal hu),?_,hcu.trans (ENNReal.ofReal_le_ofReal hu),
    hlb,hbu.trans (ENNReal.ofReal_le_ofReal hub)⟩
  exact hl.trans hcub.le

end FormalDP
