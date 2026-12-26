import FormalDP.Papers.FiniteSample.FederatedSeeds
import FormalDP.Papers.FiniteSample.CentralScalar
import FormalDP.PrivateStatistics.HellingerSeparation

/-! The two Bernoulli pair-separation branches on the full record domain. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace FormalDP

open PublicTranscript

variable {n : ℕ}

/-- The binary subexperiment of the full bounded record domain. -/
def bernoulliPairRecord (b : Bool) : CentralScalarRecord :=
  ⟨diagnosticBitValue b, by cases b <;> norm_num [diagnosticBitValue]⟩

theorem bernoulliPairRecord_injective : Function.Injective bernoulliPairRecord := by
  intro b c he
  have h := congrArg Subtype.val he
  cases b <;> cases c <;> simp_all [bernoulliPairRecord, diagnosticBitValue]

/-- Actual independent sample with binary success probability within the
full bounded record domain. -/
def bernoulliPairSample (n : ℕ) (p : Icc (0:ℝ) 1) : Measure (Dataset CentralScalarRecord n) :=
  Measure.pi (fun _ => bernoulliMeasure (bernoulliPairRecord true) (bernoulliPairRecord false) p)

instance (n : ℕ) (p : Icc (0:ℝ) 1) : IsProbabilityMeasure (bernoulliPairSample n p) := by
  unfold bernoulliPairSample
  infer_instance

theorem bernoulliPairSample_eq_map (n : ℕ) (p : Icc (0:ℝ) 1) :
    bernoulliPairSample n p =
      (bernoulliSampleLaw n p).map (fun (S : Dataset Bool n) i => bernoulliPairRecord (S i)) := by
  classical
  unfold bernoulliPairSample bernoulliSampleLaw iidLaw
  rw [Measure.pi_map_pi (fun _ => (measurable_of_finite bernoulliPairRecord).aemeasurable)]
  congr 1
  funext _
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply (measurable_of_finite _) hE, bernoulliMeasure_apply _ hE,
    bernoulliMeasure_apply _ ((measurable_of_finite _) hE)]
  rfl

private def pairClip (x : CentralScalarRecord) : ℝ := max 0 x.val

private theorem pairClip_measurable : Measurable pairClip :=
  measurable_const.max measurable_subtypeVal

private theorem pairClip_mem (x : CentralScalarRecord) : pairClip x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) x.property.2⟩

private theorem pairClip_mean (p : Icc (0:ℝ) 1) :
    (∫ x, pairClip x ∂(bernoulliMeasure (bernoulliPairRecord true) (bernoulliPairRecord false) p)) =
      p.val := by
  rw [integral_bernoulliMeasure]
  simp [pairClip, bernoulliPairRecord, diagnosticBitValue, smul_eq_mul]

/-- The pure branch adds Laplace noise to the clipped sample proportion
when the pure budget is positive. -/
def bernoulliPairPureBranch (n : ℕ) (ε : ℝ) : Mechanism CentralScalarRecord ℝ n :=
  federatedMultiplicativeSiteRelease pairClip pairClip_measurable 1 ε 1

theorem bernoulliPairPureBranch_private (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    IsApproxDP (bernoulliPairPureBranch n ε) ε 0 := by
  refine federatedMultiplicativeSiteRelease_isApproxDP _ pairClip_measurable hn (by norm_num)
    hε (fun x y => ?_)
  have hx := pairClip_mem x
  have hy := pairClip_mem y
  exact abs_le.mpr ⟨by linarith only [hx.1,hy.2], by linarith only [hx.2,hy.1]⟩

/-- The same pure branch separates every pair at the multiplicative weight. -/
theorem bernoulliPairPureBranch_separates (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε)
    (p q : Icc (0:ℝ) 1) :
    (1/133 : ℝ) * min 1 (federatedMultiplicativeWeight n ε * |p.val-q.val|^2) ≤
      squaredHellinger ((bernoulliPairSample n p).bind (bernoulliPairPureBranch n ε).kernel)
        ((bernoulliPairSample n q).bind (bernoulliPairPureBranch n ε).kernel) := by
  by_cases he : ε = 0
  · simpa [he, federatedMultiplicativeWeight] using squaredHellinger_nonneg
      ((bernoulliPairSample n p).bind (bernoulliPairPureBranch n ε).kernel)
      ((bernoulliPairSample n q).bind (bernoulliPairPureBranch n ε).kernel)
  have he' : 0 < ε := lt_of_le_of_ne hε (Ne.symm he)
  let P := (bernoulliPairSample n p).bind (federatedSiteLaplaceRelease pairClip pairClip_measurable 1 ε).kernel
  let Q := (bernoulliPairSample n q).bind (federatedSiteLaplaceRelease pairClip pairClip_measurable 1 ε).kernel
  let H := squaredHellinger P Q
  let v := 1/(n:ℝ) + 2*(1/((n:ℝ)*ε))^2
  let b := federatedMultiplicativeWeight n ε
  let t := p.val-q.val
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (le_min zero_le_one (by positivity))
  have hbounded (x : CentralScalarRecord) : |pairClip x| ≤ 1 :=
    (abs_of_nonneg (pairClip_mem x).1).symm ▸ (pairClip_mem x).2
  obtain ⟨hpLp, hp, hpV⟩ := federatedSiteLaplaceRelease_moments pairClip pairClip_measurable
    hbounded hn 1 ε (fun _ => bernoulliMeasure (bernoulliPairRecord true) (bernoulliPairRecord false) p)
      (p.val) (fun _ => pairClip_mean p)
  obtain ⟨hqLp, hq, hqV⟩ := federatedSiteLaplaceRelease_moments pairClip pairClip_measurable
    hbounded hn 1 ε (fun _ => bernoulliMeasure (bernoulliPairRecord true) (bernoulliPairRecord false) q)
      (q.val) (fun _ => pairClip_mean q)
  change MemLp id 2 P at hpLp
  change MemLp id 2 Q at hqLp
  change (∫ y, y ∂P) = p.val at hp
  change (∫ y, y ∂Q) = q.val at hq
  change variance id P ≤ v at hpV
  change variance id Q ≤ v at hqV
  have hH := squaredHellinger_nonneg P Q
  have hGap := meanGap_sq_le_squaredHellinger_variance measurable_id hpLp hqLp
  dsimp only [id_eq] at hGap
  rw [hp,hq] at hGap
  change t^2 ≤ H * (2 * variance id P + 2 * variance id Q + t^2) at hGap
  have hMul := mul_le_mul_of_nonneg_left (hGap.trans
    (mul_le_mul_of_nonneg_left (show _ ≤ 4*v+t^2 by linarith only [hpV,hqV]) hH)) hb
  have hv := federatedMultiplicativeWeight_mul_laplace_variance n hn he' (by norm_num : (1:ℝ) ∈ Icc 0 2)
  change b*v ≤ 33 at hv
  have hscaled : b*t^2 ≤ H * (132+b*t^2) := by
    calc
      _ ≤ H * (4*(b*v)+b*t^2) := by nlinarith only [hMul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hv]) hH
  have hmin : (1/133 : ℝ) * min 1 (b*t^2) ≤ H := by
    by_cases h : b*t^2 ≤ 1
    · rw [min_eq_right h]
      have hl := mul_le_mul_of_nonneg_left (show 132+b*t^2 ≤ 133 by linarith only [h]) hH
      linarith only [hscaled,hl]
    · have ht : 0 < b*t^2 := by linarith only [le_of_not_ge h]
      rw [min_eq_left (le_of_not_ge h)]
      have hl := mul_le_mul_of_nonneg_left (show 132+b*t^2 ≤ 133*(b*t^2) by
        linarith only [le_of_not_ge h]) hH
      have hh : 1 ≤ H*133 := (le_of_mul_le_mul_right
        (show 1*(b*t^2) ≤ (H*133)*(b*t^2) by nlinarith only [hscaled,hl]) ht)
      linarith only [hh]
  simpa [bernoulliPairPureBranch, federatedMultiplicativeSiteRelease, he', sq_abs, t, b, H, P, Q] using hmin

private def pairRounding (x : CentralScalarRecord) : Icc (0:ℝ) 1 :=
  ⟨1/4+pairClip x/2, by linarith only [(pairClip_mem x).1],
    by linarith only [(pairClip_mem x).2]⟩

private theorem pairRounding_measurable : Measurable pairRounding :=
  Measurable.subtype_mk (measurable_const.add (pairClip_measurable.div_const _))

private def pairRounded (p : Icc (0:ℝ) 1) : Icc (0:ℝ) 1 :=
  ⟨1/4+p.val/2, by linarith only [p.property.1], by linarith only [p.property.2]⟩

private theorem pairRounded_mem (p : Icc (0:ℝ) 1) :
    (pairRounded p).val ∈ Icc (1/4:ℝ) (3/4) :=
  ⟨by change 1/4 ≤ 1/4+p.val/2; linarith only [p.property.1],
    by change 1/4+p.val/2 ≤ 3/4; linarith only [p.property.2]⟩

private theorem pairRounding_mean (p : Icc (0:ℝ) 1) :
    (∫ x, (pairRounding x).val
      ∂bernoulliMeasure (bernoulliPairRecord true) (bernoulliPairRecord false) p) =
      (pairRounded p).val := by
  rw [integral_bernoulliMeasure]
  simp [pairRounding, pairRounded, pairClip, bernoulliPairRecord, diagnosticBitValue, smul_eq_mul]
  ring


private theorem shiftedBinomialLaw_squaredHellinger (n L : ℕ) (hL : 0 < L)
    (p q : Icc (0:ℝ) 1) :
    squaredHellinger (shiftedBinomialLaw n L hL p) (shiftedBinomialLaw n L hL q) =
      2 - 2 * shiftedBinomialAffinity n L p.val q.val := by
  let e : FeasibleShiftedBin n L ↪ (Fin L × ℕ) :=
    ⟨fun y => (y.val.1, y.val.2.val), fun _ _ h => Subtype.ext
      (Prod.ext (congrArg (fun yz : Fin L × ℕ => yz.1) h)
        (Fin.ext (congrArg (fun yz : Fin L × ℕ => yz.2) h)))⟩
  let s := Finset.univ.map e
  have hpoint (r : Icc (0:ℝ) 1) (y : FeasibleShiftedBin n L) :
      (shiftedBinomialLaw n L hL r).real {e y} = feasibleShiftedBinMass r.val y := by
    rw [measureReal_def, shiftedBinomialLaw_singleton, ENNReal.toReal_ofReal
      (div_nonneg (shiftedBinomialBinMass_nonneg n r.property.1 r.property.2 _ _)
        (Nat.cast_nonneg _))]
    rfl
  have htot (r : Icc (0:ℝ) 1) : shiftedBinomialLaw n L hL r (s : Set (Fin L × ℕ)) = 1 := by
    have he : (shiftedBinomialLaw n L hL r).real (s : Set (Fin L × ℕ)) = 1 := by
      rw [← sum_measureReal_singleton, Finset.sum_map]
      simp_rw [hpoint]
      exact feasibleShiftedBinMass_total n L hL r.val
    have he' := congrArg ENNReal.ofReal he
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one] at he'
  rw [squaredHellinger_finset _ _ s (htot p) (htot q), Finset.sum_map]
  simp_rw [hpoint]
  rw [feasibleShiftedBinMass_affinity n L hL p.property.1 p.property.2 q.property.1 q.property.2]

private theorem cap_additive_profile (n : ℕ) {δ x : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hx : 0 ≤ x) :
    min (federatedFisherWeight n δ * x^2) (federatedTransportWeight n δ * x) ≤
      8 * min (federatedFisherWeight n (min (1/2) δ) * (x/2)^2)
        (federatedTransportWeight n (min (1/2) δ) * (x/2)) := by
  let d := min (1/2:ℝ) δ
  have hd : δ ≤ 2*d := by
    by_cases hh : δ ≤ 1/2
    · simp only [d, min_eq_right hh]
      linarith only [hδ]
    · simp only [d, min_eq_left (le_of_not_ge hh)]
      linarith only [hδ']
  have hm : min 1 (δ*Real.sqrt (n:ℝ)) ≤ 2*min 1 (d*Real.sqrt (n:ℝ)) := by
    by_cases hh : d*Real.sqrt (n:ℝ) ≤ 1
    · rw [min_eq_right hh]
      exact (min_le_right _ _).trans (by
        nlinarith only [mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg (n:ℝ))])
    · rw [min_eq_left (le_of_not_ge hh)]
      exact (min_le_left _ _).trans (by norm_num)
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg (α := ℝ) n)) (sq_nonneg x)
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (Nat.cast_nonneg (α := ℝ) n)) hx
  have hlin : 0 ≤ (n:ℝ)*d*x := mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (le_min (by norm_num) hδ)) hx
  calc
    _ ≤ min (8*(federatedFisherWeight n d*(x/2)^2))
        (8*(federatedTransportWeight n d*(x/2))) := by
      refine min_le_min ?_ ?_
      · unfold federatedFisherWeight
        nlinarith only [hw]
      · unfold federatedTransportWeight
        nlinarith only [ha,hlin]
    _ = _ := by
      rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (8:ℝ))]

private def pairAdditiveActive {δ : ℝ} (hδ : 0 < δ) :
    Mechanism CentralScalarRecord (Fin (shiftedBinomialCeilWidth (min (1/2) δ)) × ℕ) n :=
  bernoulliRoundedMechanism
    (shiftedBinaryCountRelease n (shiftedBinomialCeilWidth (min (1/2) δ))
      (shiftedBinomialCeilWidth_pos (lt_min (by norm_num) hδ))) pairRounding pairRounding_measurable

private theorem pairAdditiveActive_law (δ : ℝ) (hδ : 0 < δ) (p : Icc (0:ℝ) 1) :
    (bernoulliPairSample n p).bind (pairAdditiveActive hδ).kernel =
      shiftedBinomialLaw n (shiftedBinomialCeilWidth (min (1/2) δ))
        (shiftedBinomialCeilWidth_pos (lt_min (by norm_num) hδ)) (pairRounded p) :=
  roundedShiftedBinomialMechanism_product_law n (shiftedBinomialCeilWidth (min (1/2) δ))
    (shiftedBinomialCeilWidth_pos (lt_min (by norm_num) hδ)) _ pairRounding pairRounding_measurable
    (pairRounded p) (fun _ => pairRounding_mean p)

private theorem pairAdditiveActive_separates :
    ∃ c > (0:ℝ), ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 →
      ∀ p q : Icc (0:ℝ) 1,
      c * min 1 (min (federatedFisherWeight n δ * |p.val-q.val|^2)
        (federatedTransportWeight n δ * |p.val-q.val|)) ≤
        squaredHellinger ((bernoulliPairSample n p).bind (pairAdditiveActive hδ).kernel)
          ((bernoulliPairSample n q).bind (pairAdditiveActive hδ).kernel) := by
  obtain ⟨c, hc, hbound⟩ := shiftedBinomialAffinity_neg_log
  let k := min 1 (c/8)
  have hk : 0 < k := lt_min zero_lt_one (by positivity)
  refine ⟨k, hk, ?_⟩
  intro n hn δ hδ hδ₁ p q
  rw [pairAdditiveActive_law δ hδ p, pairAdditiveActive_law δ hδ q,
    shiftedBinomialLaw_squaredHellinger]
  let d := min (1/2:ℝ) δ
  let A := shiftedBinomialAffinity n (shiftedBinomialCeilWidth d) (pairRounded p).val (pairRounded q).val
  let x := |p.val-q.val|
  let y := min (federatedFisherWeight n δ * x^2) (federatedTransportWeight n δ * x)
  let z := k * min 1 y
  have hcy := hbound n hn d (lt_min (by norm_num) hδ) (min_le_left _ _)
    (pairRounded p).val (pairRounded q).val (pairRounded_mem p) (pairRounded_mem q)
  have he : (pairRounded p).val - (pairRounded q).val = (p.val-q.val)/2 := by
    unfold pairRounded
    dsimp
    ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), ← sq_abs ((p.val-q.val)/2),
    abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hcy
  change c * min (federatedFisherWeight n d * (x/2)^2)
    (federatedTransportWeight n d * (x/2)) ≤ -Real.log A at hcy
  have hcap := cap_additive_profile n hδ.le hδ₁ (abs_nonneg (p.val-q.val))
  have hy : 0 ≤ y := by
    unfold y federatedFisherWeight federatedTransportWeight
    exact le_min (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (le_min zero_le_one (mul_nonneg hδ.le (Real.sqrt_nonneg _)))) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.le) (abs_nonneg _))
  have hz : 0 ≤ z := mul_nonneg hk.le (le_min zero_le_one hy)
  have hz1 : z ≤ 1 :=
    (mul_le_of_le_one_right hk.le (min_le_left _ _)).trans (min_le_left _ _)
  have hle : z ≤ - Real.log A := by
    calc
      z ≤ k * y := mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le
      _ ≤ (c/8) * y := mul_le_mul_of_nonneg_right (min_le_right _ _) hy
      _ ≤ _ := by
        have hmul := mul_le_mul_of_nonneg_left hcap (show 0 ≤ c/8 by positivity)
        change (c/8)*y ≤ _ at hmul
        linarith only [hcy, hmul]
  have hA : 0 < A := shiftedBinomialAffinity_pos n (shiftedBinomialCeilWidth d)
    (shiftedBinomialCeilWidth_pos (lt_min (by norm_num) hδ))
    (by linarith only [(pairRounded_mem p).1]) (by linarith only [(pairRounded_mem p).2])
    (by linarith only [(pairRounded_mem q).1]) (by linarith only [(pairRounded_mem q).2])
  have heA : A ≤ Real.exp (-z) := by
    rw [← Real.exp_log hA]
    exact Real.exp_le_exp.mpr (by linarith only [hle])
  have hExp : Real.exp (-z) ≤ 1 / (1+z) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith : 0 < 1+z) (by linarith only [Real.add_one_le_exp z])
  have hR : (1:ℝ)/(1+z) ≤ 1 - z/2 := by
    apply (div_le_iff₀ (show 0 < 1+z by linarith)).mpr
    nlinarith only [mul_nonneg hz (sub_nonneg.mpr hz1)]
  change z ≤ 2 - 2*A
  linarith only [heA, hExp, hR]


private def pairAddKernel (n : ℕ) (δ : ℝ) :
    Kernel (Dataset CentralScalarRecord n) FederatedOptionalAdditiveOutput :=
  FederatedProtocol.parallelLocalKernel (ι := Unit)
    (fun _ => federatedOptionalAdditiveSeedLaw n δ 1)
    (fun _ => federatedOptionalAdditiveSeedMap pairRounding δ 1)
    (fun _ => federatedOptionalAdditiveSeedMap_measurable pairRounding pairRounding_measurable δ 1) ()

private instance (n : ℕ) (δ : ℝ) : IsMarkovKernel (pairAddKernel n δ) := by
  unfold pairAddKernel
  infer_instance

private theorem pairAddKernel_private (n : ℕ) (δ : ℝ) :
    IsApproxDPKernel (pairAddKernel n δ) Adjacent 0 δ :=
  federatedOptionalAdditive_parallelSite_isApproxDP (fun _ : Unit => n)
    (fun _ => δ) (fun _ => 1) (fun _ => pairRounding) (fun _ => pairRounding_measurable) ()

private def pairDecode {δ : ℝ} (hδ : 0 < δ) :
    FederatedOptionalAdditiveOutput → Fin (shiftedBinomialCeilWidth (min (1/2) δ)) × ℕ :=
  fun a => if h : a.2.1 < shiftedBinomialCeilWidth (min (1/2) δ) then (⟨a.2.1,h⟩, a.2.2)
    else (⟨0, shiftedBinomialCeilWidth_pos (lt_min (by norm_num) hδ)⟩, 0)

private theorem pairAddKernel_decode {δ : ℝ} (hδ : 0 < δ) :
    (pairAddKernel n δ).map (pairDecode hδ) = (pairAdditiveActive (n := n) hδ).kernel := by
  ext S A _
  rw [Kernel.map_apply _ (measurable_of_countable _)]
  congr 1
  unfold pairAddKernel
  rw [FederatedProtocol.parallelLocalKernel_apply]
  unfold federatedOptionalAdditiveSeedMap
  change (((optionalShiftedBinomialSeedLaw n _ _ _).map (fun z =>
    optionalShiftedBinomialSeedMap _ pairRounding (0 < δ ∧ (1:ℝ) ≠ 0) (S,z))).map
      (pairDecode hδ)) = _
  rw [optionalShiftedBinomialSeedMap_active_law _ pairRounding pairRounding_measurable _
    (show 0 < δ ∧ (1:ℝ) ≠ 0 from ⟨hδ, one_ne_zero⟩) _ S,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hid : pairDecode hδ ∘ (fun y : Fin (shiftedBinomialCeilWidth (min (1/2) δ)) × ℕ =>
      (true,y.1.val,y.2)) = id := by
    funext a
    change (if h : a.1.val < shiftedBinomialCeilWidth (min (1/2) δ) then
      (⟨a.1.val,h⟩,a.2) else _) = a
    rw [dite_eq_left a.1.isLt]
  change ((pairAdditiveActive (n := n) hδ).kernel S).map
    (pairDecode hδ ∘ (fun y => (true,y.1.val,y.2))) = _
  rw [hid, Measure.map_id]

/-- The additive branch uniformly separates each binary pair at its original
quadratic and linear budget scales. A zero allowance gives a constant message. -/
theorem bernoulliPairAdditiveBranch_separates :
    ∃ c > (0:ℝ), ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
      ∀ p q : Icc (0:ℝ) 1,
      c * min 1 (min (federatedFisherWeight n δ * |p.val-q.val|^2)
        (federatedTransportWeight n δ * |p.val-q.val|)) ≤
        squaredHellinger ((bernoulliPairSample n p).bind (pairAddKernel n δ))
          ((bernoulliPairSample n q).bind (pairAddKernel n δ)) := by
  obtain ⟨c, hc, h⟩ := pairAdditiveActive_separates
  refine ⟨c, hc, ?_⟩
  intro n hn δ hδ₀ hδ₁ p q
  by_cases hδ : δ = 0
  · subst δ
    simpa [federatedFisherWeight, federatedTransportWeight] using squaredHellinger_nonneg
      ((bernoulliPairSample n p).bind (pairAddKernel n 0))
      ((bernoulliPairSample n q).bind (pairAddKernel n 0))
  have ha : 0 < δ := lt_of_le_of_ne hδ₀ (Ne.symm hδ)
  have hdata := squaredHellinger_map_le (f := pairDecode ha) (measurable_of_countable _)
    ((bernoulliPairSample n p).bind (pairAddKernel n δ))
    ((bernoulliPairSample n q).bind (pairAddKernel n δ))
  rw [Measure.map_comp _ _ (measurable_of_countable _),
    Measure.map_comp _ _ (measurable_of_countable _), pairAddKernel_decode ha] at hdata
  exact (h n hn δ ha hδ₁ p q).trans hdata

/-- The local pure and additive branches have independent fair public tags,
with the active branch retaining its ordinary local seed law. -/
abbrev BernoulliPairSeed (n : ℕ) := ℝ ⊕ FederatedOptionalAdditiveSeed n

abbrev BernoulliPairMessage := ℝ ⊕ FederatedOptionalAdditiveOutput

/-- A seed first chooses the branch and then draws its own randomness. -/
def bernoulliPairSeed (n : ℕ) (δ : ℝ) : ProbabilityMeasure (BernoulliPairSeed n) :=
  ⟨fairTaggedMeasure standardLaplaceLaw (federatedOptionalAdditiveSeedLaw n δ 1 : Measure _),
    inferInstance⟩

/-- Deterministic readout from one site's data and private branch seed. -/
def bernoulliPairRelease (n : ℕ) (ε δ : ℝ) :
    Dataset CentralScalarRecord n × BernoulliPairSeed n → BernoulliPairMessage :=
  fun z => z.2.elim
    (fun e => Sum.inl (federatedMultiplicativeSeedMap pairClip 1 ε 1 (z.1,e)))
    (fun e => Sum.inr (federatedOptionalAdditiveSeedMap pairRounding δ 1 (z.1,e)))

theorem bernoulliPairRelease_measurable (n : ℕ) (ε δ : ℝ) :
    Measurable (bernoulliPairRelease n ε δ) := by
  let g : Dataset CentralScalarRecord n × BernoulliPairSeed n ≃ᵐ
      (Dataset CentralScalarRecord n × ℝ) ⊕
        (Dataset CentralScalarRecord n × FederatedOptionalAdditiveSeed n) :=
    MeasurableEquiv.prodSumDistrib _ _ _
  have he : bernoulliPairRelease n ε δ =
      ((Sum.elim (fun z => Sum.inl (federatedMultiplicativeSeedMap pairClip 1 ε 1 z))
        (fun z => Sum.inr (federatedOptionalAdditiveSeedMap pairRounding δ 1 z))) ∘ g) := by
    funext z
    rcases z with ⟨x, a|b⟩ <;> rfl
  rw [he]
  exact ((measurable_inl.comp (federatedMultiplicativeSeedMap_measurable pairClip
    pairClip_measurable 1 ε 1)).sumElim
    (measurable_inr.comp (federatedOptionalAdditiveSeedMap_measurable pairRounding
      pairRounding_measurable δ 1))).comp g.measurable

private theorem bernoulliPairRelease_seedMap (n : ℕ) (ε δ : ℝ) (S : Dataset CentralScalarRecord n) :
    (bernoulliPairSeed n δ : Measure _).map (fun z => bernoulliPairRelease n ε δ (S,z)) =
      fairTaggedMeasure ((bernoulliPairPureBranch n ε).kernel S) (pairAddKernel n δ S) := by
  let f (z : BernoulliPairSeed n) := bernoulliPairRelease n ε δ (S,z)
  have hf : Measurable f := (bernoulliPairRelease_measurable n ε δ).comp
    (measurable_const.prodMk measurable_id)
  change (fairTaggedMeasure standardLaplaceLaw
    (federatedOptionalAdditiveSeedLaw n δ 1 : Measure _)).map f = _
  unfold fairTaggedMeasure
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_add _ _ hf, Measure.map_map hf measurable_inl,
    Measure.map_map hf measurable_inr]
  have hL : f ∘ Sum.inl = Sum.inl ∘
      (fun z => federatedMultiplicativeSeedMap pairClip 1 ε 1 (S,z)) := rfl
  have hR : f ∘ Sum.inr = Sum.inr ∘
      (fun z => federatedOptionalAdditiveSeedMap pairRounding δ 1 (S,z)) := rfl
  have hML : Measurable (fun z : ℝ => federatedMultiplicativeSeedMap pairClip 1 ε 1 (S,z)) :=
    (federatedMultiplicativeSeedMap_measurable pairClip pairClip_measurable 1 ε 1).comp
      (measurable_const.prodMk measurable_id)
  have hMR : Measurable (fun z : FederatedOptionalAdditiveSeed n =>
      federatedOptionalAdditiveSeedMap pairRounding δ 1 (S,z)) :=
    (federatedOptionalAdditiveSeedMap_measurable pairRounding pairRounding_measurable δ 1).comp
      (measurable_const.prodMk measurable_id)
  rw [hL, hR, ← Measure.map_map measurable_inl hML, ← Measure.map_map measurable_inr hMR,
    federatedMultiplicativeSeedMap_law pairClip pairClip_measurable, bernoulliPairPureBranch,
    pairAddKernel, FederatedProtocol.parallelLocalKernel_apply]

/-- The full tagged branch report obeys both original budgets on bounded records. -/
theorem bernoulliPairRelease_private (n : ℕ) (hn : 0 < n) (ε δ : ℝ) (hε : 0 ≤ ε) :
    IsApproxDPKernel (FederatedProtocol.parallelLocalKernel (ι := Unit)
      (fun _ => bernoulliPairSeed n δ) (fun _ => bernoulliPairRelease n ε δ)
      (fun _ => bernoulliPairRelease_measurable n ε δ) ()) Adjacent ε δ := by
  intro S T hST A hA
  rw [FederatedProtocol.parallelLocalKernel_apply, FederatedProtocol.parallelLocalKernel_apply,
    bernoulliPairRelease_seedMap, bernoulliPairRelease_seedMap]
  have hL := bernoulliPairPureBranch_private hn hε S T hST _ (measurable_inl hA)
  have hR := pairAddKernel_private n δ S T hST _ (measurable_inr hA)
  simp only [approxDPDefect, ENNReal.ofReal_zero, add_zero] at hL
  simp only [approxDPFactor, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hR
  have hfac : (1:ℝ≥0∞) ≤ approxDPFactor ε := by
    unfold approxDPFactor
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  unfold fairTaggedMeasure
  simp only [Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    Measure.map_apply measurable_inl hA, Measure.map_apply measurable_inr hA]
  calc
    _ ≤ (1/2:ℝ≥0∞) * (approxDPFactor ε *
        (bernoulliPairPureBranch n ε).kernel T (Sum.inl ⁻¹' A) +
        (pairAddKernel n δ T (Sum.inr ⁻¹' A) + approxDPDefect δ)) :=
      mul_le_mul_right (add_le_add hL hR) _
    _ ≤ (1/2:ℝ≥0∞) * (approxDPFactor ε *
        ((bernoulliPairPureBranch n ε).kernel T (Sum.inl ⁻¹' A) +
          pairAddKernel n δ T (Sum.inr ⁻¹' A)) + approxDPDefect δ) := by
      apply mul_le_mul_right
      rw [← add_assoc, mul_add]
      exact add_le_add_left (add_le_add_right (le_mul_of_one_le_left' hfac) _) _
    _ ≤ _ := by
      rw [mul_add, mul_left_comm (1/2:ℝ≥0∞)]
      gcongr
      exact mul_le_of_le_one_left' (by norm_num)


/-- The actual kernel of the fair-tagged site report. -/
def bernoulliPairLocalKernel (n : ℕ) (ε δ : ℝ) :
    Kernel (Dataset CentralScalarRecord n) BernoulliPairMessage :=
  FederatedProtocol.parallelLocalKernel (ι := Unit) (fun _ => bernoulliPairSeed n δ)
    (fun _ => bernoulliPairRelease n ε δ) (fun _ => bernoulliPairRelease_measurable n ε δ) ()

instance (n : ℕ) (ε δ : ℝ) : IsMarkovKernel (bernoulliPairLocalKernel n ε δ) := by
  unfold bernoulliPairLocalKernel
  infer_instance

private theorem bernoulliPairLocalKernel_law (n : ℕ) (ε δ : ℝ) (p : Icc (0:ℝ) 1) :
    (bernoulliPairSample n p).bind (bernoulliPairLocalKernel n ε δ) =
      fairTaggedMeasure ((bernoulliPairSample n p).bind (bernoulliPairPureBranch n ε).kernel)
        ((bernoulliPairSample n p).bind (pairAddKernel n δ)) := by
  let P := bernoulliPairSample n p
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  have hseed (S : Dataset CentralScalarRecord n) :
      bernoulliPairLocalKernel n ε δ S =
        fairTaggedMeasure ((bernoulliPairPureBranch n ε).kernel S) (pairAddKernel n δ S) := by
    rw [bernoulliPairLocalKernel, FederatedProtocol.parallelLocalKernel_apply,
      bernoulliPairRelease_seedMap]
  simp_rw [hseed, fairTaggedMeasure, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    Measure.map_apply measurable_inl hA, Measure.map_apply measurable_inr hA]
  rw [lintegral_const_mul' _ _ (by norm_num),
    lintegral_add_left ((bernoulliPairPureBranch n ε).kernel.measurable_coe
      (measurable_inl hA)), Measure.bind_apply (measurable_inl hA) (Kernel.aemeasurable _),
    Measure.bind_apply (measurable_inr hA) (Kernel.aemeasurable _)]

/-- The contribution of a single site to the Bernoulli pair-separation profile. -/
def bernoulliPairSiteProfile (n : ℕ) (ε δ : ℝ) (p q : Icc (0:ℝ) 1) : ℝ :=
  let x := |p.val-q.val|
  federatedMultiplicativeWeight n ε * x^2 +
    min (federatedFisherWeight n δ * x^2) (federatedTransportWeight n δ * x)

theorem bernoulliPairSiteProfile_nonneg (n : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (p q : Icc (0:ℝ) 1) : 0 ≤ bernoulliPairSiteProfile n ε δ p q := by
  unfold bernoulliPairSiteProfile federatedMultiplicativeWeight federatedFisherWeight
    federatedTransportWeight
  exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (le_min zero_le_one (by positivity))) (sq_nonneg _))
    (le_min (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (le_min zero_le_one (mul_nonneg hδ (Real.sqrt_nonneg _)))) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) (abs_nonneg _)))

/-- Both weights are obtained by one actual site release simultaneously
over the whole parameter interval, including its two ends. -/
theorem bernoulliPairLocalKernel_separates :
    ∃ c > (0:ℝ), c ≤ 1 ∧ ∀ (n : ℕ), 0 < n → ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → δ ≤ 1 →
      ∀ p q : Icc (0:ℝ) 1,
      c * min 1 (bernoulliPairSiteProfile n ε δ p q) ≤
        squaredHellinger ((bernoulliPairSample n p).bind (bernoulliPairLocalKernel n ε δ))
          ((bernoulliPairSample n q).bind (bernoulliPairLocalKernel n ε δ)) := by
  obtain ⟨c,hc,ha⟩ := bernoulliPairAdditiveBranch_separates
  let k := min (1/133 : ℝ) c
  have hk : 0 < k := lt_min (by norm_num) hc
  refine ⟨k/2, by positivity, by have h : k ≤ 1/133 := min_le_left _ _; linarith, ?_⟩
  intro n hn ε δ hε hδ hδ' p q
  rw [bernoulliPairLocalKernel_law, bernoulliPairLocalKernel_law, squaredHellinger_fairTaggedMeasure]
  let x := |p.val-q.val|
  let b := federatedMultiplicativeWeight n ε * x^2
  let a := min (federatedFisherWeight n δ * x^2) (federatedTransportWeight n δ * x)
  have hb : 0 ≤ b := by
    unfold b federatedMultiplicativeWeight
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_min zero_le_one (by positivity))) (sq_nonneg _)
  have ha₀ : 0 ≤ a := by
    unfold a federatedFisherWeight federatedTransportWeight x
    exact le_min (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (le_min zero_le_one (mul_nonneg hδ (Real.sqrt_nonneg _)))) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) (abs_nonneg _))
  have hl := (mul_le_mul_of_nonneg_right (min_le_left (1/133 : ℝ) c)
    (le_min zero_le_one hb)).trans (bernoulliPairPureBranch_separates hn ε hε p q)
  have hr := (mul_le_mul_of_nonneg_right (min_le_right (1/133 : ℝ) c)
    (le_min zero_le_one ha₀)).trans (ha n hn δ hδ hδ' p q)
  have hmin : min 1 (b+a) ≤ min 1 b + min 1 a := by
    by_cases h : b ≤ 1
    · by_cases h' : a ≤ 1
      · rw [min_eq_right h, min_eq_right h']
        exact min_le_right _ _
      · rw [min_eq_right h, min_eq_left (le_of_not_ge h')]
        exact (min_le_left _ _).trans (by linarith only [hb])
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (by linarith only [le_min zero_le_one ha₀])
  have hM := mul_le_mul_of_nonneg_left hmin hk.le
  change k/2 * min 1 (b+a) ≤ _
  change k * min 1 b ≤ _ at hl
  change k * min 1 a ≤ _ at hr
  nlinarith only [hl,hr,hM]

end FormalDP
