import FormalDP.Papers.FiniteSample.VectorMean
import FormalDP.PrivateStatistics.RandomCopyPrivacy
import FormalDP.Probability.Counts
import Mathlib.InformationTheory.Hamming

/-! Finite population packings for the sign-cube mean. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FormalDP

/-- Mapping signs to their Euclidean coordinates converts the Hamming
distance to one quarter of the squared Euclidean distance. -/
theorem vectorSignRecordValue_sq_dist {d : ℕ} (u v : VectorSignRecord d) :
    dist (vectorSignRecordValue u) (vectorSignRecordValue v) ^ 2 =
      4 * (hammingDist u v : ℝ) := by
  classical
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  have h (i : Fin d) : ‖(vectorSignRecordValue u - vectorSignRecordValue v) i‖ ^ 2 =
      if u i ≠ v i then (4 : ℝ) else 0 := by
    rw [PiLp.sub_apply, vectorSignRecordValue_apply, vectorSignRecordValue_apply, Real.norm_eq_abs]
    cases hu : u i <;> cases hv : v i <;> norm_num
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hammingDist, mul_comm]

/-- A separated packing of actual iid one-rare-record populations yields a
minimax lower bound for every globally private estimator. -/
theorem vectorMeanMinimaxRisk_rareRecordPacking {X J : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype J] [Nonempty J] {d n : ℕ}
    (f : X → E d) (u : J → X) (v : X) (p : Set.Icc (0 : ℝ) 1) {s ε δ : ℝ}
    (hs : 0 ≤ s) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hsep : Pairwise (fun i j => s ≤ dist (f (u i)) (f (u j))))
    (hbudget : (1 + (p : ℝ) * (Real.exp ε - 1)) ^ n / (Fintype.card J : ℝ) +
      (if ε = 0 then (n : ℝ) * (p : ℝ) * δ
       else δ * ((1 + (p : ℝ) * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1)) ≤ 1 / 2) :
    ENNReal.ofReal (((p : ℝ) * s) ^ 2 / 8) ≤ vectorMeanMinimaxRisk f n ε δ := by
  classical
  unfold vectorMeanMinimaxRisk approxDPMinimaxRisk
  refine le_iInf fun M => ?_
  let P (j : J) : ProbabilityMeasure X := ⟨bernoulliMeasure (u j) v p, inferInstance⟩
  let m (j : J) := ∫ x, f x ∂(P j : Measure X)
  let r := (p : ℝ) * s / 2
  have hr : 0 ≤ r := div_nonneg (mul_nonneg p.property.1 hs) (by norm_num)
  have hm (j : J) : m j = (p : ℝ) • f (u j) + (1 - (p : ℝ)) • f v :=
    integral_bernoulliMeasure (u j) v p f
  let B (j : J) := Metric.ball (m j) r
  have hB (j : J) : MeasurableSet (B j) := Metric.isOpen_ball.measurableSet
  have hdisj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun z hzi hzj => ?_
    have hd : 2 * r ≤ dist (m i) (m j) := by
      rw [hm, hm, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg p.property.1, ← dist_eq_norm]
      have h := mul_le_mul_of_nonneg_left (hsep hij) p.property.1
      dsimp [r]
      linarith
    exact (not_lt_of_ge hd) ((dist_triangle_left (m i) (m j) z).trans_lt
      (show dist z (m i) + dist z (m j) < 2 * r from by
        have hi := Metric.mem_ball.mp hzi
        have hj := Metric.mem_ball.mp hzj
        linarith))
  let Q (j : J) := iidOutputLaw M.val (P j : Measure X)
  have hQ (j : J) : IsProbabilityMeasure (Q j) := by dsimp [Q]; infer_instance
  have hsuccess : (∑ j, (Q j).real (B j)) / (Fintype.card J : ℝ) ≤ 1 / 2 :=
    (iid_bernoulli_private_label_recovery_le M.val M.property hε hδ p u v B hB hdisj).trans hbudget
  have hcard : (0 : ℝ) < Fintype.card J := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  have hsum : ∑ j, (Q j).real (B j) ≤ ∑ _ : J, (1 / 2 : ℝ) := by
    have h := (div_le_iff₀ hcard).1 hsuccess
    simpa [nsmul_eq_mul, mul_comm] using h
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  have hfail : (1 / 2 : ℝ) ≤ (Q j).real (B j)ᶜ := by
    have hb := measureReal_add_measureReal_compl (μ := Q j) (hB j)
    rw [probReal_univ] at hb
    linarith
  have hb : (B j)ᶜ ⊆ {z | ENNReal.ofReal (r ^ 2) ≤ metricSquaredLoss (m j) z} := by
    intro z hz
    change ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (dist z (m j) ^ 2)
    apply ENNReal.ofReal_le_ofReal
    apply (sq_le_sq₀ hr dist_nonneg).2
    exact le_of_not_gt hz
  have hprob : ENNReal.ofReal (1 / 2) ≤ Q j ((B j)ᶜ) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hfail
  have hint : ENNReal.ofReal (r ^ 2) * Q j ((B j)ᶜ) ≤
      ∫⁻ z, metricSquaredLoss (m j) z ∂Q j :=
    (mul_le_mul_right (measure_mono hb) _).trans
      (mul_meas_ge_le_lintegral (μ := Q j) (measurable_metricSquaredLoss _) _)
  have h : ENNReal.ofReal (((p : ℝ) * s) ^ 2 / 8) ≤
      ∫⁻ z, metricSquaredLoss (m j) z ∂Q j := by
    refine le_trans ?_ hint
    calc
      _ = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        dsimp [r]
        ring
      _ ≤ _ := mul_le_mul_right hprob _
  rw [← mechanismRisk_iidOutputLaw _ _ _ (measurable_metricSquaredLoss _)] at h
  apply h.trans
  have hj := le_worstCaseQuadraticRisk (fun P : ProbabilityMeasure X => (P : Measure X))
    (fun P => ∫ a, f a ∂(P : Measure X)) M.val (ContinuousLinearMap.id ℝ (E d))
    Set.univ (P j) (Set.mem_univ _)
  unfold iidQuadraticRisk quadraticRisk at hj
  have hl : metricSquaredLoss (m j) =
      quadraticLoss (ContinuousLinearMap.id ℝ (E d)) (m j) := by
    funext z
    rw [metricSquaredLoss, dist_eq_norm, quadraticLoss]
    simp
  rw [hl]
  exact hj

private def signHammingBall {d : ℕ} (v : VectorSignRecord d) : Finset (VectorSignRecord d) :=
  Finset.univ.filter (fun u => (hammingDist u v : ℝ) < (d : ℝ) / 4)

private theorem signHammingBall_card_eq {d : ℕ} (v : VectorSignRecord d) :
    (signHammingBall v).card = (signHammingBall (fun _ => false : VectorSignRecord d)).card := by
  classical
  let f (u : VectorSignRecord d) : VectorSignRecord d := fun i => (u i).xor (v i)
  have hf : Function.Involutive f := by
    intro u
    funext i
    dsimp [f]
    cases u i <;> cases v i <;> rfl
  have hd (u : VectorSignRecord d) : hammingDist (f u) (fun _ => false) = hammingDist u v := by
    unfold hammingDist
    congr 1
    apply Finset.filter_congr
    intro i _
    dsimp [f]
    cases u i <;> cases v i <;> decide
  have he : (signHammingBall v).image f = signHammingBall (fun _ => false) := by
    ext u
    simp only [Finset.mem_image, signHammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [hd]
    · intro hu
      exact ⟨f u, by rwa [← hd (f u), hf u], hf u⟩
  rw [← he, Finset.card_image_of_injective _ hf.injective]

private theorem signHammingBall_card_le {d : ℕ} (hd : 0 < d) (v : VectorSignRecord d) :
    ((signHammingBall v).card : ℝ) * (1 / 2 : ℝ) ^ d ≤ Real.exp (-(d : ℝ) / 8) := by
  rw [signHammingBall_card_eq v]
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let P := bernoulliMeasure true false p
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have he : P.real {true} = 1 / 2 := by
    rw [measureReal_def, show P = bernoulliMeasure true false p from rfl,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp),
      ENNReal.coe_toReal, unitInterval.coe_toNNReal]
  have hs : HasSubgaussianMGF
      (fun c : DatasetCountProfile Bool d => (c.val true : ℝ) - (d : ℝ) / 2)
      ((d : ℝ≥0) / 4) (iidCountLaw P d) := by
    simpa [he, div_eq_mul_inv] using iidCountLaw_subgaussian P d true
  have ht := hs.neg.measure_ge_le (show 0 ≤ (d : ℝ) / 4 by positivity)
  have hco : (0 : ℝ) < d := by exact_mod_cast hd
  have hexp : -((d : ℝ) / 4) ^ 2 / (2 * ((d : ℝ≥0) / 4 : ℝ≥0)) = -(d : ℝ) / 8 := by
    push_cast
    field_simp; norm_num
  rw [hexp] at ht
  let A := signHammingBall (fun _ => false : VectorSignRecord d)
  have hcard : (A.card : ℝ) * (1 / 2 : ℝ) ^ d = (iidLaw P d).real (A : Set (VectorSignRecord d)) := by
    rw [← sum_measureReal_singleton]
    have hp (u : VectorSignRecord d) : (iidLaw P d).real {u} = (1 / 2 : ℝ) ^ d := by
      change (bernoulliSampleLaw d p {u}).toReal = _
      rw [bernoulliSampleLaw_singleton, ENNReal.toReal_ofReal (by
          exact mul_nonneg (pow_nonneg p.property.1 _) (pow_nonneg (sub_nonneg.mpr p.property.2) _))]
      change (1 / 2 : ℝ) ^ (bernoulliPositiveCount u).val *
        (1 - 1 / 2 : ℝ) ^ (d - (bernoulliPositiveCount u).val) = _
      rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add,
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (bernoulliPositiveCount u).isLt)]
    simp [hp, nsmul_eq_mul]
  rw [hcard]
  let C := {c : DatasetCountProfile Bool d |
    (d : ℝ) / 4 ≤ -((c.val true : ℝ) - (d : ℝ) / 2)}
  have hsubset : (A : Set (VectorSignRecord d)) ⊆ datasetCountProfile ⁻¹' C := by
    intro u hu
    have hp : hammingDist u (fun _ => false) = datasetCounts u true := by
      simp [hammingDist, datasetCounts, Fintype.card_subtype, Bool.not_eq_false]
    have hh := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    rw [hp] at hh
    change (d : ℝ) / 4 ≤ -((datasetCounts u true : ℝ) - (d : ℝ) / 2)
    linarith
  refine (measureReal_mono hsubset (measure_ne_top _ _)).trans ?_
  have hC : MeasurableSet C := Set.toFinite C |>.measurableSet
  rw [measureReal_def, ← Measure.map_apply (measurable_of_finite datasetCountProfile) hC]
  exact ht

/-- An exponentially large finite packing at a quarter of the sign-cube
Hamming diameter, obtained from a maximal separated set and the fair-sign tail. -/
theorem exists_vectorSignHammingPacking (d : ℕ) (hd : 0 < d) :
    ∃ s : Finset (VectorSignRecord d), Real.exp ((d : ℝ) / 8) ≤ (s.card : ℝ) ∧
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (d : ℝ) / 4 ≤ (hammingDist u v : ℝ) := by
  classical
  let good (s : Finset (VectorSignRecord d)) := ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
    (d : ℝ) / 4 ≤ (hammingDist u v : ℝ)
  let points : Finset (Finset (VectorSignRecord d)) := Finset.univ.powerset.filter good
  have hp : points.Nonempty := ⟨∅, by simp [points, good]⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image points Finset.card hp
  have hsep : good s := (Finset.mem_filter.mp hs).2
  have hcover : (Finset.univ : Finset (VectorSignRecord d)) = s.biUnion signHammingBall := by
    apply Finset.Subset.antisymm _ (Finset.subset_univ _)
    intro u _
    apply Finset.mem_biUnion.mpr
    by_contra! h
    have hu : u ∉ s := by
      intro hu
      have := h u hu
      simp [signHammingBall, hammingDist_self, show (0 : ℝ) < (d : ℝ) / 4 by positivity] at this
    have hg : good (insert u s) := by
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact (hab rfl).elim
        · have h' := h b hb
          simpa [signHammingBall, not_lt] using h'
      · rcases hb with rfl | hb
        · have h' := h a ha
          simpa [signHammingBall, not_lt, hammingDist_comm b a] using h'
        · exact hsep a ha b hb hab
    have hcontra := hmax (insert u s) (by simp [points, hg])
    rw [Finset.card_insert_of_notMem hu] at hcontra
    omega
  have hsum : ((2 : ℝ) ^ d : ℝ) ≤ ∑ v ∈ s, ((signHammingBall v).card : ℝ) := by
    have hh := (Finset.card_biUnion_le (s := s) (t := signHammingBall))
    rw [← hcover] at hh
    have hc : Fintype.card (VectorSignRecord d) = 2 ^ d := by
      rw [Fintype.card_pi]
      simp
    rw [Finset.card_univ, hc] at hh
    exact_mod_cast hh
  have hbound := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (1 / 2 : ℝ) ^ d)
  rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, Finset.sum_mul] at hbound
  have h := hbound.trans (Finset.sum_le_sum fun v _ => signHammingBall_card_le hd v)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  refine ⟨s, ?_, hsep⟩
  rw [show Real.exp ((d : ℝ) / 8) = (Real.exp (-(d : ℝ) / 8))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2 (by simpa [mul_comm] using h)

/-- Pure privacy gives the cubic sign-cube rate via a single rare record.
The transport proof supplies the same order in the remaining bounded dimensions. -/
theorem vectorSignMinimaxRisk_pure_packing_lower (d n : ℕ) (hd : 0 < d)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let B := max (d : ℝ) (vectorMeanPrivacyScale n ε 0)
    ENNReal.ofReal ((d : ℝ) ^ 3 / (16384 * B ^ 2)) ≤ vectorSignMinimaxRisk d n ε 0 := by
  classical
  dsimp
  let A := vectorMeanPrivacyScale n ε 0
  let B := max (d : ℝ) A
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdB : (d : ℝ) ≤ B := le_max_left _ _
  have hAB : A ≤ B := le_max_right _ _
  have hB : 0 < B := hdR.trans_le hdB
  change ENNReal.ofReal ((d : ℝ) ^ 3 / (16384 * B ^ 2)) ≤ _
  by_cases hd16 : 16 ≤ d
  · obtain ⟨C, hcard, hsep⟩ := exists_vectorSignHammingPacking d hd
    let J := {u : VectorSignRecord d // u ∈ C}
    have hC : C.Nonempty := Finset.card_pos.1 (by
      by_contra! hn
      simp [Nat.le_zero.mp hn, (Real.exp_pos _).not_ge] at hcard)
    letI : Nonempty J := ⟨⟨hC.choose, hC.choose_spec⟩⟩
    have hJ : Real.exp ((d : ℝ) / 8) ≤ (Fintype.card J : ℝ) := by simpa [J] using hcard
    let p : Set.Icc (0 : ℝ) 1 :=
      ⟨(d : ℝ) / (16 * B), by positivity,
        (div_le_one₀ (by positivity)).2 (by linarith)⟩
    have hrate : (p : ℝ) * A ≤ (d : ℝ) / 16 := by
      apply (mul_le_mul_of_nonneg_left hAB p.property.1).trans_eq
      dsimp [p]
      field_simp
    let κ := Real.exp ε - 1
    have hκ : 0 ≤ κ := sub_nonneg.mpr (Real.one_le_exp hε)
    have hm : (1 + (p : ℝ) * κ) ^ n ≤ Real.exp ((d : ℝ) / 16) := by
      calc
        _ ≤ Real.exp ((p : ℝ) * κ) ^ n :=
          pow_le_pow_left₀ (by linarith [mul_nonneg p.property.1 hκ])
            (by simpa [add_comm] using Real.add_one_le_exp ((p : ℝ) * κ)) _
        _ = Real.exp ((p : ℝ) * A) := by
          rw [← Real.exp_nat_mul]
          congr 1
          simp [A, vectorMeanPrivacyScale, κ]
          ring
        _ ≤ _ := Real.exp_le_exp.mpr hrate
    have hbudget : (1 + (p : ℝ) * (Real.exp ε - 1)) ^ n / (Fintype.card J : ℝ) +
        (if ε = 0 then (n : ℝ) * (p : ℝ) * 0
          else 0 * ((1 + (p : ℝ) * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1)) ≤ 1 / 2 := by
      simp only [mul_zero, zero_mul, zero_div, ite_self, add_zero]
      have hcardpos : (0 : ℝ) < Fintype.card J := (Real.exp_pos _).trans_le hJ
      apply (div_le_iff₀ hcardpos).2
      have hd16' : (16 : ℝ) ≤ d := by exact_mod_cast hd16
      have h2 : 2 ≤ Real.exp ((d : ℝ) / 16) := by
        have h := Real.add_one_le_exp ((d : ℝ) / 16)
        linarith
      have hdecomp : Real.exp ((d : ℝ) / 8) =
          Real.exp ((d : ℝ) / 16) * Real.exp ((d : ℝ) / 16) := by rw [← Real.exp_add]; congr 1; ring
      have ht := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ((d : ℝ) / 16)).le
      rw [← hdecomp] at ht
      change (1 + (p : ℝ) * κ) ^ n ≤ _
      linarith
    have hdist : Pairwise (fun u v : J => Real.sqrt d ≤
        dist (vectorSignRecordValue u.val) (vectorSignRecordValue v.val)) := by
      intro u v huv
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg).mp
      rw [Real.sq_sqrt hdR.le, vectorSignRecordValue_sq_dist]
      have h := hsep u.val u.property v.val v.property (fun h => huv (Subtype.ext h))
      linarith
    refine le_trans ?_ (vectorMeanMinimaxRisk_rareRecordPacking vectorSignRecordValue
      Subtype.val (fun _ => false) p (Real.sqrt_nonneg _) hε le_rfl hdist hbudget)
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow, Real.sq_sqrt hdR.le]
    have hp : (p : ℝ) ^ 2 = (d : ℝ) ^ 2 / (256 * B ^ 2) := by
      dsimp [p]
      rw [div_pow, mul_pow]
      norm_num
    rw [hp]
    have hnon : 0 ≤ (d : ℝ) ^ 3 / (16384 * B ^ 2) := by positivity
    field_simp
    nlinarith [pow_nonneg hdR.le 3]
  · have ht := (vectorMinimaxRisk_transport_lower d n hd hε (δ := 0) le_rfl).1
    have hBd : max 1 A ≤ B := max_le (hd1.trans hdB) hAB
    have hBpos : 0 < max 1 A := zero_lt_one.trans_le (le_max_left _ _)
    have hd16' : (d : ℝ) ≤ 16 := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hd16))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ht
    have hsmall : (d : ℝ) ^ 2 ≤ 256 := by
      nlinarith [mul_nonneg hdR.le (sub_nonneg.mpr hd16')]
    calc
      _ = (d : ℝ) ^ 2 / 256 * ((d : ℝ) / (64 * B ^ 2)) := by ring
      _ ≤ 1 * ((d : ℝ) / (64 * B ^ 2)) :=
        mul_le_mul_of_nonneg_right ((div_le_one₀ (by norm_num)).2 hsmall) (by positivity)
      _ ≤ (d : ℝ) / (64 * max 1 A ^ 2) := by
        rw [one_mul]
        apply div_le_div_of_nonneg_left hdR.le (by positivity)
        exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hBpos.le hB.le).2 hBd) (by norm_num)

end FormalDP
end
