import FormalDP.Papers.FiniteSample.VectorEmpiricalMean
import FormalDP.Papers.FiniteSample.VectorEmpiricalMeanCalibration
import FormalDP.Papers.FiniteSample.VectorNoise
import FormalDP.Papers.FiniteSample.VectorMultiTypeRisk
import FormalDP.PrivateStatistics.FiniteLabelRecovery

/-! Product-population lower bounds for empirical-mean-only private releases. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

private theorem finiteLabel_uniform_recovery_of_comparison
    {Y J : Type*} [MeasurableSpace Y] [Fintype J] [Nonempty J] [DecidableEq J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {k : ℕ}
    (Q : (Fin k → J) → Measure Y) [∀ u, IsProbabilityMeasure (Q u)]
    {F D : ℝ≥0∞} (hF : F ≠ ⊤) (hD : D ≠ ⊤)
    (hpriv : ∀ u j a A, MeasurableSet A → Q (Function.update u j a) A ≤ F * Q u A + D)
    (decode : Y → Fin k → J) (hdecode : Measurable decode) (j : Fin k) :
    (∑ u, (Q u).real {y | decode y j = u j}) / (Fintype.card (Fin k → J) : ℝ) ≤
      F.toReal / (Fintype.card J : ℝ) + D.toReal := by
  classical
  apply uniform_finite_tuple_average_le j
  intro u
  let B (a : J) : Set Y := {y | decode y j = a}
  have hB (a : J) : MeasurableSet (B a) :=
    ((measurable_pi_apply j).comp hdecode) (measurableSet_singleton a)
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) B := by
    intro a _ b _ hab
    exact Set.disjoint_left.2 (fun y ha hb => hab (ha.symm.trans hb))
  have hsum : ∑ a, (Q u).real (B a) ≤ 1 := by
    simpa using sum_measureReal_le_measureReal_univ (μ := Q u) (fun a _ => hB a) hpair
  have hEach (a : J) : (Q (Function.update u j a)).real (B a) ≤
      F.toReal * (Q u).real (B a) + D.toReal := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
      ← ENNReal.toReal_add (ENNReal.mul_ne_top hF (measure_ne_top _ _)) hD]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hF (measure_ne_top _ _), hD⟩)
      (hpriv u j a (B a) (hB a))
  have hm : (0 : ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  have ha := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hEach a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at ha
  have hs : (∑ a, (Q (Function.update u j a)).real (B a)) ≤
      F.toReal + (Fintype.card J : ℝ) * D.toReal := by
    refine ha.trans ?_
    have ht := mul_le_mul_of_nonneg_left hsum (show 0 ≤ F.toReal from ENNReal.toReal_nonneg)
    simpa only [mul_one] using add_le_add ht (le_rfl (a := (Fintype.card J : ℝ) * D.toReal))
  apply (div_le_iff₀ hm).2
  change (∑ a, (Q (Function.update u j a)).real {y | decode y j = Function.update u j a j}) ≤ _
  simp_rw [Function.update_self]
  refine hs.trans_eq ?_
  field_simp

private theorem approxDPGeom_ne_top (f : ℝ≥0∞) (hf : f ≠ ⊤) (m : ℕ) :
    approxDPGeom f m ≠ ⊤ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [approxDPGeom_succ, ENNReal.add_ne_top]
    exact ⟨ENNReal.mul_ne_top hf ih, ENNReal.one_ne_top⟩

/-- For every mean-only private mechanism, a packed product sign population
attains this lower bound when the explicit group privacy recovery budget
is at most 1 minus the claimed per-label error. -/
theorem exists_vectorEmpiricalMean_productRisk_ge_of_packing
    (d n k m : ℕ) (hd : 0 < d) (hn : 0 < n) (hk : 0 < k) (hm : 0 < m)
    (hsize : 2 * (k : ℝ) * Real.log m < (d : ℝ) / 1152)
    {h e ε δ : ℝ} (hh : 0 < h) (hcap : h * (10 * Real.sqrt (k : ℝ)) ≤ 1 / 2)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hbudget : let r := ⌈16 * (n : ℝ) * h⌉₊
      (approxDPFactor ε ^ r).toReal / (m : ℝ) +
        (approxDPDefect δ * approxDPGeom (approxDPFactor ε) r).toReal ≤ 1 - e)
    (M : Mechanism (VectorSignRecord d) (E d) n) (hM : IsApproxDP M ε δ)
    (hMe : IsVectorEmpiricalMeanRelease vectorSignRecordValue M) :
    ∃ θ : Fin d → ℝ, (∀ i, |θ i| ≤ 1 / 2) ∧
      ENNReal.ofReal ((d : ℝ) * h ^ 2 * (k : ℝ) * e / 192) ≤
        mechanismRisk M (iidLaw (vectorScoreRowLaw θ) n)
          (metricSquaredLoss (WithLp.toLp 2 θ : E d)) := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let U := Fin k → Fin m
  obtain ⟨θ, hθ, hstep, hsep⟩ := exists_clippedVectorSign_packing d k m hd hk hm hsize hh hcap
  obtain ⟨K, _, hK⟩ := hMe
  let Q (u : U) := vectorSignProductReleaseLaw M (θ u)
  letI (u : U) : IsProbabilityMeasure (Q u) :=
    iidOutputLaw_isProbability M (vectorScoreRowLaw (θ u))
  let μ (u : U) : E d := WithLp.toLp 2 (θ u)
  let C := (d : ℝ) * h ^ 2 / 192
  have hC : 0 ≤ C := by positivity
  let r := ⌈16 * (n : ℝ) * h⌉₊
  let f := approxDPFactor ε
  let F := f ^ r
  let D := approxDPDefect δ * approxDPGeom f r
  have hf : f ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF : F ≠ ⊤ := ENNReal.pow_ne_top hf
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (approxDPGeom_ne_top f hf r)
  have hpriv (u : U) (j : Fin k) (a : Fin m) (A : Set (E d)) (hA : MeasurableSet A) :
      Q (Function.update u j a) A ≤ F * Q u A + D := by
    have he : 8 * (n : ℝ) * (2 * h) = 16 * (n : ℝ) * h := by ring
    have hz := vectorSignProductReleaseLaw_groupPrivacy_ceil hn M K hK hε hδ hM
      (θ (Function.update u j a)) (θ u) (hθ _) (hθ _) (hstep u j a) A hA
    dsimp only at hz
    rwa [he] at hz
  have hsep' (u v : U) : 4 * C * (hammingDist u v : ℝ) ≤ ‖μ u - μ v‖ ^ 2 := by
    convert hsep u v using 1
    dsimp [C]
    ring
  obtain ⟨u, hu⟩ := exists_metricSquaredLoss_lower_of_uniform_recovery μ Q hC hsep' (e := e)
    (fun decode hd j => (finiteLabel_uniform_recovery_of_comparison Q hF hD hpriv decode hd j).trans
      (by rw [Fintype.card_fin]; exact hbudget))
  refine ⟨θ u, hθ u, ?_⟩
  have he : C * (k : ℝ) * e = (d : ℝ) * h ^ 2 * (k : ℝ) * e / 192 := by dsimp [C]; ring
  rw [he] at hu
  change _ ≤ ∫⁻ z, metricSquaredLoss (WithLp.toLp 2 (θ u)) z
    ∂iidOutputLaw M (vectorScoreRowLaw (θ u)) at hu
  rwa [← mechanismRisk_iidOutputLaw _ _ _ (measurable_metricSquaredLoss _)] at hu

/-- The finite product-population packing bound also lower-bounds the
restricted minimax risk over the full sign cube. -/
theorem vectorSignEmpiricalMeanMinimaxRisk_clippedPacking_lower
    (d n k m : ℕ) (hd : 0 < d) (hn : 0 < n) (hk : 0 < k) (hm : 0 < m)
    (hsize : 2 * (k : ℝ) * Real.log m < (d : ℝ) / 1152)
    {h e ε δ : ℝ} (hh : 0 < h) (hcap : h * (10 * Real.sqrt (k : ℝ)) ≤ 1 / 2)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hbudget : let r := ⌈16 * (n : ℝ) * h⌉₊
      (approxDPFactor ε ^ r).toReal / (m : ℝ) +
        (approxDPDefect δ * approxDPGeom (approxDPFactor ε) r).toReal ≤ 1 - e) :
    ENNReal.ofReal ((d : ℝ) * h ^ 2 * (k : ℝ) * e / 192) ≤
      vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ := by
  unfold vectorEmpiricalMeanMinimaxRisk constrainedMinimaxRisk
  refine le_iInf fun W => ?_
  obtain ⟨θ, hθ, hR⟩ := exists_vectorEmpiricalMean_productRisk_ge_of_packing
    d n k m hd hn hk hm hsize hh hcap hε hδ hbudget W.val W.property.1 W.property.2
  apply hR.trans
  let P : ProbabilityMeasure (VectorSignRecord d) := ⟨vectorScoreRowLaw θ, inferInstance⟩
  have hr := le_worstCaseQuadraticRisk
    (fun P : ProbabilityMeasure (VectorSignRecord d) => (P : Measure (VectorSignRecord d)))
    (fun P => ∫ a, vectorSignRecordValue a ∂(P : Measure (VectorSignRecord d)))
    W.val (ContinuousLinearMap.id ℝ (E d)) Set.univ P (Set.mem_univ _)
  unfold iidQuadraticRisk quadraticRisk at hr
  dsimp only at hr
  have he := vectorScoreRowLaw_mean θ (fun j => (hθ j).trans (by norm_num))
  change (∫ a, vectorSignRecordValue a ∂(P : Measure (VectorSignRecord d))) =
    (WithLp.toLp 2 θ : E d) at he
  rwa [he, show quadraticLoss (ContinuousLinearMap.id ℝ (E d)) (WithLp.toLp 2 θ) =
      metricSquaredLoss (WithLp.toLp 2 θ) by
    funext z
    simp [metricSquaredLoss, dist_eq_norm, quadraticLoss]] at hr

private theorem vectorEmpiricalMeanMinimaxRisk_scaled_embedding
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {d n : ℕ}
    (f : X → E d) (g : Y → E d) (hg : Measurable g) (u : X → Y) (hu : Measurable u)
    {s ε δ : ℝ} (hs : 0 < s) (hfg : ∀ x, g (u x) = s • f x)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ENNReal.ofReal (s ^ 2) * vectorEmpiricalMeanMinimaxRisk f n ε δ ≤
      vectorEmpiricalMeanMinimaxRisk g n ε δ := by
  let e (P : ProbabilityMeasure X) := P.map hu.aemeasurable
  have hmap (P : ProbabilityMeasure X) : (P : Measure X).map u = (e P : Measure Y) := rfl
  have htarget (P : ProbabilityMeasure X) :
      (∫ y, g y ∂(e P : Measure Y)) = s • ∫ x, f x ∂(P : Measure X) := by
    rw [← hmap, integral_map hu.aemeasurable hg.aestronglyMeasurable]
    simp_rw [hfg, integral_smul]
  let c := ENNReal.ofReal (s ^ 2)
  unfold vectorEmpiricalMeanMinimaxRisk constrainedMinimaxRisk
  apply le_iInf
  intro W
  let K := W.val
  let F : E d → E d := fun z => s⁻¹ • z
  have hF : Measurable F := by dsimp [F]; fun_prop
  let N := (K.mapRecords u hu).postprocess F hF
  have hN : IsApproxDP N ε δ :=
    (K.mapRecords_isApproxDP u hu hε hδ W.property.1).postprocess _ F hF
  have hNmean : IsVectorEmpiricalMeanRelease f N := by
    obtain ⟨Kmean, hMK, hKmean⟩ := W.property.2
    letI := hMK
    let J := (Kmean.comap (fun z : E d => s • z) (by fun_prop)).map F
    have hJ : IsMarkovKernel J := Kernel.IsMarkovKernel.map _ hF
    refine ⟨J, hJ, fun S => ?_⟩
    have he : boundedVectorMean g n (fun i => u (S i)) = s • boundedVectorMean f n S := by
      unfold boundedVectorMean
      simp_rw [hfg, ← Finset.smul_sum, smul_smul]
      rw [mul_comm (n : ℝ)⁻¹ s]
    have hKN : N.kernel S = (K.kernel (fun i => u (S i))).map F := by
      exact Mechanism.postprocess_apply _ _ _ _
    unfold J
    rw [hKN, hKmean, he, Kernel.map_apply _ hF, Kernel.comap_apply]
  have hNbound := constrainedMinimaxRisk_le (fun P : ProbabilityMeasure X => (P : Measure X))
    (fun P => ∫ x, f x ∂(P : Measure X)) n
    (fun M => IsApproxDP M ε δ ∧ IsVectorEmpiricalMeanRelease f M)
    N ⟨hN, hNmean⟩ (ContinuousLinearMap.id ℝ (E d)) Set.univ
  refine (mul_le_mul_right hNbound c).trans ?_
  rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
  apply iSup_le
  intro P
  have hloss (z : E d) :
      c * quadraticLoss (ContinuousLinearMap.id ℝ (E d)) (∫ x, f x ∂(P.val : Measure X)) (F z) ≤
        quadraticLoss (ContinuousLinearMap.id ℝ (E d)) (∫ y, g y ∂(e P.val : Measure Y)) z := by
    have hquad (x y : E d) : quadraticLoss (ContinuousLinearMap.id ℝ (E d)) x y =
        ENNReal.ofReal (‖y - x‖ ^ 2) := by simp [quadraticLoss]
    rw [htarget, hquad, hquad, ← ENNReal.ofReal_mul (sq_nonneg s)]
    apply ENNReal.ofReal_le_ofReal
    have hz : s • (F z - ∫ x, f x ∂(P.val : Measure X)) = z - s • ∫ x, f x ∂(P.val : Measure X) := by
      rw [smul_sub, show F z = s⁻¹ • z from rfl, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [← hz, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
  have hr := quadraticRisk_mapRecords_postprocess_le K (P.val : Measure X) u hu F hF
    (ContinuousLinearMap.id ℝ (E d)) (ContinuousLinearMap.id ℝ (E d))
    (∫ x, f x ∂(P.val : Measure X)) (∫ y, g y ∂(e P.val : Measure Y)) c hloss
  rw [hmap] at hr
  have hT := le_worstCaseQuadraticRisk
    (fun R : ProbabilityMeasure Y => (R : Measure Y))
    (fun R : ProbabilityMeasure Y => ∫ y, g y ∂(R : Measure Y))
    K (ContinuousLinearMap.id ℝ (E d)) Set.univ (e P.val) (Set.mem_univ _)
  exact hr.trans hT

/-- Embedding the sign cube in the bounded cube preserves the empirical-mean
restriction and the squared loss. -/
theorem vectorSignEmpiricalMeanMinimaxRisk_le_cube (d n : ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ ≤
      vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ := by
  let u (x : VectorSignRecord d) : VectorCubeRecord d :=
    ⟨vectorSignRecordValue x, fun j => (vectorSignRecordValue_abs x j).le⟩
  simpa using vectorEmpiricalMeanMinimaxRisk_scaled_embedding (n := n)
    vectorSignRecordValue Subtype.val measurable_subtype_coe u (measurable_of_finite u)
      zero_lt_one (fun x => by simp [u]) hε hδ

/-- Scaling the sign cube into the unit ball preserves the empirical-mean
restriction and divides the squared loss by dimension. -/
theorem vectorSignEmpiricalMeanMinimaxRisk_scaled_le_ball (d n : ℕ) (hd : 0 < d)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (d : ℝ≥0∞)⁻¹ * vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ ≤
      vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hdR
  let s := (Real.sqrt (d : ℝ))⁻¹
  let u (x : VectorSignRecord d) : VectorBallRecord d := ⟨s • vectorSignRecordValue x, by
    rw [norm_smul, vectorSignRecordValue_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (inv_mul_cancel₀ hs.ne').le⟩
  have h := vectorEmpiricalMeanMinimaxRisk_scaled_embedding (n := n) vectorSignRecordValue Subtype.val
    measurable_subtype_coe u (measurable_of_finite u) (inv_pos.mpr hs) (fun _ => rfl) hε hδ
  have hscale : ENNReal.ofReal (s ^ 2) = (d : ℝ≥0∞)⁻¹ := by
    rw [show s ^ 2 = (d : ℝ)⁻¹ by dsimp [s]; rw [inv_pow, Real.sq_sqrt hdR.le],
      ENNReal.ofReal_inv_of_pos hdR, ENNReal.ofReal_natCast]
  rw [hscale] at h
  exact h

/-- The full matching logarithmic rates of the empirical-mean restriction
on the sign cube, bounded cube, and unit ball. -/
theorem vectorEmpiricalMeanMinimaxRisk_logRate {δbar : ℝ}
    (hδbar : 0 ≤ δbar) (hδbar1 : δbar < 1) :
    ∃ c > (0 : ℝ), ∀ d n : ℕ, 0 < d → 0 < n → ∀ ε δ : ℝ,
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ ≤ δbar → 0 < vectorMeanPrivacyScale n ε δ →
      let a := min 1 (1 / (n : ℝ) + (d : ℝ) * vectorMeanPrivacyLog d ε δ /
        vectorMeanPrivacyScale n ε δ ^ 2)
      let Rs := vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ
      let Rc := vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ
      let Rb := vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ
      (ENNReal.ofReal (c * d * a) ≤ Rs ∧ Rs ≤ ENNReal.ofReal (2048 * d * a)) ∧
      (ENNReal.ofReal (c * d * a) ≤ Rc ∧ Rc ≤ ENNReal.ofReal (2048 * d * a)) ∧
      (ENNReal.ofReal (c * a) ≤ Rb ∧ Rb ≤ ENNReal.ofReal (2048 * a)) := by
  obtain ⟨D, hD, C, hC, hpack⟩ := exists_empiricalMeanPacking_parameters hδbar hδbar1
  let c₀ := min C (1 / (64 * (D : ℝ) ^ 2))
  let c := c₀ / 2
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hc₀ : 0 < c₀ := lt_min hC (by positivity)
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro d n hd hn ε δ hε hε1 hδ hδmax hL
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let t := (d : ℝ) * J / L ^ 2
  let s := 1 / (n : ℝ)
  let a := min 1 (s + t)
  let S := vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hJ₁ : 0 ≤ J := by
    unfold J vectorMeanPrivacyLog
    split_ifs
    · positivity
    · exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
  have hJd : J ≤ d := by
    unfold J vectorMeanPrivacyLog
    split_ifs <;> first | exact le_rfl | exact min_le_left _ _
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hc₀₁ : c₀ ≤ 1 / 64 := (min_le_right _ _).trans (by
    have h := (sq_le_sq₀ zero_le_one (zero_le_one.trans hD₁)).2 hD₁
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64)
    nlinarith only [h])
  have hRsam : ENNReal.ofReal (c₀ * d * s) ≤ S := by
    have h := (vectorSignMinimaxRisk_sampling_lower d n hn ε δ).trans
      (vectorMeanMinimaxRisk_le_empiricalMean vectorSignRecordValue n ε δ)
    apply (ENNReal.ofReal_le_ofReal ?_).trans h
    have hl := mul_le_mul_of_nonneg_right hc₀₁ (show 0 ≤ (d : ℝ) * s by positivity)
    calc
      _ = c₀ * ((d : ℝ) * s) := by ring
      _ ≤ (1 / 64) * ((d : ℝ) * s) := hl
      _ = _ := by dsimp [s]; ring
  have hRpri : ENNReal.ofReal (c₀ * d * min 1 t) ≤ S := by
    by_cases hdim : D ≤ d
    · obtain ⟨k, M, h, hk, hM, hh, hsize, hcap, hscale, hbudget⟩ :=
        hpack d n hdim hn ε δ hε hε1 hδ hδmax hL
      apply (ENNReal.ofReal_le_ofReal ?_).trans
        (vectorSignEmpiricalMeanMinimaxRisk_clippedPacking_lower
          d n k M hd hn hk hM hsize hh hcap hε hδ hbudget)
      have hx : c₀ * min 1 t ≤ C * min 1 t :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min zero_le_one ht)
      have hy := mul_le_mul_of_nonneg_left (hx.trans hscale) hdR.le
      nlinarith only [hy]
    · have hb := (vectorMinimaxRisk_transport_lower d n hd hε hδ).1.trans
        (vectorMeanMinimaxRisk_le_empiricalMean vectorSignRecordValue n ε δ)
      apply (ENNReal.ofReal_le_ofReal ?_).trans hb
      change c₀ * (d : ℝ) * min 1 t ≤ (d : ℝ) / (64 * max 1 L ^ 2)
      rcases le_total L 1 with hLe | hLe
      · rw [max_eq_left hLe, one_pow, mul_one]
        have h := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) t)
          (show 0 ≤ c₀ * (d : ℝ) by positivity)
        have h' := mul_le_mul_of_nonneg_right hc₀₁ hdR.le
        linarith only [h, h']
      rw [max_eq_right hLe]
      have hdd : (d : ℝ) ≤ D := by exact_mod_cast Nat.le_of_lt (lt_of_not_ge hdim)
      have hDJ : (d : ℝ) * J ≤ (D : ℝ) ^ 2 := by
        simpa only [pow_two] using mul_le_mul hdd (hJd.trans hdd) hJ₁
          (show (0 : ℝ) ≤ D by positivity)
      have htD : t ≤ (D : ℝ) ^ 2 / L ^ 2 :=
        div_le_div_of_nonneg_right hDJ (sq_nonneg _)
      have hcx : c₀ * min 1 t ≤ 1 / (64 * L ^ 2) := by
        calc
          _ ≤ (1 / (64 * (D : ℝ)^2)) * ((D : ℝ)^2 / L^2) :=
            mul_le_mul (min_le_right _ _) ((min_le_right _ _).trans htD)
              (le_min zero_le_one ht) (by positivity)
          _ = _ := by field_simp
      calc
        _ = (c₀ * min 1 t) * d := by ring
        _ ≤ (1 / (64 * L ^ 2)) * d := mul_le_mul_of_nonneg_right hcx hdR.le
        _ = _ := by ring
  have ha : a ≤ s + min 1 t := by
    rcases le_total t 1 with ht1 | ht1
    · dsimp [a]; rw [min_eq_right ht1]; exact min_le_right _ _
    · dsimp [a]; rw [min_eq_left ht1]; linarith [min_le_left (1 : ℝ) (s + t)]
  have hSign : ENNReal.ofReal (c * d * a) ≤ S := by
    have h := max_le hRsam hRpri
    rw [← ENNReal.ofReal_max] at h
    refine (ENNReal.ofReal_le_ofReal ?_).trans h
    have hx := mul_le_mul_of_nonneg_left ha (show 0 ≤ c * (d : ℝ) by positivity)
    have h₁ := le_max_left (c₀ * (d : ℝ) * s) (c₀ * (d : ℝ) * min 1 t)
    have h₂ := le_max_right (c₀ * (d : ℝ) * s) (c₀ * (d : ℝ) * min 1 t)
    dsimp [c] at *
    nlinarith only [hx, h₁, h₂]
  obtain ⟨hsu, hcu, hbu⟩ := vectorEmpiricalMeanMinimaxRisk_logRate_upper d n hd hn
    hε hε1 hδ (hδmax.trans hδbar1.le) hL
  refine ⟨⟨hSign, hsu⟩, ⟨hSign.trans (vectorSignEmpiricalMeanMinimaxRisk_le_cube d n hε hδ), hcu⟩, ?_⟩
  refine ⟨?_, hbu⟩
  have h := (mul_le_mul_right hSign ((d : ℝ≥0∞)⁻¹)).trans
    (vectorSignEmpiricalMeanMinimaxRisk_scaled_le_ball d n hd hε hδ)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hdR,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ)⁻¹)] at h
  have he : (d : ℝ)⁻¹ * (c * d * a) = c * a := by field_simp
  rwa [he] at h

end FormalDP
