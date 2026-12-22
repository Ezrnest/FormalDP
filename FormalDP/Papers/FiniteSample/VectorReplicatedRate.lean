import FormalDP.Papers.FiniteSample.VectorReplicatedScoreIdentity
import FormalDP.Papers.FiniteSample.VectorReplicatedTail
import FormalDP.Papers.FiniteSample.VectorScoreComparison
import FormalDP.Papers.FiniteSample.VectorScoreRates

/-! The large-logarithm replicated score argument for bounded-vector means. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

private theorem replicated_integrable_of_sqMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → ℝ) (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    {r : ℝ} (h : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal r) :
    Integrable f μ :=
  ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).2
      (h.trans_lt ENNReal.ofReal_lt_top)⟩

/-- The actual shared score in the replicated experiment satisfies the
three-term upper bound with the exact averaged group-privacy parameters. -/
theorem vectorReplicatedScore_directionalSum_le {d m n : ℕ} [NeZero m]
    (hd : 0 < d) (hm : 0 < m)
    (M : Mechanism (VectorSignRecord d) (E d) n) {ε δ R u : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hM : IsApproxDP M ε δ)
    (hRisk : (∫⁻ z, ENNReal.ofReal (‖z.2 - WithLp.toLp 2 z.1.1.1‖ ^ 2)
      ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreKernel M)) ≤ ENNReal.ofReal R) :
    let A := (n : ℝ) * (Real.exp ε - 1)
    let b := δ / (Real.exp ε - 1) * Real.exp (A / m)
    (∑ i : Fin m, ∫ z : VectorReplicatedScoreInput d m n × E d,
      (vectorScoreSampleOperator z.1.1.1 z.1.1.2 (vectorScoreWeightedError z.1.1.1 z.2)) i
        ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreKernel M)) ≤
      (m : ℝ) * u * Real.sqrt R +
      (m : ℝ) * Real.sqrt R * Real.exp ((Real.exp 1 + 1) / 2 * (A / m) - u^2 / 4) +
      Real.sqrt 80 * Real.sqrt (R * (m : ℝ) * ((m : ℝ) + d) * b) := by
  let B := VectorReplicatedScoreInput d m n
  let P := vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m
  let Q := replicatedLabelLaw m n
  let μ := vectorReplicatedScoreInputLaw d m n
  let K := vectorReplicatedScoreKernel (m := m) M
  let L := vectorReplicatedScoreFreshKernel (m := m) M
  let a (i : Fin m) (z : B) := ENNReal.ofReal (Real.exp ((datasetCounts z.2 i : ℝ) * ε))
  let b (i : Fin m) (z : B) := recordContractionDefect ε δ 1 (datasetCounts z.2 i)
  let z0 (t : (Fin d → ℝ) × Dataset (VectorSignRecord d) m) := vectorScoreSampleOperator t.1 t.2
  let Z (z : B) := z0 z.1
  let v (z : (Fin d → ℝ) × E d) := vectorScoreWeightedError z.1 z.2
  let U (z : B × E d) := v (z.1.1.1, z.2)
  let S (i : Fin m) (z : B × E d) : ℝ := (Z z.1 (U z)) i
  let A := (n : ℝ) * (Real.exp ε - 1)
  let b0 := δ / (Real.exp ε - 1) * Real.exp (A / m)
  let t0 := Real.sqrt R * Real.exp ((Real.exp 1 + 1) / 2 * (A / m) - u^2 / 4)
  let V := 80 * ((d : ℝ) + m) * (m : ℝ) * b0
  have ha (i : Fin m) : Measurable (a i) :=
    (measurable_of_finite (fun labels : Dataset (Fin m) n =>
      ENNReal.ofReal (Real.exp ((datasetCounts labels i : ℝ) * ε)))).comp measurable_snd
  have hb (i : Fin m) : Measurable (b i) :=
    (measurable_of_finite (fun labels : Dataset (Fin m) n =>
      recordContractionDefect ε δ 1 (datasetCounts labels i))).comp measurable_snd
  have hZ0 : Measurable z0 := vectorScoreSampleOperator_measurable d m
  have hZ : Measurable Z := hZ0.comp measurable_fst
  have hv : Measurable v := vectorScoreWeightedError_measurable d
  have hU : Measurable U :=
    hv.comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
  have hS (i : Fin m) : Measurable (S i) := by
    let f (z : B × E d) := (z.1.1.1, (z.1.1.2 i, z.2))
    have hf : Measurable f :=
      ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
        (((measurable_pi_apply i).comp (measurable_snd.comp
          (measurable_fst.comp measurable_fst))).prodMk measurable_snd)
    have he : S i = vectorScoreDirectionalOutput v ∘ f :=
      funext fun z => vectorScoreSampleOperator_apply _ _ _ _
    rw [he]
    exact (vectorScoreDirectionalOutput_measurable v hv).comp hf
  have hu2 := (vectorReplicatedScore_weightedError_sq_le (m := m) M).trans hRisk
  have hz2 : (∫⁻ z, ENNReal.ofReal (‖Z z.1‖ ^ 2) ∂(μ ⊗ₘ K)) ≤
      ENNReal.ofReal (80 * ((d : ℝ) + m)) := by
    rw [← lintegral_map (hZ.norm.pow_const _).ennreal_ofReal measurable_fst]
    change (∫⁻ z, ENNReal.ofReal (‖Z z‖ ^ 2) ∂(μ ⊗ₘ K).fst) ≤ _
    rw [Measure.fst_compProd]
    change (∫⁻ z, ENNReal.ofReal (‖z0 z.1‖ ^ 2) ∂P.prod Q) ≤ _
    rw [← lintegral_map (hZ0.norm.pow_const _).ennreal_ofReal measurable_fst]
    change (∫⁻ z, ENNReal.ofReal (‖z0 z‖ ^ 2) ∂(P.prod Q).fst) ≤ _
    rw [Measure.fst_prod]
    exact vectorScoreSampleOperator_secondMoment_le d m hd hm
  have hSi (i : Fin m) : Integrable (S i) (μ ⊗ₘ K) := by
    have hiU := replicated_integrable_of_sqMoment _ (hU.norm.pow_const _)
      (fun _ => sq_nonneg _) hu2
    have hiZ := replicated_integrable_of_sqMoment _ ((hZ.comp measurable_fst).norm.pow_const _)
      (fun _ => sq_nonneg _) hz2
    refine (hiZ.add hiU).mono' (hS i).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have hh := (PiLp.norm_apply_le (Z z.1 (U z)) i).trans ((Z z.1).le_opNorm (U z))
    change ‖S i z‖ ≤ ‖Z z.1‖ ^ 2 + ‖U z‖ ^ 2
    nlinarith [sq_nonneg (‖Z z.1‖ - ‖U z‖)]
  have hT (i : Fin m) : (∫⁻ z, a i z.1 * vectorSharedScoreTail (u * ‖U z‖) (S i z)
      ∂(μ ⊗ₘ L i)) ≤ ENNReal.ofReal t0 := by
    have he (z : B × E d) : S i z =
        vectorSignRowDirectionalScore z.1.1.1 (v (z.1.1.1, z.2)) (z.1.1.2 i) :=
      vectorScoreSampleOperator_apply _ _ _ _
    simp only [he, vectorSharedScoreTail, a, U]
    exact vectorReplicatedScore_directionalTruncated_weighted_le M i v hv hu hε.le hε1 hR hu2
  have ht0 : 0 ≤ t0 := by dsimp [t0]; positivity
  have hTail : (∑ i, ∫⁻ z, a i z.1 * vectorSharedScoreTail (u * ‖U z‖) (S i z) ∂(μ ⊗ₘ L i)) ≤
      ENNReal.ofReal ((m : ℝ) * t0) := by
    refine (Finset.sum_le_sum fun i _ => hT i).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  have hb0 : 0 ≤ b0 := by
    dsimp [b0]
    exact mul_nonneg (div_nonneg hδ (sub_nonneg.mpr (Real.one_le_exp hε.le))) (Real.exp_pos _).le
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have h := vectorSharedScore_truncatedRows_integral_le μ K L a b ha hb (fun _ _ => ENNReal.ofReal_ne_top)
    (fun i z J hJ => (vectorReplicatedScore_group_privacy M i hε.le hδ hM z J hJ).1)
    Z hZ U hU hu hR (mul_nonneg (Nat.cast_nonneg _) ht0) hV hS hSi hu2 hTail
    (vectorReplicatedScore_defectMoment_le (n := n) hd hm hε hδ)
  change ∑ i : Fin m, ∫ z, S i z ∂(μ ⊗ₘ K) ≤ _
  refine h.trans_eq ?_
  have he : R * V = 80 * (R * (m : ℝ) * ((m : ℝ) + d) * b0) := by unfold V; ring
  rw [← Real.sqrt_mul hR, he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 80)]
  unfold t0
  ring



set_option maxHeartbeats 950000 in
/-- The actual replicated score experiment gives the capped logarithmic
privacy lower bound whenever both arguments of the truncation
exceed two. The proof needs no comparison between the observed sample size
and dimension. -/
theorem vectorSignMinimaxRisk_highDimLog_replicated_lower :
    ∃ c > (0 : ℝ), ∃ C : ℝ, 2 ≤ C ∧
      ∀ (d n : ℕ) {ε δ : ℝ},
        0 < d → 0 < n → 0 < ε → ε ≤ 1 → 0 < δ →
        let A := (n : ℝ) * (Real.exp ε - 1)
        let Xi := (n : ℝ) * (Real.exp ε - 1)^2 / ((d : ℝ) * δ)
        C * A ≤ d → 2 < Real.log Xi → 2 < A^2 / (d : ℝ) →
        ENNReal.ofReal (c * ((d : ℝ) * min 1 ((d : ℝ) * (1 + Real.log Xi) / A^2))) ≤
          vectorSignMinimaxRisk d n ε δ := by
  let Ca := (Real.exp 1 + 1) / 2
  let Cu := 2 * Real.sqrt (Ca + 1)
  let Cd := Real.sqrt 80
  have hCa : 0 ≤ Ca := by dsimp [Ca]; positivity
  have hCu : 0 ≤ Cu := by dsimp [Cu]; positivity
  have hCd : 0 ≤ Cd := by dsimp [Cd]; positivity
  have hconst : Ca + 1 ≤ Cu^2/4 := by
    dsimp [Cu]
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Ca + 1)]
    linarith
  obtain ⟨c, hc, C, hC, hchoice⟩ := vectorHighDimLog_replicated_small_constants
    (K := 4*Cu + 4*1 + 3*Cd) (by positivity)
  refine ⟨c / 3, by positivity, C, hC, ?_⟩
  intro d n ε δ hd hn hε hε1 hδ A Xi hdA hXi hdA2
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  let d := k + 1
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let v := Real.exp ε - 1
  have hv : 0 < v := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hA : 0 < A := mul_pos hnR hv
  have hXi0 : 0 < Xi := by dsimp [Xi]; positivity
  let l := (1/2) * min (Real.log Xi) (A^2 / (d : ℝ))
  let m := ⌈A/l⌉₊
  obtain ⟨hl, hlXi, hm, hml, hmu, hmd⟩ :=
    vectorHighDimLog_replicated_ceiling hdR hA hXi0 hC hdA hXi hdA2
  change 1 < l at hl
  change Real.exp l ≤ Xi at hlXi
  change 0 < m at hm
  change A / (m : ℝ) ≤ l at hml
  change (m : ℝ) ≤ 2 * A / l at hmu
  change (m : ℝ) ≤ d at hmd
  letI : NeZero m := ⟨hm.ne'⟩
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hld : 2 * (d : ℝ) * l ≤ A^2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (Real.log Xi) (A^2/(d:ℝ))) hdR.le
    dsimp [l]
    calc
      _ = (d : ℝ) * min (Real.log Xi) (A^2 / (d : ℝ)) := by ring
      _ ≤ _ := h
      _ = _ := by field_simp
  let b := δ / v * Real.exp (A / (m : ℝ))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hratio : ((d : ℝ) / A) * (δ / v) = 1 / Xi := by
    have hNA : A = (n : ℝ) * v := rfl
    have hNX : Xi = (n : ℝ) * v^2 / ((d : ℝ) * δ) := rfl
    rw [hNA, hNX]
    field_simp
  have hb' : b ≤ A / (d : ℝ) :=
    vectorHighDimLog_replicated_defect hdR hA hXi0 (div_nonneg hδ.le hv.le) hml hlXi hratio le_rfl
  obtain ⟨hsmall, hcoeff⟩ := hchoice hdR hA hdA
  have hscale := (vectorHighDimLog_replicated_scale hdR hA hXi).2
  have htarget : (c / 3) * ((d : ℝ) * min 1 ((d : ℝ) * (1 + Real.log Xi) / A^2)) ≤
      c * (d : ℝ)^2 * l / A^2 := by
    calc
      _ ≤ (c / 3) * (3 * ((d : ℝ)^2 * l / A^2)) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal htarget).trans ?_
  unfold vectorSignMinimaxRisk vectorMeanMinimaxRisk approxDPMinimaxRisk
  apply le_iInf
  intro K
  let M := K.val
  let Q := vectorScoreClippedMechanism M
  let W := worstCaseQuadraticRisk (fun p : ProbabilityMeasure (VectorSignRecord d) => (p : Measure _))
    (fun p => ∫ x, vectorSignRecordValue x ∂(p : Measure _)) M
    (ContinuousLinearMap.id ℝ (E d)) univ
  change ENNReal.ofReal (c * (d : ℝ)^2 * l / A^2) ≤ W
  by_cases ht : W = ⊤
  · simp [ht]
  let R := W.toReal
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hW : ENNReal.ofReal R = W := ENNReal.ofReal_toReal ht
  have hQ := vectorScoreClippedMechanism_privacy M K.property
  have hRu (p : ProbabilityMeasure (VectorSignRecord d)) :
      mechanismRisk Q (iidLaw (p : Measure (VectorSignRecord d)) n)
        (fun y => ENNReal.ofReal (‖y - ∫ x, vectorSignRecordValue x ∂(p : Measure _)‖ ^ 2)) ≤ W := by
    refine (vectorScoreClippedMechanism_risk_le M p).trans ?_
    have hw := le_worstCaseQuadraticRisk
      (fun p : ProbabilityMeasure (VectorSignRecord d) => (p : Measure _))
      (fun p => ∫ x, vectorSignRecordValue x ∂(p : Measure _)) M
      (ContinuousLinearMap.id ℝ (E d)) univ p (mem_univ _)
    let a := ∫ x, vectorSignRecordValue x ∂(p : Measure (VectorSignRecord d))
    have hL : quadraticLoss (ContinuousLinearMap.id ℝ (E d)) a =
        fun y => ENNReal.ofReal (‖y - a‖ ^ 2) := by funext y; simp [quadraticLoss]
    change mechanismRisk M (iidLaw (p : Measure _) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E d)) a) ≤ W at hw
    rwa [hL] at hw
  let P := vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreKernel Q
  let r := ∫⁻ z, ENNReal.ofReal (‖z.2 - WithLp.toLp 2 z.1.1.1‖ ^ 2) ∂P
  let Rtheta := r.toReal
  have hRtc : 0 ≤ Rtheta := ENNReal.toReal_nonneg
  have hrle := vectorReplicatedScore_actualRisk_le (m := m) Q hm W hRu
  change r ≤ 2 * W + 2 * ENNReal.ofReal ((d : ℝ) / m) at hrle
  have hrr : r ≤ ENNReal.ofReal (2 * R + 2 * (d : ℝ) / m) := by
    have hdm : 0 ≤ (d : ℝ) / m := by positivity
    rw [← hW, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at hrle
    simpa only [mul_div_assoc] using hrle
  have hrt : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrr
  have hrr' : r = ENNReal.ofReal Rtheta := (ENNReal.ofReal_toReal hrt).symm
  have hRc : Rtheta ≤ 2 * R + 2 * (d : ℝ) / m := by
    rw [hrr'] at hrr
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hrr
  have hscore (hRsmall : Rtheta ≤ (d : ℝ) / 48) :
      let u := Cu * Real.sqrt l
      (d : ℝ) / 12 ≤ (m : ℝ) * u * Real.sqrt Rtheta +
        1 * (m : ℝ) * Real.sqrt Rtheta * Real.exp (Ca * A / m - u^2 / 4) +
        Cd * Real.sqrt (Rtheta * (m : ℝ) * ((m : ℝ) + d) * b) := by
    let u := Cu * Real.sqrt l
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hlo := vectorReplicatedScore_sharedScore_ge (m := m) Q
      (vectorScoreClippedMechanism_bounded M)
      ((le_of_eq hrr').trans (ENNReal.ofReal_le_ofReal hRsmall))
    have hup := vectorReplicatedScore_directionalSum_le (m := m) hd hm Q
      hε hε1 hδ.le hRtc hu hQ (le_of_eq hrr')
    change (d : ℝ) / 12 ≤ (m : ℝ) * u * Real.sqrt Rtheta +
      1 * (m : ℝ) * Real.sqrt Rtheta * Real.exp (Ca * A / m - u^2 / 4) +
      Cd * Real.sqrt (Rtheta * (m : ℝ) * ((m : ℝ) + d) * b)
    rw [one_mul, mul_div_assoc Ca A]
    exact hlo.trans hup
  have hlt := vectorHighDimLog_replicated_contradiction hdR hA hl.le hmR hmu hmd hml hld
    hRtc hRc hb hb' (by norm_num : (0 : ℝ) ≤ 1) hCa hCd hCu hconst hc.le hsmall hcoeff hscore
  rw [← hW]
  exact ENNReal.ofReal_le_ofReal (le_of_lt hlt)

end FormalDP
end
