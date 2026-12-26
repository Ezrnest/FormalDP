import FormalDP.Papers.FiniteSample.VectorScoreExperiment
import FormalDP.Papers.FiniteSample.VectorUpper
import FormalDP.PrivateStatistics.ResamplingPrivacy

/-! The score experiment with an empirical population of independent latent rows. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {d n m : ℕ}

private theorem replicatedNormSq_le (y a t : E d) :
    ‖y - t‖ ^ 2 ≤ 2 * ‖y - a‖ ^ 2 + 2 * ‖a - t‖ ^ 2 := by
  have h : ‖y - t‖ ≤ ‖y - a‖ + ‖a - t‖ := by
    rw [← sub_add_sub_cancel y a t]
    apply norm_add_le
  have hh := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 h
  nlinarith [sq_nonneg (‖y - a‖ - ‖a - t‖)]

/-- Under the actual replicated experiment, the squared risk for the latent
mean is at most twice the worst-case iid risk plus twice the sampling error
from the independent latent rows. -/
theorem vectorReplicatedRisk_iid_le (M : Mechanism (VectorSignRecord d) (E d) n)
    (hm : 0 < m) (P : ProbabilityMeasure (VectorSignRecord d)) (R : ℝ≥0∞)
    (hR : ∀ P : ProbabilityMeasure (VectorSignRecord d),
      mechanismRisk M (iidLaw (P : Measure (VectorSignRecord d)) n)
        (fun z => ENNReal.ofReal (‖z - ∫ x, vectorSignRecordValue x ∂(P : Measure (VectorSignRecord d))‖ ^ 2)) ≤ R) :
    letI : NeZero m := ⟨hm.ne'⟩
    mechanismRisk (replicatedAveragedMechanism M) (iidLaw (P : Measure (VectorSignRecord d)) m)
      (fun y => ENNReal.ofReal (‖y - ∫ x, vectorSignRecordValue x ∂(P : Measure (VectorSignRecord d))‖ ^ 2)) ≤
      2 * R + 2 * ENNReal.ofReal ((d : ℝ) / m) := by
  letI : NeZero m := ⟨hm.ne'⟩
  let f : VectorSignRecord d → E d := vectorSignRecordValue
  let μ := (P : Measure (VectorSignRecord d))
  let t' : E d := ∫ x, f x ∂μ
  let N : Mechanism (VectorSignRecord d) (E d) m := replicatedAveragedMechanism M
  let a : Dataset (VectorSignRecord d) m → E d := boundedVectorMean f m
  let L (b y : E d) := ENNReal.ofReal (‖y - b‖ ^ 2)
  have hL (b : E d) : Measurable (L b) := by unfold L; fun_prop
  have hconst (C : Dataset (VectorSignRecord d) m) : (∫⁻ y, L (a C) y ∂N.kernel C) ≤ R := by
    let Q : ProbabilityMeasure (VectorSignRecord d) := ⟨empiricalRowLaw C, inferInstance⟩
    have hA : (∫ x, f x ∂(Q : Measure (VectorSignRecord d))) = a C :=
      empiricalRowLaw_integral C f (measurable_of_finite _)
    have hN : N.kernel C = M.kernel ∘ₘ iidLaw (Q : Measure (VectorSignRecord d)) n :=
      replicatedAveragedMechanism_apply M C
    have hb := hR Q
    change mechanismRisk M (iidLaw (Q : Measure (VectorSignRecord d)) n)
      (L (∫ x, f x ∂(Q : Measure (VectorSignRecord d)))) ≤ R at hb
    rw [hN, Measure.lintegral_bind M.kernel.aemeasurable (hL _).aemeasurable]
    simpa [mechanismRisk, hA] using hb
  have hpt (C : Dataset (VectorSignRecord d) m) :
      (∫⁻ y, L t' y ∂N.kernel C) ≤ 2 * R + 2 * L t' (a C) := by
    have h (y : E d) : L t' y ≤ 2 * L (a C) y + 2 * L t' (a C) := by
      unfold L
      rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (‖y - a C‖ ^ 2) =
        ENNReal.ofReal (2 * ‖y - a C‖ ^ 2) by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat],
        show (2 : ℝ≥0∞) * ENNReal.ofReal (‖a C - t'‖ ^ 2) =
        ENNReal.ofReal (2 * ‖a C - t'‖ ^ 2) by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (replicatedNormSq_le y (a C) t')
    refine (lintegral_mono h).trans ?_
    rw [lintegral_add_left (measurable_const.fun_mul (hL _)), lintegral_const_mul _ (hL _),
      lintegral_const, measure_univ, mul_one]
    exact add_le_add (mul_le_mul_right (hconst C) _) le_rfl
  have hs : (∫⁻ C, L t' (a C) ∂iidLaw μ m) ≤ ENNReal.ofReal ((d : ℝ) / m) := by
    have h := boundedVectorMean_sampling f (measurable_of_finite _) (Real.sqrt_nonneg (d : ℝ))
      (fun x => (vectorSignRecordValue_norm x).le) μ hm
    rw [Real.sq_sqrt (by positivity)] at h
    exact h
  change (∫⁻ C, ∫⁻ y, L t' y ∂N.kernel C ∂iidLaw μ m) ≤ _
  refine (lintegral_mono hpt).trans ?_
  have ha : Measurable (fun C => L t' (a C)) :=
    (hL t').comp (boundedVectorMean_measurable f (measurable_of_finite _) m)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ ha]
  exact add_le_add le_rfl (mul_le_mul_right hs _)

/-- Resampling risk in the product-sign experiment used by the score comparison. -/
theorem vectorReplicatedRisk_le (M : Mechanism (VectorSignRecord d) (E d) n)
    (hm : 0 < m) (t : Fin d → ℝ) (ht : ∀ j, |t j| ≤ 1) (R : ℝ≥0∞)
    (hR : ∀ P : ProbabilityMeasure (VectorSignRecord d),
      mechanismRisk M (iidLaw (P : Measure (VectorSignRecord d)) n)
        (fun z => ENNReal.ofReal (‖z - ∫ x, vectorSignRecordValue x ∂(P : Measure (VectorSignRecord d))‖ ^ 2)) ≤ R) :
    letI : NeZero m := ⟨hm.ne'⟩
    mechanismRisk (replicatedAveragedMechanism M) ((vectorScoreRowsKernel d m) t)
      (fun y => ENNReal.ofReal (‖y - WithLp.toLp 2 t‖ ^ 2)) ≤
      2 * R + 2 * ENNReal.ofReal ((d : ℝ) / m) := by
  letI : NeZero m := ⟨hm.ne'⟩
  have h := vectorReplicatedRisk_iid_le M hm ⟨vectorScoreRowLaw t, inferInstance⟩ R hR
  change mechanismRisk (replicatedAveragedMechanism M) (iidLaw (vectorScoreRowLaw t) m)
    (fun y => ENNReal.ofReal (‖y - ∫ x, vectorSignRecordValue x ∂vectorScoreRowLaw t‖ ^ 2)) ≤ _ at h
  rwa [vectorScoreRowLaw_mean t ht] at h


/-- The minimax comparison for the actual sample-size reduction, with
the exact resampled budgets and the extra sampling variance. -/
theorem vectorSignMinimaxRisk_resampled_le [NeZero m] (hm : 2 ≤ m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    let cPlus := (1 + (m : ℝ)⁻¹ * (Real.exp ε - 1)) ^ n
    let cMinus := (1 + (m : ℝ)⁻¹ * (Real.exp (-ε) - 1)) ^ n
    let a := cPlus / cMinus - 1
    vectorSignMinimaxRisk d m (Real.log (cPlus / cMinus))
      (δ / (Real.exp ε - 1) * a) ≤
      2 * vectorSignMinimaxRisk d n ε δ + 2 * ENNReal.ofReal ((d : ℝ) / m) := by
  dsimp only
  conv_rhs =>
    rw [vectorSignMinimaxRisk, vectorMeanMinimaxRisk, approxDPMinimaxRisk,
      ENNReal.mul_iInf_of_ne (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      ENNReal.iInf_add]
  apply le_iInf
  intro Q
  let M := Q.val
  let W := worstCaseQuadraticRisk (fun p : ProbabilityMeasure (VectorSignRecord d) => (p : Measure _))
      (fun p => ∫ x, vectorSignRecordValue x ∂(p : Measure _)) M
      (ContinuousLinearMap.id ℝ (E d)) Set.univ
  have hw (P : ProbabilityMeasure (VectorSignRecord d)) :
      mechanismRisk M (iidLaw (P : Measure (VectorSignRecord d)) n)
        (fun y => ENNReal.ofReal (‖y - ∫ x, vectorSignRecordValue x
          ∂(P : Measure (VectorSignRecord d))‖ ^ 2)) ≤ W := by
    have hp := le_worstCaseQuadraticRisk
      (fun p : ProbabilityMeasure (VectorSignRecord d) => (p : Measure _))
      (fun p => ∫ x, vectorSignRecordValue x ∂(p : Measure _)) M
      (ContinuousLinearMap.id ℝ (E d)) Set.univ P (Set.mem_univ _)
    let a := ∫ x, vectorSignRecordValue x ∂(P : Measure (VectorSignRecord d))
    have he : quadraticLoss (ContinuousLinearMap.id ℝ (E d)) a =
      (fun y => ENNReal.ofReal (‖y-a‖ ^ 2)) := by funext y; simp [quadraticLoss]
    change mechanismRisk M _ (quadraticLoss (ContinuousLinearMap.id ℝ (E d)) a) ≤ W at hp
    rwa [he] at hp
  exact vectorMeanMinimaxRisk_le_release vectorSignRecordValue (replicatedAveragedMechanism M)
    (replicatedAveragedMechanism_isApproxDP hm M Q.property hε hδ) _
    (fun P => vectorReplicatedRisk_iid_le M (by omega : 0 < m) P W hw)

private abbrev ScoreRows (d m : ℕ) := (Fin d → ℝ) × Dataset (VectorSignRecord d) m
abbrev VectorReplicatedScoreInput (d m n : ℕ) := ScoreRows d m × Dataset (Fin m) n

/-- The parameter and its independent latent sign rows, together with
independently sampled labels for the observed dataset. -/
def vectorReplicatedScoreInputLaw (d m n : ℕ) [NeZero m] :
    Measure (VectorReplicatedScoreInput d m n) :=
  (vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m).prod (replicatedLabelLaw m n)

instance (d m n : ℕ) [NeZero m] : IsProbabilityMeasure (vectorReplicatedScoreInputLaw d m n) := by
  unfold vectorReplicatedScoreInputLaw
  infer_instance

private def kernelWithLabel {B J Y : Type*} [MeasurableSpace B] [MeasurableSpace J]
    [MeasurableSpace Y] [Countable J] [MeasurableSingletonClass J]
    (K : J → Kernel B Y) : Kernel (B × J) Y where
  toFun := fun z => K z.2 z.1
  measurable' := measurable_from_prod_countable_left (fun j => (K j).measurable)

/-- The private report on the label-selected sample, before averaging out its labels. -/
def vectorReplicatedScoreKernel {d n m : ℕ} (M : Mechanism (VectorSignRecord d) (E d) n) :
    Kernel (VectorReplicatedScoreInput d m n) (E d) :=
  kernelWithLabel (fun labels => (replicatedMechanism M labels).kernel.comap Prod.snd measurable_snd)

instance {d n m : ℕ} (M : Mechanism (VectorSignRecord d) (E d) n) :
    IsMarkovKernel (vectorReplicatedScoreKernel (m := m) M) :=
  ⟨fun z => by
    change IsProbabilityMeasure ((replicatedMechanism M z.2).kernel z.1.2)
    infer_instance⟩

/-- The comparison keeps labels fixed and replaces one latent row by a fresh
draw from the conditional sign law. -/
def vectorReplicatedScoreFreshKernel {d n m : ℕ}
    (M : Mechanism (VectorSignRecord d) (E d) n) (i : Fin m) :
    Kernel (VectorReplicatedScoreInput d m n) (E d) :=
  kernelWithLabel (fun labels => vectorScoreFreshKernel (replicatedMechanism M labels) i)

instance {d n m : ℕ} (M : Mechanism (VectorSignRecord d) (E d) n) (i : Fin m) :
    IsMarkovKernel (vectorReplicatedScoreFreshKernel M i) :=
  ⟨fun z => by
    change IsProbabilityMeasure (vectorScoreFreshKernel (replicatedMechanism M z.2) i z.1)
    infer_instance⟩

/-- Conditional on the actual labels, a replacement uses the exact group
factor and finite allowance for the number of uses of that latent row. -/
theorem vectorReplicatedScore_group_privacy {d n m : ℕ}
    (M : Mechanism (VectorSignRecord d) (E d) n) (i : Fin m)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ)
    (z : VectorReplicatedScoreInput d m n) (A : Set (E d)) (hA : MeasurableSet A) :
    let k := datasetCounts z.2 i
    let a := ENNReal.ofReal (Real.exp ((k : ℝ) * ε))
    let b := recordContractionDefect ε δ 1 k
    vectorReplicatedScoreKernel M z A ≤ a * vectorReplicatedScoreFreshKernel M i z A + b ∧
    vectorReplicatedScoreFreshKernel M i z A ≤ a * vectorReplicatedScoreKernel M z A + b := by
  have h := replicatedFreshRow_group_privacy M (vectorScoreRowLaw z.1.1) z.2 z.1.2 i hε hδ hM A hA
  change _ ≤ ENNReal.ofReal _ * vectorScoreFreshKernel (replicatedMechanism M z.2) i z.1 A + _ ∧
    vectorScoreFreshKernel (replicatedMechanism M z.2) i z.1 A ≤ _ at ⊢
  rw [vectorScoreFreshKernel, iidFreshReplacementOnParameter_apply, vectorScoreRowKernel_apply]
  simp only [recordContractionFactor_one, approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_pos ε).le,
    ← Real.exp_nat_mul] at h
  exact h

/-- Integrating a nonnegative loss of the parameter and reported value under
the label-augmented joint law gives the same risk as the averaged mechanism. -/
theorem vectorReplicatedScore_integral_loss {d n m : ℕ} [NeZero m]
    (M : Mechanism (VectorSignRecord d) (E d) n)
    (F : (Fin d → ℝ) × E d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (z.1.1.1, z.2) ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreKernel M)) =
    ∫⁻ z : ScoreRows d m, ∫⁻ y, F (z.1, y) ∂(replicatedAveragedMechanism M).kernel z.2
      ∂(vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) := by
  let K := vectorReplicatedScoreKernel (m := m) M
  let G (z : VectorReplicatedScoreInput d m n × E d) := F (z.1.1.1, z.2)
  have hG : Measurable G := hF.comp
    (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
  change (∫⁻ z, G z ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ K)) = _
  rw [Measure.lintegral_compProd hG, vectorReplicatedScoreInputLaw,
    lintegral_prod _ (hG.lintegral_kernel_prod_right' (κ := K)).aemeasurable]
  apply lintegral_congr
  intro z
  have hL : Measurable (fun y => F (z.1, y)) := hF.comp measurable_prodMk_left
  rw [replicatedAveragedMechanism_apply, Measure.lintegral_bind M.kernel.aemeasurable hL.aemeasurable,
    ← replicatedSample_law z.2]
  have hMF : Measurable (fun S => ∫⁻ y, F (z.1,y) ∂M.kernel S) :=
    hL.lintegral_kernel
  rw [lintegral_map hMF (measurable_of_finite _)]
  rfl


/-- The actual average group defect at a fixed latent row is the positive
multiplicative budget's exact binomial expression. -/
theorem replicatedLabelLaw_groupDefect_lintegral {m n : ℕ} [NeZero m]
    (i : Fin m) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    (∫⁻ labels, recordContractionDefect ε δ 1 (datasetCounts labels i)
      ∂replicatedLabelLaw m n) =
      ENNReal.ofReal (δ * ((1 + ((m : ℝ)⁻¹) * (Real.exp ε - 1)) ^ n - 1) /
        (Real.exp ε - 1)) := by
  let g (l : Dataset (Fin m) n) :=
    δ * (Real.exp ((datasetCounts l i : ℝ) * ε) - 1) / (Real.exp ε - 1)
  have hg (l : Dataset (Fin m) n) : 0 ≤ g l := by
    apply div_nonneg _ (sub_nonneg.mpr (Real.one_le_exp hε.le))
    exact mul_nonneg hδ (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  have he (l : Dataset (Fin m) n) :
      recordContractionDefect ε δ 1 (datasetCounts l i) = ENNReal.ofReal (g l) := by
    rw [recordContractionDefect_eq_quotient _ hε hδ zero_le_one, mul_one,
      show 1 + (Real.exp ε - 1) = Real.exp ε by ring, ← Real.exp_nat_mul]
    congr 1
    unfold g
    ring
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (Filter.Eventually.of_forall hg)]
  exact congrArg ENNReal.ofReal (replicatedSample_labelCount_groupDefect i ε δ)

/-- Because labels are independent of the latent score matrix, the weighted
matrix moment is bounded using the average, rather than largest, group defect. -/
theorem vectorReplicatedScore_defectMoment_le {d m n : ℕ} [NeZero m]
    (hd : 0 < d) (hm : 0 < m) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    let v := Real.exp ε - 1
    let b := δ / v * Real.exp ((n : ℝ) * v / m)
    (∫⁻ z : VectorReplicatedScoreInput d m n, ENNReal.ofReal (‖vectorScoreSampleOperator z.1.1 z.1.2‖ ^ 2) *
      ∑ i : Fin m, recordContractionDefect ε δ 1 (datasetCounts z.2 i)
      ∂vectorReplicatedScoreInputLaw d m n) ≤
      ENNReal.ofReal (80 * ((d : ℝ) + m) * (m : ℝ) * b) := by
  let v := Real.exp ε - 1
  let b := δ / v * Real.exp ((n : ℝ) * v / m)
  let F (z : (Fin d → ℝ) × Dataset (VectorSignRecord d) m) :=
    ENNReal.ofReal (‖vectorScoreSampleOperator z.1 z.2‖ ^ 2)
  let G (l : Dataset (Fin m) n) := ∑ i : Fin m, recordContractionDefect ε δ 1 (datasetCounts l i)
  let P := vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m
  let Q := replicatedLabelLaw m n
  have hFm : Measurable F := ((vectorScoreSampleOperator_measurable d m).norm.pow_const _).ennreal_ofReal
  have hv : 0 < v := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hbase : 0 ≤ 1 + (m : ℝ)⁻¹ * v := by positivity
  have hexp : (1 + (m : ℝ)⁻¹ * v) ^ n ≤ Real.exp ((n : ℝ) * v / m) := by
    calc
      _ ≤ Real.exp ((m : ℝ)⁻¹ * v) ^ n :=
        pow_le_pow_left₀ hbase (by
          rw [add_comm]
          exact Real.add_one_le_exp _) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hGi (i : Fin m) : (∫⁻ l, recordContractionDefect ε δ 1 (datasetCounts l i) ∂Q) ≤
      ENNReal.ofReal b := by
    rw [replicatedLabelLaw_groupDefect_lintegral i hε hδ]
    apply ENNReal.ofReal_le_ofReal
    change δ * ((1 + (m : ℝ)⁻¹ * v) ^ n - 1) / v ≤ b
    have h := sub_le_self ((1 + (m : ℝ)⁻¹ * v)^n) zero_le_one
    calc
      _ = δ / v * ((1 + (m : ℝ)⁻¹ * v) ^ n - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans hexp) (div_nonneg hδ hv.le)
  have hG : (∫⁻ l, G l ∂Q) ≤ ENNReal.ofReal ((m : ℝ) * b) := by
    change (∫⁻ l, ∑ i : Fin m, recordContractionDefect ε δ 1 (datasetCounts l i) ∂Q) ≤ _
    rw [lintegral_finsetSum _ (fun _ _ => measurable_of_finite _)]
    refine (Finset.sum_le_sum (fun i _ => hGi i)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  change (∫⁻ z, F z.1 * G z.2 ∂P.prod Q) ≤ _
  rw [lintegral_prod_mul hFm.aemeasurable (measurable_of_finite G).aemeasurable]
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ 80 * ((d : ℝ) + m))]
  exact mul_le_mul' (vectorScoreSampleOperator_secondMoment_le d m hd hm) hG


private theorem replicatedPrior_coordinates (d : ℕ) :
    ∀ᵐ t ∂vectorScoreParameterLaw d, ∀ j, t j ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  apply ae_all_iff.mpr
  intro j
  have hp := measurePreserving_eval (fun _ : Fin d => uniformHalfLaw) j
  exact hp.quasiMeasurePreserving.ae (by simpa only [neg_div] using uniformHalfLaw_ae_mem_Icc)

/-- Finite worst-case risk over the original iid sign experiment bounds the
Bayes risk of the independently replicated sign experiment. -/
theorem vectorReplicatedScore_actualRisk_le {d m n : ℕ} [NeZero m]
    (M : Mechanism (VectorSignRecord d) (E d) n) (hm : 0 < m) (R : ℝ≥0∞)
    (hR : ∀ P : ProbabilityMeasure (VectorSignRecord d),
      mechanismRisk M (iidLaw (P : Measure (VectorSignRecord d)) n)
        (fun z => ENNReal.ofReal (‖z - ∫ x, vectorSignRecordValue x ∂(P : Measure (VectorSignRecord d))‖ ^ 2)) ≤ R) :
    (∫⁻ z, ENNReal.ofReal (‖z.2 - WithLp.toLp 2 z.1.1.1‖ ^ 2)
      ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreKernel M)) ≤
      2 * R + 2 * ENNReal.ofReal ((d : ℝ) / m) := by
  let F (z : (Fin d → ℝ) × E d) := ENNReal.ofReal (‖z.2 - WithLp.toLp 2 z.1‖ ^ 2)
  have hF : Measurable F := by
    have ht : Measurable fun z : (Fin d → ℝ) × E d => (WithLp.toLp 2 z.1 : E d) :=
      (euclideanCoordinateEquiv d).measurable.comp measurable_fst
    exact ((measurable_snd.sub ht).norm.pow_const _).ennreal_ofReal
  change (∫⁻ z, F (z.1.1.1, z.2) ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ _)) ≤ _
  rw [vectorReplicatedScore_integral_loss M F hF]
  let B := (Fin d → ℝ) × Dataset (VectorSignRecord d) m
  let K : Kernel B (E d) := (replicatedAveragedMechanism M).kernel.comap Prod.snd measurable_snd
  let G (z : B × E d) := F (z.1.1, z.2)
  have hG : Measurable G := hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have he :
      (∫⁻ z : B, ∫⁻ y, G (z, y) ∂K z ∂(vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m)) =
        ∫⁻ t, ∫⁻ C, ∫⁻ y, F (t,y) ∂(replicatedAveragedMechanism M).kernel C
        ∂(vectorScoreRowsKernel d m) t ∂vectorScoreParameterLaw d := by
    rw [Measure.lintegral_compProd (hG.lintegral_kernel_prod_right' (κ := K))]
    rfl
  change (∫⁻ z : B, ∫⁻ y, G (z, y) ∂K z ∂(vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m)) ≤ _
  rw [he]
  refine (lintegral_mono_ae (g := fun _ : Fin d → ℝ => 2 * R + 2 * ENNReal.ofReal ((d : ℝ) / m)) ?_).trans ?_
  · filter_upwards [replicatedPrior_coordinates d] with t ht
    have hab (j : Fin d) : |t j| ≤ 1 := abs_le.mpr ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩
    exact vectorReplicatedRisk_le M hm t hab R hR
  · simp

/-- The common weighted error of the replicated comparison never has larger
second moment than the error for the actual latent mean. -/
theorem vectorReplicatedScore_weightedError_sq_le {d m n : ℕ} [NeZero m]
    (M : Mechanism (VectorSignRecord d) (E d) n) :
    (∫⁻ z, ENNReal.ofReal (‖vectorScoreWeightedError z.1.1.1 z.2‖ ^ 2)
      ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreKernel M)) ≤
    ∫⁻ z, ENNReal.ofReal (‖z.2 - WithLp.toLp 2 z.1.1.1‖ ^ 2)
      ∂(vectorReplicatedScoreInputLaw d m n ⊗ₘ vectorReplicatedScoreKernel M) := by
  let T := Fin d → ℝ
  let P := vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m
  let Q := replicatedLabelLaw m n
  let K := vectorReplicatedScoreKernel (m := m) M
  let good := {t : T | ∀ j, t j ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
  have hg : MeasurableSet good := by
    have he : good = ⋂ j : Fin d, {t : T | t j ∈ Icc (-1 / 2 : ℝ) (1 / 2)} := by
      ext t
      simp [good]
    rw [he]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Icc
  have hP : ∀ᵐ z ∂P, z.1 ∈ good :=
    Measure.ae_compProd_of_ae_fst (vectorScoreRowsKernel d m) hg (replicatedPrior_coordinates d)
  have hQ : ∀ᵐ z ∂(P.prod Q), z.1.1 ∈ good := by
    rw [← Measure.compProd_const]
    exact Measure.ae_compProd_of_ae_fst (Kernel.const _ Q) (measurable_fst hg) hP
  refine lintegral_mono_ae ?_
  have hJ : ∀ᵐ z ∂((P.prod Q) ⊗ₘ K), z.1.1.1 ∈ good :=
    Measure.ae_compProd_of_ae_fst K (measurable_fst (measurable_fst hg)) hQ
  filter_upwards [hJ] with z hz
  exact ENNReal.ofReal_le_ofReal (vectorScoreWeightedError_norm_sq_le _ hz _)

end FormalDP
end
