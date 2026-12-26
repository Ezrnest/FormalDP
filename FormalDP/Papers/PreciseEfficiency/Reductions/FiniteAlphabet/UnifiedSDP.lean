import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.PrivacySDP
import FormalDP.LinearAlgebra.RegularizedGram

/-!
# Finite-alphabet unified SDP

`prop:fin-alphabet-unified-sdp`: the two original block constraints, their
exact information representation, attained minimum, and privacy endpoint.
-/
noncomputable section
open MeasureTheory
open scoped Matrix MatrixOrder
namespace FormalDP
variable {m p d : ℕ} (μ : Measure (Fin m)) [IsProbabilityMeasure μ]

/-- The unified information associated with a centered Gram G. -/
def finiteAlphabetUnifiedInformation (s : Score μ p) (β : ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (finiteAlphabetScoreMatrix μ s).transpose *
    regularizedGramResolvent G (finiteAlphabetCovariance μ) β ((1-β)/2) * finiteAlphabetScoreMatrix μ s

/-- The actual statistic covariance and score operator give exactly the Gram resolvent. -/
theorem finiteAlphabet_unifiedStatisticInformation (s : Score μ p)
    (Φ : UnitDiameterStatistic (Fin m) (E d))
    (hc : ∑ i, finiteAlphabetProbability μ i • Φ.toFun i = 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (hβ1 : β < 1) :
    unifiedStatisticInformation s Φ hβ = finiteAlphabetUnifiedInformation μ s β (Matrix.gram ℝ Φ.toFun) := by
  rw [unifiedStatisticInformation, unifiedMatrixInformation_eq_inverse _ _ hβ hβ1,
    finiteAlphabet_statisticScoreMatrix μ s Φ, finiteAlphabet_statisticCovariance_centered μ Φ hc]
  unfold finiteAlphabetUnifiedInformation
  rw [← finiteAlphabetConfigurationMatrix_gram Φ.toFun,
    regularizedGramResolvent_eq_factor _ (finiteAlphabetCovariance_posSemidef μ) hβ.1 (by linarith)]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose,
    mixedCovariance, Matrix.mul_assoc]

/-- All dimensions of actual statistics give the same finite Gram image. -/
theorem finiteAlphabet_unifiedGenerators (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (hβ1 : β < 1) :
    unifiedInformationGenerators s hβ = finiteAlphabetUnifiedInformation μ s β ''
      finiteAlphabetGramRegion (finiteAlphabetProbability μ) := by
  ext J
  constructor
  · rintro ⟨d, Φ, rfl⟩
    let Ψ := Φ.translate (-(∫ i, Φ.toFun i ∂μ))
    have hc : ∑ i, finiteAlphabetProbability μ i • Ψ.toFun i = 0 := by
      rw [← finiteAlphabet_integral]
      convert! centeredStatistic_integral (μ := μ) Φ using 1
    refine ⟨Matrix.gram ℝ Ψ.toFun, finiteAlphabetGram_mem Ψ.toFun hc Ψ.diameter_le, ?_⟩
    rw [← finiteAlphabet_unifiedStatisticInformation μ s Ψ hc hβ hβ1]
    exact unifiedStatisticInformation_translate s Φ _ hβ
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨v, hc, hd, he⟩ := finiteAlphabetGram_exists_realization hG
    let Φ : UnitDiameterStatistic (Fin m) (E m) := ⟨v, measurable_of_finite v, hd⟩
    refine ⟨m, Φ, ?_⟩
    rw [finiteAlphabet_unifiedStatisticInformation μ s Φ hc hβ hβ1]
    exact congrArg (finiteAlphabetUnifiedInformation μ s β) he.symm

/-- The unified Gram image is compact throughout 0≤β<1. -/
theorem finiteAlphabet_unifiedImage_isCompact (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (hβ1 : β < 1) :
    IsCompact (finiteAlphabetUnifiedInformation μ s β '' finiteAlphabetGramRegion (finiteAlphabetProbability μ)) := by
  apply (finiteAlphabetGramRegion_isCompact (finiteAlphabetProbability_nonneg μ) (finiteAlphabetProbability_sum μ)).image_of_continuousOn
  have hr := (regularizedGramResolvent_continuousOn (finiteAlphabetCovariance μ) hβ.1 (by linarith : 0 < (1-β)/2)).mono
    (show finiteAlphabetGramRegion (finiteAlphabetProbability μ) ⊆ {G | G.PosSemidef} from fun _ h => h.1)
  have hf : Continuous (fun K : Matrix (Fin m) (Fin m) ℝ =>
      (finiteAlphabetScoreMatrix μ s).transpose*K*finiteAlphabetScoreMatrix μ s) := by fun_prop
  exact hf.comp_continuousOn hr

/-- The closure in unified information contributes no extra finite-alphabet matrices. -/
theorem finiteAlphabet_unifiedInformationRegion (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (hβ1 : β < 1) :
    unifiedInformationRegion s hβ = finiteAlphabetUnifiedInformation μ s β ''
      finiteAlphabetGramRegion (finiteAlphabetProbability μ) := by
  rw [unifiedInformationRegion, finiteAlphabet_unifiedGenerators μ s hβ hβ1,
    (finiteAlphabet_unifiedImage_isCompact μ s hβ hβ1).isClosed.closure_eq]

/-- The original two block constraints and PSD variables G,T,Z. -/
def finiteAlphabetUnifiedSDPFeasible (s : Score μ p) (W : Matrix (Fin p) (Fin p) ℝ) (β : ℝ)
    (G T : Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  G ∈ finiteAlphabetGramRegion (finiteAlphabetProbability μ) ∧ T.PosSemidef ∧ Z.PosSemidef ∧
    (gramResolventBlock G (finiteAlphabetCovariance μ) T β ((1-β)/2)).PosSemidef ∧
    (Matrix.fromBlocks ((finiteAlphabetScoreMatrix μ s).transpose*T*finiteAlphabetScoreMatrix μ s)
      (CFC.sqrt W) (CFC.sqrt W) Z).PosSemidef

/-- `prop:fin-alphabet-unified-sdp`: exact objective equality and attained global minimum. -/
theorem finiteAlphabet_unified_sdp (s : Score μ p) {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosDef) (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (hβ1 : β < 1) :
    ∃ G T Z, finiteAlphabetUnifiedSDPFeasible μ s W β G T Z ∧
      unifiedEfficiencyConstant s W hβ = ENNReal.ofReal (Matrix.trace Z) ∧
      ∀ G' T' Z', finiteAlphabetUnifiedSDPFeasible μ s W β G' T' Z' → Matrix.trace Z ≤ Matrix.trace Z' := by
  obtain ⟨J, hJ, hm, hf⟩ := unifiedInformationRegion_exists_finite_loss_min s hW.posSemidef hβ hI
  have hjp := posDef_of_extendedInverseLoss_ne_top hW (unifiedInformationRegion_posSemidef s hβ hJ) hf
  have hjimage := hJ
  rw [finiteAlphabet_unifiedInformationRegion μ s hβ hβ1] at hjimage
  obtain ⟨G, hG, hGJ⟩ := hjimage
  let T := regularizedGramResolvent G (finiteAlphabetCovariance μ) β ((1-β)/2)
  have hc : 0 < (1-β)/2 := by linarith
  obtain ⟨Z, hZ, hblock, hz⟩ := weightedInverseLoss_block_attained hW hjp
  refine ⟨G, T, Z, ⟨hG, regularizedGramResolvent_posSemidef hG.1 (finiteAlphabetCovariance_posSemidef μ) hβ.1 hc,
    hZ, ?_, ?_⟩, ?_, ?_⟩
  · apply (gramResolventBlock_iff hG.1 hβ.1 hc).mpr
    simp only [T, sub_self]
    exact Matrix.PosSemidef.zero
  · change (Matrix.fromBlocks (finiteAlphabetUnifiedInformation μ s β G) (CFC.sqrt W) (CFC.sqrt W) Z).PosSemidef
    rw [hGJ]
    exact hblock
  · rw [unifiedEfficiencyConstant_eq_of_min s W hβ hJ hm, extendedInverseLoss_eq_finite hW.posSemidef hjp, hz]
  · intro G' T' Z' hfeas
    obtain ⟨hjt, htrace⟩ := weightedInverseLoss_block_trace hW hfeas.2.2.2.2
    have hbound := ((gramResolventBlock_iff hfeas.1.1 hβ.1 hc).mp hfeas.2.2.2.1).conjTranspose_mul_mul_same
      (finiteAlphabetScoreMatrix μ s)
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at hbound
    have hjg : (finiteAlphabetUnifiedInformation μ s β G').PosDef := by
      have hsum := hjt.add_posSemidef hbound
      rw [add_comm, sub_add_cancel] at hsum
      exact hsum
    have hj' : finiteAlphabetUnifiedInformation μ s β G' ∈ unifiedInformationRegion s hβ := by
      rw [finiteAlphabet_unifiedInformationRegion μ s hβ hβ1]
      exact ⟨G', hfeas.1, rfl⟩
    have hle := isMinOn_iff.mp hm _ hj'
    rw [extendedInverseLoss_eq_finite hW.posSemidef hjp, extendedInverseLoss_eq_finite hW.posSemidef hjg] at hle
    rw [hz]
    exact ((ENNReal.ofReal_le_ofReal_iff (finiteInverseLoss_nonneg hW.posSemidef hjg)).mp hle).trans
      ((finiteInverseLoss_antitone hW.posSemidef hjt hjg hbound).trans htrace)


omit [IsProbabilityMeasure μ] in
/-- At β=0 the first block eliminates precisely to T≤2G. -/
theorem finiteAlphabet_unified_firstBlock_zero {G T : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) :
    (gramResolventBlock G (finiteAlphabetCovariance μ) T 0 ((1-0)/2)).PosSemidef ↔
      ((2 : ℝ) • G-T).PosSemidef := by
  rw [gramResolventBlock_iff hG (by norm_num) (by norm_num), regularizedGramResolvent_zero]
  norm_num

/-- Exact feasible-set elimination: Z₀=2Z recovers the privacy SDP. -/
theorem finiteAlphabet_unified_sdp_zero_iff (s : Score μ p) {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosDef) (G : Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin p) (Fin p) ℝ) :
    (∃ T, finiteAlphabetUnifiedSDPFeasible μ s W 0 G T Z) ↔
      finiteAlphabetPrivacySDPFeasible μ s W G ((2 : ℝ) • Z) := by
  constructor
  · rintro ⟨T, h⟩
    have hb := ((finiteAlphabet_unified_firstBlock_zero μ h.1.1).mp h.2.2.2.1).conjTranspose_mul_mul_same
      (finiteAlphabetScoreMatrix μ s)
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul] at hb
    have hh := weightedInverseLoss_block_mono hW h.2.2.2.2 hb
    refine ⟨h.1, h.2.2.1.smul (by norm_num), ?_⟩
    exact (weightedInverseLoss_block_scale hW (by norm_num : (0 : ℝ) < 2)).mp hh
  · intro h
    refine ⟨(2 : ℝ) • G, ⟨h.1, h.1.1.smul (by norm_num), ?_, ?_, ?_⟩⟩
    · convert! h.2.1.smul (by norm_num : (0 : ℝ) ≤ 1/2) using 1
      simp only [smul_smul]
      norm_num
    · apply (finiteAlphabet_unified_firstBlock_zero μ h.1.1).mpr
      simp only [sub_self]
      exact Matrix.PosSemidef.zero
    · have hh := (weightedInverseLoss_block_scale hW (by norm_num : (0 : ℝ) < 2)).mpr h.2.2
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using hh

/-- The same elimination preserves the objective, including all feasible slacks. -/
theorem finiteAlphabet_unified_sdp_zero_objective (Z : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.trace ((2 : ℝ) • Z)/2 = Matrix.trace Z := by
  rw [Matrix.trace_smul]
  simp only [smul_eq_mul]
  ring

end FormalDP
