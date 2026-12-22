import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.ScoreConfiguration
import FormalDP.LinearAlgebra.SchurLoss

/-!
# Finite-alphabet privacy SDP

`prop:fin-alphabet-sdp`: exact centered-Gram feasibility, Schur trace objective,
and an attained minimum under the original positive Fisher and weight hypotheses.
-/
noncomputable section
open MeasureTheory
open scoped Matrix MatrixOrder
namespace FormalDP
variable {m p : ℕ} (μ : Measure (Fin m)) [IsProbabilityMeasure μ]

/-- The matrix information image of all centered configurations. -/
def finiteAlphabetInformationImage (s : Score μ p) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  (fun G => (finiteAlphabetScoreMatrix μ s).transpose * G * finiteAlphabetScoreMatrix μ s) ''
    finiteAlphabetGramRegion (finiteAlphabetProbability μ)

/-- No closure or Hilbert dimension is lost by passing to the finite SDP Gram. -/
theorem finiteAlphabet_diameter_generators (s : Score μ p) :
    operatorMatrix p '' diameterInformationGenerators s = finiteAlphabetInformationImage μ s := by
  ext J
  constructor
  · rintro ⟨K, ⟨d, Φ, rfl⟩, rfl⟩
    obtain ⟨Ψ, hc, he⟩ := finiteAlphabet_centered_statistic μ s Φ
    refine ⟨Matrix.gram ℝ Ψ.toFun, finiteAlphabetGram_mem Ψ.toFun hc Ψ.diameter_le, ?_⟩
    dsimp only
    rw [← finiteAlphabet_statisticGram μ s Ψ, ← statisticScoreMatrix_gram, he, statisticScoreMatrix_gram]
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨v, hc, hd, he⟩ := finiteAlphabetGram_exists_realization hG
    let Φ : UnitDiameterStatistic (Fin m) (E m) := ⟨v, measurable_of_finite v, hd⟩
    refine ⟨gram (scoreOperator s Φ.toFun (Φ.memLp μ 2)), ⟨m, Φ, rfl⟩, ?_⟩
    rw [finiteAlphabet_statisticGram]
    exact congrArg (fun G => (finiteAlphabetScoreMatrix μ s).transpose * G * finiteAlphabetScoreMatrix μ s) he

/-- The finite-alphabet information image is already compact. -/
theorem finiteAlphabetInformationImage_isCompact (s : Score μ p) :
    IsCompact (finiteAlphabetInformationImage μ s) := by
  apply (finiteAlphabetGramRegion_isCompact (finiteAlphabetProbability_nonneg μ) (finiteAlphabetProbability_sum μ)).image
  fun_prop

/-- Exact identification with the manuscript's closed information region. -/
theorem finiteAlphabet_diameterInformationRegion (s : Score μ p) :
    diameterMatrixInformationRegion s = finiteAlphabetInformationImage μ s := by
  rw [diameterMatrixInformationRegion, finiteAlphabet_diameter_generators,
    (finiteAlphabetInformationImage_isCompact μ s).isClosed.closure_eq]

/-- The original privacy SDP feasibility conditions, including PSD G and Z. -/
def finiteAlphabetPrivacySDPFeasible (s : Score μ p) (W : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  G ∈ finiteAlphabetGramRegion (finiteAlphabetProbability μ) ∧ Z.PosSemidef ∧
    (Matrix.fromBlocks ((finiteAlphabetScoreMatrix μ s).transpose*G*finiteAlphabetScoreMatrix μ s)
      (CFC.sqrt W) (CFC.sqrt W) Z).PosSemidef

/-- `prop:fin-alphabet-sdp`: the trace minimum is attained and is exactly twice
 the privacy constant; every feasible point has no smaller trace. -/
theorem finiteAlphabet_privacy_sdp (s : Score μ p) {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosDef) (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    ∃ G Z, finiteAlphabetPrivacySDPFeasible μ s W G Z ∧
      privateEfficiencyConstant s W = ENNReal.ofReal (Matrix.trace Z/2) ∧
      ∀ G' Z', finiteAlphabetPrivacySDPFeasible μ s W G' Z' → Matrix.trace Z ≤ Matrix.trace Z' := by
  obtain ⟨J, hJ, hm, hf⟩ := diameterMatrixInformationRegion_exists_finite_loss_min s hW.posSemidef hI
  have hjp := posDef_of_extendedInverseLoss_ne_top hW (diameterMatrixInformationRegion_posSemidef s hJ) hf
  have hjimage := hJ
  rw [finiteAlphabet_diameterInformationRegion μ s] at hjimage
  obtain ⟨G, hG, hGJ⟩ := hjimage
  obtain ⟨Z, hZ, hblock, hz⟩ := weightedInverseLoss_block_attained hW hjp
  refine ⟨G, Z, ⟨hG, hZ, ?_⟩, ?_, ?_⟩
  · simpa only [hGJ] using hblock
  · rw [privateEfficiencyConstant_eq_of_min s W hJ hm, extendedInverseLoss_eq_finite hW.posSemidef hjp, hz]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
  · intro G' Z' hfeas
    obtain ⟨hjp', htrace⟩ := weightedInverseLoss_block_trace hW hfeas.2.2
    have hj' : (finiteAlphabetScoreMatrix μ s).transpose*G'*finiteAlphabetScoreMatrix μ s ∈ diameterMatrixInformationRegion s := by
      rw [finiteAlphabet_diameterInformationRegion μ s]
      exact ⟨G', hfeas.1, rfl⟩
    have hle := isMinOn_iff.mp hm _ hj'
    rw [extendedInverseLoss_eq_finite hW.posSemidef hjp,
      extendedInverseLoss_eq_finite hW.posSemidef hjp'] at hle
    rw [hz]
    exact ((ENNReal.ofReal_le_ofReal_iff (finiteInverseLoss_nonneg hW.posSemidef hjp')).mp hle).trans htrace

end FormalDP
