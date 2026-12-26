import FormalDP.Statistics.Models.BinomialThree
import FormalDP.Papers.PreciseEfficiency.Reductions.Spherical
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local
import FormalDP.Papers.PreciseEfficiency.Efficiency.Compact.Minimax

/-! # Binomial(3, q) at q=1/2
Manuscript: `eq:trans-binomial-three-constant`, `eq:trans-binomial-three-nonadditivity`.
The constants below concern the actual observation law and full statistic class.
The actual DQM, local minimax and regular-compact minimax bridges are verified below. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP

def binomialThreeThreshold (lam : ℝ) : ℝ :=
  if lam ≤ 4 then 3*lam/(lam+2) else 6*lam/(lam+8)

def binomialThreeSamplingFormula (lam : ℝ) : ℝ :=
  if lam ≤ 4 then (lam+2)/(9*lam) else (lam+8)/(12*(lam+2))

theorem binomialThreeThreshold_pos {lam : ℝ} (hlam : 0 < lam) : 0 < binomialThreeThreshold lam := by
  unfold binomialThreeThreshold
  split <;> positivity

theorem binomialThreeThreshold_low {lam : ℝ} (hlam : 0 < lam) (h : lam ≤ 4) :
    binomialThreeThreshold lam ≤ 2 := by
  rw [binomialThreeThreshold, ite_eq_left h]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem binomialThreeThreshold_high {lam : ℝ} (h : 4 < lam) :
    2 ≤ binomialThreeThreshold lam ∧ binomialThreeThreshold lam < 6 := by
  rw [binomialThreeThreshold, ite_eq_right (not_le.mpr h)]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith

theorem binomialThreeScore_threshold {lam : ℝ} (hlam : 0 < lam) :
    (∫ x, max (‖binomialThreeScore.toFun x‖/binomialThreeThreshold lam-1) 0
      ∂binomialThreeCenterLaw) = 2/lam := by
  rw [binomialThreeScore_radial_integral (fun r => max (r/binomialThreeThreshold lam-1) 0)]
  have ht := binomialThreeThreshold_pos hlam
  by_cases h : lam ≤ 4
  · have h2 : 0 ≤ 2/binomialThreeThreshold lam-1 := by
      have hh : 1 ≤ 2/binomialThreeThreshold lam := (le_div_iff₀ ht).mpr (by simpa using binomialThreeThreshold_low hlam h)
      linarith
    have h6 : 0 ≤ 6/binomialThreeThreshold lam-1 := by
      have hh : 1 ≤ 6/binomialThreeThreshold lam := (le_div_iff₀ ht).mpr (by linarith [binomialThreeThreshold_low hlam h])
      linarith
    rw [max_eq_left h2, max_eq_left h6, binomialThreeThreshold, ite_eq_left h]
    field_simp
    ring
  · have hh := binomialThreeThreshold_high (lt_of_not_ge h)
    have h2 : 2/binomialThreeThreshold lam-1 ≤ 0 := by
      have he : 2/binomialThreeThreshold lam ≤ 1 := (div_le_iff₀ ht).mpr (by simpa using hh.1)
      linarith
    have h6 : 0 ≤ 6/binomialThreeThreshold lam-1 := by
      have he : 1 ≤ 6/binomialThreeThreshold lam := (le_div_iff₀ ht).mpr (by linarith [hh.2])
      linarith
    rw [max_eq_right h2, max_eq_left h6, binomialThreeThreshold, ite_eq_right h]
    field_simp
    ring

theorem binomialThreeScore_inversePairing {lam : ℝ} (hlam : 0 < lam) :
    (∫ x, ‖binomialThreeScore.toFun x‖*min ‖binomialThreeScore.toFun x‖ (binomialThreeThreshold lam)
      ∂binomialThreeCenterLaw)⁻¹ = binomialThreeSamplingFormula lam := by
  rw [binomialThreeScore_radial_integral (fun r => r*min r (binomialThreeThreshold lam))]
  by_cases h : lam ≤ 4
  · have ht := binomialThreeThreshold_low hlam h
    rw [min_eq_right ht, min_eq_right (by linarith : binomialThreeThreshold lam ≤ 6),
      binomialThreeThreshold, binomialThreeSamplingFormula, ite_eq_left h]
    simp only [ite_eq_left h]
    field_simp
    ring
  · have ht := binomialThreeThreshold_high (lt_of_not_ge h)
    rw [min_eq_left ht.1, min_eq_right ht.2.le, binomialThreeThreshold,
      binomialThreeSamplingFormula, ite_eq_right h]
    simp only [ite_eq_right h]
    field_simp
    ring

theorem binomialThree_unifiedConstant {lam : ℝ} (hlam : 0 < lam) :
    let hβ : lam/(1+lam) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos hlam (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    unifiedEfficiencyConstant binomialThreeScore (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ =
      ENNReal.ofReal ((lam/(1+lam))*binomialThreeSamplingFormula lam) := by
  dsimp only
  have hsecond : 0 < ∫ x, ‖binomialThreeScore.toFun x‖^2 ∂binomialThreeCenterLaw := by
    rw [binomialThreeScore_secondMoment]
    norm_num
  have hβ0 : 0 < lam/(1+lam) := div_pos hlam (by positivity)
  have hβ1 : lam/(1+lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have htail : (∫ x, max (‖binomialThreeScore.toFun x‖/binomialThreeThreshold lam-1) 0
      ∂binomialThreeCenterLaw) = 2*((1 : ℕ) : ℝ)*(1-lam/(1+lam))/(lam/(1+lam)) := by
    rw [binomialThreeScore_threshold hlam]
    norm_num
    field_simp
    ring
  rw [spherical_unifiedEfficiencyConstant binomialThreeScore binomialThreeScore_isSpherical hsecond
    hβ0 hβ1 (binomialThreeThreshold_pos hlam) htail]
  simp only [Nat.cast_one, one_pow, mul_one, div_eq_mul_inv, binomialThreeScore_inversePairing hlam]

/-- The same clipped statistic attains the full-class optimum. -/
theorem binomialThree_clipped_optimal {lam : ℝ} (hlam : 0 < lam) :
    let hβ : lam/(1+lam) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos hlam (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation binomialThreeScore
        (clippedScoreStatistic binomialThreeScore (binomialThreeThreshold lam) (binomialThreeThreshold_pos hlam)) hβ) =
      unifiedEfficiencyConstant binomialThreeScore (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ := by
  dsimp only
  have hsecond : 0 < ∫ x, ‖binomialThreeScore.toFun x‖^2 ∂binomialThreeCenterLaw := by
    rw [binomialThreeScore_secondMoment]
    norm_num
  apply clippedScoreStatistic_unified_optimal _ binomialThreeScore_isSpherical hsecond
    (div_pos hlam (by positivity)) ((div_lt_one (by positivity)).mpr (by linarith))
    (binomialThreeThreshold_pos hlam)
  rw [binomialThreeScore_threshold hlam]
  norm_num
  field_simp
  ring

theorem binomialThreeSamplingFormula_gap {lam : ℝ} (hlam : 0 < lam) :
    binomialThreeSamplingFormula lam-(1/12+2/(9*lam)) =
      if lam ≤ 4 then 1/36 else (5*lam-8)/(18*lam*(lam+2)) := by
  unfold binomialThreeSamplingFormula
  split <;> field_simp <;> ring

theorem binomialThreeSamplingFormula_strict_gap {lam : ℝ} (hlam : 0 < lam) :
    1/12+2/(9*lam) < binomialThreeSamplingFormula lam := by
  have he := binomialThreeSamplingFormula_gap hlam
  have hh : 0 < binomialThreeSamplingFormula lam-(1/12+2/(9*lam)) := by
    rw [he]
    split
    · norm_num
    · apply div_pos (by linarith) (by positivity)
  linarith

theorem binomialThree_privateConstant :
    privateEfficiencyConstant binomialThreeScore (1 : Matrix (Fin 1) (Fin 1) ℝ) = ENNReal.ofReal (2/9) := by
  have hsecond : 0 < ∫ x, ‖binomialThreeScore.toFun x‖^2 ∂binomialThreeCenterLaw := by
    rw [binomialThreeScore_secondMoment]
    norm_num
  rw [spherical_privateEfficiencyConstant _ binomialThreeScore_isSpherical hsecond,
    binomialThreeScore_normMean]
  norm_num

theorem binomialThree_samplingConstant :
    unifiedEfficiencyConstant binomialThreeScore (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (1/12) := by
  have hI : (operatorMatrix 1 (fisherInformation binomialThreeScore)).PosDef := by
    rw [binomialThreeScore_fisher]
    exact Matrix.PosDef.one.smul (by norm_num)
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher _ Matrix.PosSemidef.one hI, binomialThreeScore_fisher,
    finiteInverseLoss_smul_information _ Matrix.PosDef.one (by norm_num : (0 : ℝ) < 12)]
  norm_num [finiteInverseLoss]

/-- Both branches agree at the transition, which is included in the low branch. -/
theorem binomialThree_breakpoint :
    binomialThreeThreshold 4 = 2 ∧ binomialThreeSamplingFormula 4 = 1/6 ∧
      6*(4 : ℝ)/(4+8) = 2 ∧ (4+8 : ℝ)/(12*(4+2)) = 1/6 := by
  norm_num [binomialThreeThreshold, binomialThreeSamplingFormula]

theorem binomialThreeSamplingFormula_atTop :
    Tendsto binomialThreeSamplingFormula atTop (𝓝 (1/12)) := by
  have hh : Tendsto (fun l : ℝ => (1+8*l⁻¹)/(12*(1+2*l⁻¹))) atTop (𝓝 (1/12)) := by
    have hi : Tendsto (fun l : ℝ => l⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hn : Tendsto (fun l : ℝ => 1+8*l⁻¹) atTop (𝓝 (1+8*0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hi)
    have hd : Tendsto (fun l : ℝ => 12*(1+2*l⁻¹)) atTop (𝓝 (12*(1+2*0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hi))
    convert! hn.div hd (by norm_num) using 1
    norm_num
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (4 : ℝ)] with l hl
  rw [binomialThreeSamplingFormula, ite_eq_right (not_le.mpr hl)]
  field_simp

theorem binomialThreeSamplingFormula_private_limit :
    Tendsto (fun l => l*binomialThreeSamplingFormula l) (𝓝[>] (0 : ℝ)) (𝓝 (2/9)) := by
  have hh : Tendsto (fun l : ℝ => (l+2)/9) (𝓝[>] 0) (𝓝 (2/9)) := by
    have hc : Continuous (fun l : ℝ => (l+2)/9) := by fun_prop
    convert! (hc.tendsto (0 : ℝ)).mono_left (inf_le_left : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) using 1
    norm_num
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 4)).filter_mono inf_le_left] with l hl h4
  have hl0 : 0 < l := hl
  rw [binomialThreeSamplingFormula, ite_eq_left h4.le]
  field_simp

/-- The DQM representation retains the actual-law variational constant. -/
theorem binomialThreeDQM_unifiedConstant (θ : binomialThreeDomain)
    (W : Matrix (Fin 1) (Fin 1) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant (binomialThreeDQM.score θ) W hβ =
      unifiedEfficiencyConstant (binomialThreeParametricScore (binomialThreeRealParameter θ)) W hβ := by
  have htransport {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Score μ 1) (t : Score ν 1) (hμ : μ = ν) (hf : s.toFun = t.toFun) :
      unifiedEfficiencyConstant s W hβ = unifiedEfficiencyConstant t W hβ := by
    subst ν
    have he : s = t := by
      cases s
      cases t
      cases hf
      rfl
    rw [he]
  exact htransport _ _ (binomialThreeDQM_law θ) (binomialThreeDQM_score θ)

/-- All-regime local minimax efficiency for the actual binomial law.
The law is clipped to [0,1] outside the open domain; admissible windows are eventually inside. -/
theorem binomialThree_local_minimax_tendsto (θ₀ : binomialThreeDomain)
    (W : E 1 →L[ℝ] E 1) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => binomialThreeExtendedLaw (θ 0)) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (binomialThreeParametricScore (binomialThreeRealParameter θ₀))
        (operatorMatrix 1 W) hβ)) := by
  have hh := binomialThreeDQM.unifiedLocal_minimax_tendsto θ₀
    (binomialThreeDQM_densityL1_contDiff 1) W hW (binomialThreeDQM_fisher_posDef θ₀)
    R ρ hρ hR hbudget hradius hβ hshare
  rw [binomialThreeDQM_unifiedConstant] at hh
  apply hh.congr'
  filter_upwards [affineParameterWindows_eventually_subset binomialThreeDomain_isOpen θ₀.val θ₀.property
    (fun n => (R n : ℝ)) (fun n => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)))
    (fun n => Real.sqrt_nonneg _) hradius] with n hn
  apply congrArg (ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹) * ·)
  apply privateMinimaxRisk_congr_law
  rintro θ ⟨u, hu, rfl⟩
  exact binomialThreeDQM_extendedLaw ⟨_, hn u hu⟩


theorem binomialThree_centerConstant (W : Matrix (Fin 1) (Fin 1) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant (binomialThreeParametricScore (binomialThreeRealParameter binomialThreeCenter)) W hβ =
      unifiedEfficiencyConstant binomialThreeScore W hβ := by
  have hf : (binomialThreeParametricScore (binomialThreeRealParameter binomialThreeCenter)).toFun =
      binomialThreeScore.toFun := by
    funext x
    exact binomialThreeParametricScore_center x
  have hscore {μ : Measure ℕ} (r t : Score μ 1) (h : r.toFun = t.toFun) : r = t := by
    cases r
    cases t
    cases h
    rfl
  have he := hscore (binomialThreeParametricScore (binomialThreeRealParameter binomialThreeCenter)) binomialThreeScore hf
  rw [he]
  rfl

/-- The original local minimax limit at q=1/2 uses the already identified piecewise constant. -/
theorem binomialThreeCenter_local_minimax_tendsto
    (W : E 1 →L[ℝ] E 1) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => binomialThreeExtendedLaw (θ 0)) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = binomialThreeCenter.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant binomialThreeScore
        (operatorMatrix 1 W) hβ)) := by
  have hh := binomialThree_local_minimax_tendsto binomialThreeCenter W hW R ρ hρ hR hbudget hradius hβ hshare
  rw [binomialThree_centerConstant] at hh
  exact hh

/-- Absolute compact minimax efficiency on regular compact subsets of the open parameter interval. -/
theorem binomialThree_compact_minimax_tendsto
    {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ binomialThreeDomain) (hregular : K = closure (interior K))
    {W : Matrix (Fin 1) (Fin 1) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => binomialThreeExtendedLaw (θ 0)) id n (ρ n)
        ((operatorMatrix 1).symm W) K) atTop
      (𝓝 (⨆ θ : K, unifiedEfficiencyConstant
        (binomialThreeParametricScore (binomialThreeRealParameter ⟨θ.val, hKU θ.property⟩)) W hβ)) := by
  have hh := binomialThreeDQM.compactMinimax_tendsto (binomialThreeDQM_densityL1_contDiff 1)
    hK hne hKU hregular hW hW0 hβ (fun θ _ => binomialThreeDQM_fisher_posDef θ)
    (binomialThreeDQM_injOn.mono hKU) binomialThreeDQM_fisher_continuous.continuousOn ρ hρ hb hshare
  have heq : (⨆ θ : {θ : binomialThreeDomain | θ.val ∈ K},
      unifiedEfficiencyConstant (binomialThreeDQM.score θ.val) W hβ) =
      ⨆ θ : K, unifiedEfficiencyConstant (binomialThreeParametricScore (binomialThreeRealParameter ⟨θ.val, hKU θ.property⟩)) W hβ := by
    apply le_antisymm
    · apply iSup_le
      intro θ
      rw [binomialThreeDQM_unifiedConstant]
      exact le_iSup_of_le (⟨θ.val.val, θ.property⟩ : K) le_rfl
    · apply iSup_le
      intro θ
      apply le_iSup_of_le (⟨⟨θ.val, hKU θ.property⟩, θ.property⟩ :
        {θ : binomialThreeDomain | θ.val ∈ K})
      rw [binomialThreeDQM_unifiedConstant]
  rw [heq] at hh
  apply hh.congr'
  filter_upwards [] with n
  apply congrArg (ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹) * ·)
  apply privateMinimaxRisk_congr_law
  intro θ hθ
  exact binomialThreeDQM_extendedLaw ⟨θ, hKU hθ⟩

/-- Relative compact minimax efficiency is one, with the true parameter-dependent
normalization and all binomial regularity assumptions discharged. -/
theorem binomialThree_compact_relative_tendsto
    {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ binomialThreeDomain) (hregular : K = closure (interior K))
    {W : Matrix (Fin 1) (Fin 1) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n => binomialThreeDQM.compactRelativeMinimaxRisk K W hβ ρ n)
      atTop (𝓝 1) :=
  binomialThreeDQM.compactRelativeMinimax_tendsto (binomialThreeDQM_densityL1_contDiff 1)
    hK hne hKU hregular hW hW0 hβ (fun θ _ => binomialThreeDQM_fisher_posDef θ)
    (binomialThreeDQM_injOn.mono hKU) binomialThreeDQM_fisher_continuous.continuousOn ρ hρ hb hshare


/-- Information of the prescribed statistic agrees with the actual central score representation. -/
theorem binomialThreeDQM_centerStatisticInformation (Φ : UnitDiameterStatistic ℕ (E 1))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedStatisticInformation (binomialThreeDQM.score binomialThreeCenter) Φ hβ =
      unifiedStatisticInformation binomialThreeScore Φ hβ := by
  have htransport {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (r : Score μ 1) (t : Score ν 1) (hμ : μ = ν) (hf : r.toFun = t.toFun) :
      unifiedStatisticInformation r Φ hβ = unifiedStatisticInformation t Φ hβ := by
    subst ν
    have he : r = t := by
      cases r
      cases t
      cases hf
      rfl
    rw [he]
  apply htransport
  · exact binomialThreeDQM_law binomialThreeCenter
  · funext x
    exact binomialThreeParametricScore_center x

/-- A prescribed central statistic has one fixed mean inverse attaining its exact information loss. -/
theorem binomialThreeCenter_exists_fixedStatistic_uniformRisk
    (Φ : UnitDiameterStatistic ℕ (E 1)) {β C : ℝ} (hβ : β ∈ Set.Icc 0 1) (hC : 0 ≤ C)
    (hH : (unifiedStatisticInformation binomialThreeScore Φ hβ).PosDef)
    (hL : extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation binomialThreeScore Φ hβ) = ENNReal.ofReal C) :
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      binomialThreeDQM.IsStatisticMeanInverse binomialThreeCenter Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (binomialThreeExtendedLaw (θ 0)) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*Real.sqrt
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
          let θ := binomialThreeCenter.val+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (binomialThreeExtendedLaw (θ 0)) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-C| < ε := by
  let M := binomialThreeDQM
  let θb := binomialThreeCenter
  have hlaw (θ : binomialThreeDomain) : (Measure.count : Measure ℕ).withDensity
      (fun x => (M.density θ.val x : ℝ≥0∞)) = binomialThreeExtendedLaw (θ.val 0) :=
    binomialThreeDQM_extendedLaw θ
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hinfo := binomialThreeDQM_centerStatisticInformation Φ hβ
  have hH' : (unifiedStatisticInformation (M.score θb) Φ hβ).PosDef := by
    rw [hinfo]
    exact hH
  have hL' : extendedInverseLoss (operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)))
      (unifiedStatisticInformation (M.score θb) Φ hβ) = ENNReal.ofReal C := by
    rw [hid, hinfo]
    exact hL
  obtain ⟨F, hm, hi, hp, hf, hr⟩ := M.exists_fixedStatistic_exact_uniformRisk
    (binomialThreeDQM_densityL1_contDiff 1) θb Φ _ hW hβ hC hH' hL'
  refine ⟨F, hm, hi, hp, ?_, ?_⟩
  · intro n ρ θ
    obtain ⟨L, B, hF, hleft, hd⟩ := hi
    exact gaussianEstimator_quadraticRisk_ne_top Φ n ρ hF hm _ hW θ
  · intro R ρ hρ hbudget hradius hshare ε hε
    let scale := fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))
    let A := fun n => {θ : binomialThreeDomain | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = binomialThreeCenter.val+scale n • u}
    have he (n : ℕ) : ((n : ℝ)*Real.sqrt (ρ n))^2 = (n : ℝ)^2*ρ n := by
      rw [mul_pow, Real.sq_sqrt (hρ n).le]
    have hscale := commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hbudget
    have hA := affineParameterWindows_shrink θb (fun n => (R n : ℝ)) scale
      (fun n => Real.sqrt_nonneg _) hradius
    have hh := hr A ρ hA (Eventually.of_forall hρ) (by simpa only [he] using hscale)
      (by simpa only [he, samplingShare_budget_eq _ (hρ _).le] using hshare) ε hε
    have hdom := affineParameterWindows_eventually_subset binomialThreeDomain_isOpen θb.val θb.property
      (fun n => (R n : ℝ)) scale (fun n => Real.sqrt_nonneg _) hradius
    filter_upwards [hh, hdom] with n hn hd
    intro u hu
    have ht := hn ⟨binomialThreeCenter.val+scale n • u, hd u hu⟩ ⟨u, hu, rfl⟩
    rw [hlaw ⟨binomialThreeCenter.val+scale n • u, hd u hu⟩] at ht
    simpa only [he] using ht


/-- The prescribed optimal clipping and one mean inverse attain the exact central risk. -/
theorem binomialThreeCenter_exists_clipped_uniformRisk {lam : ℝ} (hlam : 0 < lam) :
    let Φ := clippedScoreStatistic binomialThreeScore (binomialThreeThreshold lam) (binomialThreeThreshold_pos hlam)
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      binomialThreeDQM.IsStatisticMeanInverse binomialThreeCenter Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (binomialThreeExtendedLaw (θ 0)) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*Real.sqrt
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 (lam/(1+lam))) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
          let θ := binomialThreeCenter.val+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (binomialThreeExtendedLaw (θ 0)) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-(lam/(1+lam))*binomialThreeSamplingFormula lam| < ε := by
  have hβ0 : 0 < lam/(1+lam) := div_pos hlam (by positivity)
  have hβ1 : lam/(1+lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hC : 0 ≤ (lam/(1+lam))*binomialThreeSamplingFormula lam := by
    unfold binomialThreeSamplingFormula
    split <;> positivity
  apply binomialThreeCenter_exists_fixedStatistic_uniformRisk _ ⟨hβ0.le, hβ1.le⟩ hC
  · apply clippedScoreStatistic_information_posDef _ binomialThreeScore_isSpherical _
      (binomialThreeThreshold_pos hlam) _
    rw [binomialThreeScore_secondMoment]
    norm_num
  · exact (binomialThree_clipped_optimal hlam).trans (binomialThree_unifiedConstant hlam)

/-- The measurable clipped version agrees pointwise at every positive-mass atom. -/
theorem binomialThree_clipped_apply {t : ℝ} (ht : 0 < t) {x : ℕ} (hx : x ≤ 3) :
    (clippedScoreStatistic binomialThreeScore t ht).toFun x 0 =
      binomialThreeScoreValue x/(2*max t |binomialThreeScoreValue x|) := by
  have hh := (binomialThreeCenter_ae_iff _).mp (clippedScoreStatistic_ae_eq binomialThreeScore ht)
  have he : (clippedScoreStatistic binomialThreeScore t ht).toFun x =
      clippedScoreVector t (binomialThreeScore.toFun x) := by
    interval_cases x
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2
  rw [he]
  simp [clippedScoreVector, binomialThreeScore, norm_smul, Real.norm_eq_abs,
    EuclideanSpace.basisFun_apply, div_eq_mul_inv, mul_comm]

theorem binomialThree_clipped_coordinates_low {lam : ℝ} (hlam : 0 < lam) (h : lam ≤ 4) (i : Fin 4) :
    (clippedScoreStatistic binomialThreeScore (binomialThreeThreshold lam) (binomialThreeThreshold_pos hlam)).toFun i.val 0 =
      (![-1/2, -1/2, 1/2, 1/2] : Fin 4 → ℝ) i := by
  rw [binomialThree_clipped_apply _ (by omega)]
  have h2 := binomialThreeThreshold_low hlam h
  have h6 : binomialThreeThreshold lam ≤ 6 := by linarith
  fin_cases i <;> norm_num [binomialThreeScoreValue, max_eq_right h2, max_eq_right h6]

theorem binomialThree_clipped_coordinates_high {lam : ℝ} (h : 4 ≤ lam) (i : Fin 4) :
    (clippedScoreStatistic binomialThreeScore (binomialThreeThreshold lam)
      (binomialThreeThreshold_pos (by linarith : 0 < lam))).toFun i.val 0 =
      (![-1/2, -(lam+8)/(6*lam), (lam+8)/(6*lam), 1/2] : Fin 4 → ℝ) i := by
  by_cases he : lam = 4
  · subst lam
    rw [binomialThree_clipped_coordinates_low (by norm_num) (by norm_num)]
    fin_cases i <;> norm_num
  have h4 : 4 < lam := lt_of_le_of_ne h (Ne.symm he)
  rw [binomialThree_clipped_apply _ (by omega)]
  have ht := binomialThreeThreshold_high h4
  fin_cases i <;> norm_num [binomialThreeScoreValue, max_eq_left ht.1, max_eq_right ht.2.le]
  all_goals rw [binomialThreeThreshold, ite_eq_right (not_le.mpr h4)]
  all_goals field_simp
  all_goals ring

theorem binomialThree_direction_privateLoss :
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation binomialThreeScore (directionStatistic binomialThreeScore)
        (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) = ENNReal.ofReal (2/9) := by
  have hm : 0 < ∫ x, ‖binomialThreeScore.toFun x‖ ∂binomialThreeCenterLaw := by
    rw [binomialThreeScore_normMean]
    norm_num
  rw [directionStatistic_privateLoss _ binomialThreeScore_isSpherical (by decide) hm,
    binomialThreeScore_normMean]
  norm_num

theorem binomialThree_direction_information_posDef :
    (unifiedStatisticInformation binomialThreeScore (directionStatistic binomialThreeScore)
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).PosDef := by
  have hid : operatorMatrix 1 (gram (ContinuousLinearMap.id ℝ (E 1))) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have he : gram (ContinuousLinearMap.id ℝ (E 1)) = ContinuousLinearMap.id ℝ (E 1) := by simp [gram]
    rw [he]
    exact LinearMap.toMatrix_id _
  rw [unifiedStatisticInformation_zero, directionStatistic_scoreOperator _ binomialThreeScore_isSpherical (by decide),
    binomialThreeScore_normMean, gram_real_smul, map_smul, hid, smul_smul]
  exact Matrix.PosDef.one.smul (by norm_num)

theorem binomialThree_clipped_samplingLoss :
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation binomialThreeScore (clippedScoreStatistic binomialThreeScore 6 (by norm_num))
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) = ENNReal.ofReal (1/12) := by
  have hpair : (∫ x, ‖binomialThreeScore.toFun x‖*min ‖binomialThreeScore.toFun x‖ 6 ∂binomialThreeCenterLaw) = 12 := by
    rw [binomialThreeScore_radial_integral (fun r => r*min r 6)]
    norm_num
  have hcross : 0 < ∫ x, ‖binomialThreeScore.toFun x‖*unitClip (‖binomialThreeScore.toFun x‖/6) ∂binomialThreeCenterLaw := by
    have hh : 0 < ∫ x, ‖binomialThreeScore.toFun x‖*min ‖binomialThreeScore.toFun x‖ 6 ∂binomialThreeCenterLaw := by
      rw [hpair]
      norm_num
    rw [integral_radius_min (Eventually.of_forall (fun x => norm_nonneg (binomialThreeScore.toFun x))) (by norm_num : (0 : ℝ) < 6)] at hh
    linarith
  rw [clippedScoreStatistic_samplingLoss _ binomialThreeScore_isSpherical (by decide) (by norm_num) hcross,
    hpair, binomialThreeScore_radial_integral (fun r => (min r 6)^2)]
  norm_num

/-- A fixed statistic attains the central private endpoint in actual local risk. -/
theorem binomialThreeCenter_exists_private_uniformRisk :
    let Φ := directionStatistic binomialThreeScore
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      binomialThreeDQM.IsStatisticMeanInverse binomialThreeCenter Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (binomialThreeExtendedLaw (θ 0)) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*Real.sqrt
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 (0 : ℝ)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
          let θ := binomialThreeCenter.val+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (binomialThreeExtendedLaw (θ 0)) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-(2/9)| < ε := by
  apply binomialThreeCenter_exists_fixedStatistic_uniformRisk _ (by norm_num) (by norm_num)
  · exact binomialThree_direction_information_posDef
  · exact binomialThree_direction_privateLoss

/-- A fixed statistic attains the central sampling endpoint in actual local risk. -/
theorem binomialThreeCenter_exists_sampling_uniformRisk :
    let Φ := clippedScoreStatistic binomialThreeScore 6 (by norm_num)
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      binomialThreeDQM.IsStatisticMeanInverse binomialThreeCenter Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (binomialThreeExtendedLaw (θ 0)) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*Real.sqrt
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 (1 : ℝ)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
          let θ := binomialThreeCenter.val+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (binomialThreeExtendedLaw (θ 0)) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-(1/12)| < ε := by
  apply binomialThreeCenter_exists_fixedStatistic_uniformRisk _ (by norm_num) (by norm_num)
  · apply clippedScoreStatistic_information_posDef _ binomialThreeScore_isSpherical _ (by norm_num) _
    rw [binomialThreeScore_secondMoment]
    norm_num
  · exact binomialThree_clipped_samplingLoss

end FormalDP
