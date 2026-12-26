import FormalDP.Statistics.Models.LogisticLocation
import FormalDP.Papers.PreciseEfficiency.Reductions.Spherical
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local
import FormalDP.Papers.PreciseEfficiency.Efficiency.Compact.Minimax

/-! # Logistic location clipping formulas
Manuscript: `eq:trans-logistic-threshold`, `eq:trans-logistic-constant`,
`eq:trans-logistic-nonadditivity`. The explicit formula is identified with
the actual variational optimum by the spherical clipped-score reduction.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP

/-- The standardized clipping threshold in the original lambda normalization. -/
def logisticThreshold (lam : ℝ) : ℝ := (Real.sqrt (1+lam)-1)/(Real.sqrt (1+lam)+1)

theorem logisticThreshold_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    logisticThreshold lam ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr : 1 < Real.sqrt (1+lam) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1+lam), Real.sqrt_nonneg (1+lam)]
  unfold logisticThreshold
  constructor
  · exact div_pos (by linarith) (by positivity)
  · exact (div_lt_one (by positivity)).mpr (by linarith)

/-- Polynomial form of the clipping equation, with no denominator cancellation hidden. -/
theorem logisticThreshold_equation {lam : ℝ} (hlam : 0 < lam) :
    lam*(1-logisticThreshold lam)^2 = 4*logisticThreshold lam := by
  have hr := Real.sq_sqrt (by linarith : 0 ≤ 1+lam)
  have hd : Real.sqrt (1+lam)+1 ≠ 0 := by positivity
  unfold logisticThreshold
  field_simp
  nlinarith

theorem logisticThreshold_tail_equation {lam : ℝ} (hlam : 0 < lam) :
    (1-logisticThreshold lam)^2/(2*logisticThreshold lam) = 2/lam := by
  have ha := (logisticThreshold_mem_Ioo hlam).1.ne'
  have hl := hlam.ne'
  field_simp
  nlinarith [logisticThreshold_equation hlam]

/-- The explicit root is the unique clipping threshold between zero and one. -/
theorem logisticThreshold_unique {lam a : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (he : lam*(1-a)^2 = 4*a) :
    a = logisticThreshold lam := by
  have ht := logisticThreshold_mem_Ioo hlam
  have hroot := logisticThreshold_equation hlam
  have hf : (a-logisticThreshold lam)*(lam*(a+logisticThreshold lam-2)-4) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hf with hh | hh
  · exact sub_eq_zero.mp hh
  · have hn : lam*(a+logisticThreshold lam-2) < 0 := mul_neg_of_pos_of_neg hlam (by linarith [ha.2, ht.2])
    linarith

/-- The second radical expression in the manuscript selects the same smaller root. -/
theorem logisticThreshold_alternative {lam : ℝ} (hlam : 0 < lam) :
    logisticThreshold lam = 1+2/lam-Real.sqrt ((1+2/lam)^2-1) := by
  let a := logisticThreshold lam
  let q := 1+2/lam
  have ha := logisticThreshold_mem_Ioo hlam
  have he := logisticThreshold_equation hlam
  have hl := hlam.ne'
  have hlin : a^2-2*q*a+1 = 0 := by
    dsimp [q, a]
    field_simp
    nlinarith
  have hq : 1 < q := by dsimp [q]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hlam]
  have hp : 0 ≤ q-a := by dsimp [a]; linarith [ha.2]
  have hsq : (q-a)^2 = q^2-1 := by nlinarith
  change a = q-Real.sqrt (q^2-1)
  rw [← hsq, Real.sqrt_sq hp]
  ring

/-- The manuscript's sampling-normalized expression, identified with the optimum below. -/
def logisticSamplingFormula (s lam : ℝ) : ℝ :=
  6*s^2/(logisticThreshold lam*(3-(logisticThreshold lam)^2))

theorem logisticThreshold_denominator_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < 3-(logisticThreshold lam)^2 := by
  have ha := logisticThreshold_mem_Ioo hlam
  nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)]

/-- Exact algebraic nonadditivity of the sampling-normalized constant. -/
theorem logisticSamplingFormula_gap {s lam : ℝ} (hlam : 0 < lam) :
    logisticSamplingFormula s lam-(3*s^2+8*s^2/lam) =
      s^2*((1-logisticThreshold lam)^2*(2*logisticThreshold lam+3))/(3-(logisticThreshold lam)^2) := by
  have ha := (logisticThreshold_mem_Ioo hlam).1.ne'
  have hd := (logisticThreshold_denominator_pos hlam).ne'
  have hl := hlam.ne'
  have he := logisticThreshold_equation hlam
  unfold logisticSamplingFormula
  field_simp
  nlinarith [congrArg (fun z : ℝ => z*s^2) he,
    congrArg (fun z : ℝ => z*s^2*(logisticThreshold lam)^2) he]

theorem logisticSamplingFormula_strict_gap {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) :
    3*s^2+8*s^2/lam < logisticSamplingFormula s lam := by
  apply sub_pos.mp
  rw [logisticSamplingFormula_gap hlam]
  have ha := logisticThreshold_mem_Ioo hlam
  exact div_pos (mul_pos (sq_pos_of_pos hs)
    (mul_pos (sq_pos_of_pos (sub_pos.mpr ha.2)) (by linarith [ha.1])))
    (logisticThreshold_denominator_pos hlam)

/-- Rationalization makes the privacy endpoint regular at lambda zero. -/
theorem logisticThreshold_rationalized {lam : ℝ} (hlam : 0 < lam) :
    logisticThreshold lam = lam/(Real.sqrt (1+lam)+1)^2 := by
  have hr := Real.sq_sqrt (by linarith : 0 ≤ 1+lam)
  have hd : Real.sqrt (1+lam)+1 ≠ 0 := by positivity
  unfold logisticThreshold
  field_simp
  nlinarith

theorem logisticThreshold_tendsto_zero : Tendsto logisticThreshold (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous logisticThreshold := by
    unfold logisticThreshold
    have hr : Continuous (fun lam : ℝ => Real.sqrt (1+lam)) := by fun_prop
    exact (hr.sub continuous_const).div (hr.add continuous_const)
      (fun x => ne_of_gt (by positivity))
  convert! hc.continuousAt.tendsto using 1; norm_num [logisticThreshold]

theorem logisticThreshold_tendsto_one : Tendsto logisticThreshold atTop (𝓝 1) := by
  have hr : Tendsto (fun lam : ℝ => Real.sqrt (1+lam)+1) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)).atTop_add tendsto_const_nhds
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_inv_atTop_zero.comp hr).const_mul 2)
  have he (lam : ℝ) : logisticThreshold lam = 1-2*(Real.sqrt (1+lam)+1)⁻¹ := by
    unfold logisticThreshold
    have hd : Real.sqrt (1+lam)+1 ≠ 0 := by positivity
    field_simp
    ring
  simp only [Function.comp_apply, mul_zero, sub_zero] at hh
  convert! hh using 1
  funext lam
  exact he lam

/-- The sampling endpoint of the explicit expression. -/
theorem logisticSamplingFormula_tendsto_atTop (s : ℝ) :
    Tendsto (logisticSamplingFormula s) atTop (𝓝 (3*s^2)) := by
  have hh := (tendsto_const_nhds (x := 6*s^2)).div (logisticThreshold_tendsto_one.mul
    (tendsto_const_nhds.sub (logisticThreshold_tendsto_one.pow 2))) (by norm_num : (1 : ℝ)*(3-1^2) ≠ 0)
  convert! hh using 1; norm_num [logisticSamplingFormula]; ring

/-- Regular expression for lambda times the sampling formula at positive lambda. -/
theorem logisticSamplingFormula_privacy_rewrite {s lam : ℝ} (hlam : 0 < lam) :
    lam*logisticSamplingFormula s lam =
      6*s^2*(Real.sqrt (1+lam)+1)^2/(3-(logisticThreshold lam)^2) := by
  have hr := logisticThreshold_rationalized hlam
  have ha := (logisticThreshold_mem_Ioo hlam).1.ne'
  have hd := (logisticThreshold_denominator_pos hlam).ne'
  have he : lam = logisticThreshold lam*(Real.sqrt (1+lam)+1)^2 := by
    rw [hr]
    field_simp
  unfold logisticSamplingFormula
  conv_lhs => arg 1; rw [he]
  field_simp

/-- The privacy endpoint of the explicit expression is 8s². -/
theorem logisticSamplingFormula_privacy_tendsto (s : ℝ) :
    Tendsto (fun lam => lam*logisticSamplingFormula s lam) (𝓝[>] (0 : ℝ)) (𝓝 (8*s^2)) := by
  have hr : Tendsto (fun lam : ℝ => Real.sqrt (1+lam)+1) (𝓝 (0 : ℝ)) (𝓝 2) := by
    have hc : Continuous (fun lam : ℝ => Real.sqrt (1+lam)+1) := by fun_prop
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using (hc.tendsto (0 : ℝ))
  have hh := ((hr.pow 2).const_mul (6*s^2)).div
    (tendsto_const_nhds.sub (logisticThreshold_tendsto_zero.pow 2)) (by norm_num : (3 : ℝ)-0^2 ≠ 0)
  have hh' : Tendsto (fun lam : ℝ => 6*s^2*(Real.sqrt (1+lam)+1)^2/(3-(logisticThreshold lam)^2))
      (𝓝[>] (0 : ℝ)) (𝓝 (8*s^2)) := by
    convert! hh.mono_left nhdsWithin_le_nhds using 1; norm_num; ring
  apply hh'.congr'
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (logisticSamplingFormula_privacy_rewrite hlam).symm

/-- The actual variational sampling endpoint, independently identified by Fisher information. -/
theorem logisticLocation_samplingConstant (θ s : ℝ) [Fact (0 < s)] :
    unifiedEfficiencyConstant (logisticLocationScore θ s Fact.out) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (3*s^2) := by
  have hs : 0 < s := Fact.out
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher _ Matrix.PosSemidef.one
    (logisticLocationScore_fisher_posDef θ hs), logisticLocationScore_fisher θ hs,
    finiteInverseLoss_smul_information _ Matrix.PosDef.one (by positivity : 0 < 1/(3*s^2))]
  simp [finiteInverseLoss]

/-- The explicit threshold satisfies the integral equation for the actual logistic score. -/
theorem logisticLocation_score_threshold (θ : ℝ) {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) :
    (∫ x, max (‖(logisticLocationScore θ s hs).toFun x‖/(logisticThreshold lam/s)-1) 0
      ∂logisticLocationLaw θ s) = 2/lam := by
  rw [logisticLocationScore_tail θ hs (logisticThreshold_mem_Ioo hlam), logisticThreshold_tail_equation hlam]

/-- The radial inverse pairing is the manuscript's sampling-normalized expression. -/
theorem logisticLocation_inversePairing_formula (θ : ℝ) {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) :
    (∫ x, ‖(logisticLocationScore θ s hs).toFun x‖*
      min ‖(logisticLocationScore θ s hs).toFun x‖ (logisticThreshold lam/s) ∂logisticLocationLaw θ s)⁻¹ =
        logisticSamplingFormula s lam := by
  rw [logisticLocationScore_denominator θ hs (logisticThreshold_mem_Ioo hlam)]
  simp only [logisticSamplingFormula, inv_div]

/-- The actual unified variational constant, with the full competing-statistic class. -/
theorem logisticLocation_unifiedConstant (θ s : ℝ) [Fact (0 < s)]
    {lam : ℝ} (hlam : 0 < lam) :
    let hβ : lam/(1+lam) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos hlam (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    unifiedEfficiencyConstant (logisticLocationScore θ s Fact.out) (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ =
      ENNReal.ofReal ((lam/(1+lam))*logisticSamplingFormula s lam) := by
  dsimp only
  have hs : 0 < s := Fact.out
  have hβ0 : 0 < lam/(1+lam) := div_pos hlam (by positivity)
  have hβ1 : lam/(1+lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ht : 0 < logisticThreshold lam/s := div_pos (logisticThreshold_mem_Ioo hlam).1 hs
  have hsecond : 0 < ∫ x, ‖(logisticLocationScore θ s hs).toFun x‖^2 ∂logisticLocationLaw θ s := by
    rw [logisticLocationScore_secondMoment θ hs]
    positivity
  have htail : (∫ x, max (‖(logisticLocationScore θ s hs).toFun x‖/(logisticThreshold lam/s)-1) 0
      ∂logisticLocationLaw θ s) = 2*((1 : ℕ) : ℝ)*(1-lam/(1+lam))/(lam/(1+lam)) := by
    rw [logisticLocation_score_threshold θ hs hlam]
    norm_num
    field_simp
    ring
  rw [spherical_unifiedEfficiencyConstant _ (logisticLocationScore_isSpherical θ s)
    hsecond hβ0 hβ1 ht htail, logisticLocationScore_denominator θ hs (logisticThreshold_mem_Ioo hlam)]
  congr 1
  simp only [logisticSamplingFormula, Nat.cast_one, one_pow, mul_one]
  have ha0 := (logisticThreshold_mem_Ioo hlam).1.ne'
  have hd := (logisticThreshold_denominator_pos hlam).ne'
  field_simp

/-- The actual bounded clipped score attains the true optimum at every positive finite lambda. -/
theorem logisticLocation_clipped_optimal (θ s : ℝ) [Fact (0 < s)]
    {lam : ℝ} (hlam : 0 < lam) :
    let hβ : lam/(1+lam) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos hlam (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation (logisticLocationScore θ s Fact.out)
        (clippedScoreStatistic (logisticLocationScore θ s Fact.out) (logisticThreshold lam/s)
          (div_pos (logisticThreshold_mem_Ioo hlam).1 Fact.out)) hβ) =
      unifiedEfficiencyConstant (logisticLocationScore θ s Fact.out) (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ := by
  dsimp only
  have hs : 0 < s := Fact.out
  apply clippedScoreStatistic_unified_optimal _ (logisticLocationScore_isSpherical θ s)
  · rw [logisticLocationScore_secondMoment θ hs]
    positivity
  · exact div_pos hlam (by positivity)
  · exact (div_lt_one (by positivity)).mpr (by linarith)
  · rw [logisticLocation_score_threshold θ hs hlam]
    norm_num
    field_simp
    ring

/-- Exact privacy endpoint of the actual information region. -/
theorem logisticLocation_privateConstant (θ s : ℝ) [Fact (0 < s)] :
    privateEfficiencyConstant (logisticLocationScore θ s Fact.out) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (8*s^2) := by
  have hs : 0 < s := Fact.out
  have hsecond : 0 < ∫ x, ‖(logisticLocationScore θ s hs).toFun x‖^2 ∂logisticLocationLaw θ s := by
    rw [logisticLocationScore_secondMoment θ hs]
    positivity
  rw [spherical_privateEfficiencyConstant _ (logisticLocationScore_isSpherical θ s) hsecond,
    logisticLocationScore_normMean θ hs]
  congr 1
  simp only [Nat.cast_one, one_pow, mul_one]
  field_simp
  norm_num

theorem logisticLocation_unifiedConstant_zero (θ s : ℝ) [Fact (0 < s)] :
    unifiedEfficiencyConstant (logisticLocationScore θ s Fact.out) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (8*s^2) := by
  rw [unifiedEfficiencyConstant_zero, logisticLocation_privateConstant θ s]

/-- Transport the variational constant without changing the observation law or score. -/
theorem logisticLocationDQM_unifiedConstant (θ : Set.univ (α := E 1))
    {s : ℝ} [Fact (0 < s)] (W : Matrix (Fin 1) (Fin 1) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant ((logisticLocationDQM s Fact.out).score θ) W hβ =
      unifiedEfficiencyConstant (logisticLocationScore (θ.val 0) s Fact.out) W hβ := by
  have htransport {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (r : Score μ 1) (t : Score ν 1) (hμ : μ = ν) (hf : r.toFun = t.toFun) :
      unifiedEfficiencyConstant r W hβ = unifiedEfficiencyConstant t W hβ := by
    subst ν
    have he : r = t := by
      cases r
      cases t
      cases hf
      rfl
    rw [he]
  exact htransport _ _ (logisticLocationDQM_law θ Fact.out) (logisticLocationDQM_score θ Fact.out)

/-- All-regime local minimax equality on the original affine windows. -/
theorem logisticLocation_local_minimax_tendsto (θ₀ : E 1) {s : ℝ} [Fact (0 < s)]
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
      privateMinimaxRisk (fun θ : E 1 => logisticLocationLaw (θ 0) s) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (logisticLocationScore (θ₀ 0) s Fact.out)
        (operatorMatrix 1 W) hβ)) := by
  have hh := (logisticLocationDQM s Fact.out).unifiedLocal_minimax_tendsto ⟨θ₀, Set.mem_univ _⟩
    (logisticLocationDQM_densityL1_contDiff Fact.out).contDiffOn W hW
    (logisticLocationDQM_fisher_posDef _ Fact.out) R ρ hρ hR hbudget hradius hβ hshare
  rw [logisticLocationDQM_unifiedConstant] at hh
  have hlaw (θ : E 1) : volume.withDensity
      (fun x => ((logisticLocationDQM s Fact.out).density θ x : ℝ≥0∞)) =
        logisticLocationLaw (θ 0) s := logisticLocationDensity_law _ Fact.out
  simpa only [hlaw] using hh

/-- Absolute compact efficiency for the actual location family and any nonzero PSD loss. -/
theorem logisticLocation_compact_minimax_tendsto {s : ℝ} [Fact (0 < s)]
    {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    (hregular : K = closure (interior K))
    {W : Matrix (Fin 1) (Fin 1) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => logisticLocationLaw (θ 0) s) id n (ρ n)
        ((operatorMatrix 1).symm W) K) atTop
      (𝓝 (⨆ θ : K, unifiedEfficiencyConstant (logisticLocationScore (θ.val 0) s Fact.out) W hβ)) := by
  have hh := (logisticLocationDQM s Fact.out).compactMinimax_tendsto
    (logisticLocationDQM_densityL1_contDiff Fact.out).contDiffOn hK hne (Set.subset_univ K) hregular
    hW hW0 hβ (fun θ _ => logisticLocationDQM_fisher_posDef θ Fact.out)
    ((logisticLocationDQM_injOn Fact.out).mono (Set.subset_univ K))
    (logisticLocationDQM_fisher_continuous Fact.out).continuousOn ρ hρ hbudget hshare
  have heq : (⨆ θ : {θ : Set.univ (α := E 1) | θ.val ∈ K},
      unifiedEfficiencyConstant ((logisticLocationDQM s Fact.out).score θ.val) W hβ) =
      ⨆ θ : K, unifiedEfficiencyConstant (logisticLocationScore (θ.val 0) s Fact.out) W hβ := by
    apply le_antisymm
    · apply iSup_le
      intro θ
      rw [logisticLocationDQM_unifiedConstant θ.val]
      exact le_iSup_of_le (⟨θ.val.val, θ.property⟩ : K) le_rfl
    · apply iSup_le
      intro θ
      apply le_iSup_of_le (⟨⟨θ.val, Set.mem_univ _⟩, θ.property⟩ :
        {θ : Set.univ (α := E 1) | θ.val ∈ K})
      rw [logisticLocationDQM_unifiedConstant _]
  rw [heq] at hh
  have hlaw (θ : E 1) : volume.withDensity
      (fun x => ((logisticLocationDQM s Fact.out).density θ x : ℝ≥0∞)) =
        logisticLocationLaw (θ 0) s := logisticLocationDensity_law _ Fact.out
  simpa only [hlaw] using hh

/-- Relative compact minimax efficiency is one for the same actual DQM model. -/
theorem logisticLocation_compact_relative_tendsto {s : ℝ} [Fact (0 < s)]
    {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    (hregular : K = closure (interior K))
    {W : Matrix (Fin 1) (Fin 1) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n => (logisticLocationDQM s Fact.out).compactRelativeMinimaxRisk K W hβ ρ n)
      atTop (𝓝 1) :=
  (logisticLocationDQM s Fact.out).compactRelativeMinimax_tendsto
    (logisticLocationDQM_densityL1_contDiff Fact.out).contDiffOn hK hne (Set.subset_univ K) hregular
    hW hW0 hβ (fun θ _ => logisticLocationDQM_fisher_posDef θ Fact.out)
    ((logisticLocationDQM_injOn Fact.out).mono (Set.subset_univ K))
    (logisticLocationDQM_fisher_continuous Fact.out).continuousOn ρ hρ hbudget hshare


/-- The squared-loss efficiency constant is independent of location, including both endpoints. -/
theorem logisticLocation_unifiedConstant_center (θ t s : ℝ) [Fact (0 < s)]
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant (logisticLocationScore θ s Fact.out) (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ =
      unifiedEfficiencyConstant (logisticLocationScore t s Fact.out) (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ := by
  by_cases h0 : β = 0
  · subst β
    rw [logisticLocation_unifiedConstant_zero θ s, logisticLocation_unifiedConstant_zero t s]
  by_cases h1 : β = 1
  · subst β
    rw [logisticLocation_samplingConstant θ s, logisticLocation_samplingConstant t s]
  have hb0 : 0 < β := lt_of_le_of_ne hβ.1 (Ne.symm h0)
  have hb1 : β < 1 := lt_of_le_of_ne hβ.2 h1
  have hl : 0 < β/(1-β) := div_pos hb0 (sub_pos.mpr hb1)
  have he : (β/(1-β))/(1+β/(1-β)) = β := by
    have hd := (sub_pos.mpr hb1).ne'
    field_simp
    ring
  have hθ := logisticLocation_unifiedConstant θ s hl
  have ht := logisticLocation_unifiedConstant t s hl
  dsimp only at hθ ht
  simpa only [he] using hθ.trans ht.symm

/-- The compact squared-risk limit equals the same constant at any prescribed center. -/
theorem logisticLocation_compact_squaredRisk_tendsto (θ₀ : ℝ) {s : ℝ} [Fact (0 < s)]
    {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    (hregular : K = closure (interior K)) {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => logisticLocationLaw (θ 0) s) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1)) K) atTop
      (𝓝 (unifiedEfficiencyConstant (logisticLocationScore θ₀ s Fact.out)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ)) := by
  have hh := logisticLocation_compact_minimax_tendsto (s := s) hK hne hregular
    Matrix.PosSemidef.one (one_ne_zero : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0) hβ ρ hρ hbudget hshare
  have hid : (operatorMatrix 1).symm (1 : Matrix (Fin 1) (Fin 1) ℝ) = ContinuousLinearMap.id ℝ (E 1) := by
    apply (operatorMatrix 1).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (LinearMap.toMatrix_id _).symm
  rw [hid] at hh
  haveI : Nonempty K := hne.to_subtype
  simpa only [logisticLocation_unifiedConstant_center _ θ₀ s hβ, ciSup_const] using hh

/-- The DQM score retains the same spherical law used in the optimization proof. -/
theorem logisticLocationDQM_score_isSpherical (θ : Set.univ (α := E 1)) {s : ℝ} [Fact (0 < s)] :
    ((logisticLocationDQM s Fact.out).score θ).IsSpherical := by
  intro G
  change ProbabilityTheory.IdentDistrib (logisticLocationScore (θ.val 0) s Fact.out).toFun
    (fun x => G ((logisticLocationScore (θ.val 0) s Fact.out).toFun x))
    (volume.withDensity (fun x => (logisticLocationDensity (θ.val 0) s Fact.out x : ENNReal)))
    (volume.withDensity (fun x => (logisticLocationDensity (θ.val 0) s Fact.out x : ENNReal)))
  rw [logisticLocationDensity_law (θ.val 0) Fact.out]
  exact logisticLocationScore_isSpherical (θ.val 0) s G

/-- Information of a prescribed statistic is unchanged by the DQM law representation. -/
theorem logisticLocationDQM_statisticInformation (θ : Set.univ (α := E 1))
    {s : ℝ} [Fact (0 < s)] (Φ : UnitDiameterStatistic ℝ (E 1))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedStatisticInformation ((logisticLocationDQM s Fact.out).score θ) Φ hβ =
      unifiedStatisticInformation (logisticLocationScore (θ.val 0) s Fact.out) Φ hβ := by
  have htransport {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (r : Score μ 1) (t : Score ν 1) (hμ : μ = ν) (hf : r.toFun = t.toFun) :
      unifiedStatisticInformation r Φ hβ = unifiedStatisticInformation t Φ hβ := by
    subst ν
    have he : r = t := by
      cases r
      cases t
      cases hf
      rfl
    rw [he]
  exact htransport _ _ (logisticLocationDQM_law θ Fact.out) (logisticLocationDQM_score θ Fact.out)

/-- Every positive clipping radius gives positive logistic information. -/
theorem logisticLocationDQM_clippedInformation_posDef (θ : Set.univ (α := E 1))
    {s : ℝ} [Fact (0 < s)] {b β : ℝ} (hb : 0 < b) (hβ : β ∈ Set.Icc 0 1) :
    (unifiedStatisticInformation ((logisticLocationDQM s Fact.out).score θ)
      (clippedScoreStatistic (logisticLocationScore (θ.val 0) s Fact.out) b hb) hβ).PosDef := by
  rw [logisticLocationDQM_statisticInformation]
  apply clippedScoreStatistic_information_posDef _ (logisticLocationScore_isSpherical _ s)
    _ hb hβ
  rw [logisticLocationScore_secondMoment _ Fact.out]
  have hs : 0 < s := Fact.out
  positivity

/-- The direction statistic attains the logistic privacy endpoint. -/
theorem logisticLocation_direction_privateLoss (θ s : ℝ) [Fact (0 < s)] :
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation (logisticLocationScore θ s Fact.out)
        (directionStatistic (logisticLocationScore θ s Fact.out)) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
      ENNReal.ofReal (8*s^2) := by
  have hs : 0 < s := Fact.out
  have hm : 0 < ∫ x, ‖(logisticLocationScore θ s hs).toFun x‖ ∂logisticLocationLaw θ s := by
    rw [logisticLocationScore_normMean θ hs]
    positivity
  rw [directionStatistic_privateLoss _ (logisticLocationScore_isSpherical θ s) (by decide) hm,
    logisticLocationScore_normMean θ hs]
  congr 1
  norm_num
  field_simp
  norm_num

/-- The direction statistic has nondegenerate information at the privacy endpoint. -/
theorem logisticLocation_direction_information_posDef (θ s : ℝ) [Fact (0 < s)] :
    (unifiedStatisticInformation (logisticLocationScore θ s Fact.out)
      (directionStatistic (logisticLocationScore θ s Fact.out))
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).PosDef := by
  have hs : 0 < s := Fact.out
  have hid : operatorMatrix 1 (gram (ContinuousLinearMap.id ℝ (E 1))) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have he : gram (ContinuousLinearMap.id ℝ (E 1)) = ContinuousLinearMap.id ℝ (E 1) := by simp [gram]
    rw [he]
    exact LinearMap.toMatrix_id _
  rw [unifiedStatisticInformation_zero,
    directionStatistic_scoreOperator _ (logisticLocationScore_isSpherical θ s) (by decide),
    logisticLocationScore_normMean θ hs, gram_real_smul, map_smul, hid, smul_smul]
  exact Matrix.PosDef.one.smul (by positivity)

/-- Clipping at the score bound attains the sampling endpoint with a fixed statistic. -/
theorem logisticLocation_clipped_samplingLoss (θ s : ℝ) [Fact (0 < s)] :
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation (logisticLocationScore θ s Fact.out)
        (clippedScoreStatistic (logisticLocationScore θ s Fact.out) s⁻¹ (inv_pos.mpr Fact.out))
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) = ENNReal.ofReal (3*s^2) := by
  have hs : 0 < s := Fact.out
  let S := logisticLocationScore θ s hs
  have hb (x : ℝ) : ‖S.toFun x‖ ≤ s⁻¹ := by
    change ‖logisticLocationScoreValue θ s x • EuclideanSpace.basisFun (Fin 1) ℝ 0‖ ≤ _
    have he : ‖EuclideanSpace.basisFun (Fin 1) ℝ 0‖ = 1 := by simp
    simpa only [norm_smul, Real.norm_eq_abs, he, mul_one] using
      logisticLocationScoreValue_abs_le θ x hs
  have hmin (x : ℝ) : min ‖S.toFun x‖ s⁻¹ = ‖S.toFun x‖ := min_eq_left (hb x)
  have hpair : (∫ x, ‖S.toFun x‖*min ‖S.toFun x‖ s⁻¹ ∂logisticLocationLaw θ s) = 1/(3*s^2) := by
    simp only [hmin, ← sq]
    exact logisticLocationScore_secondMoment θ hs
  have hcross : 0 < ∫ x, ‖S.toFun x‖*unitClip (‖S.toFun x‖/s⁻¹) ∂logisticLocationLaw θ s := by
    have hh : 0 < ∫ x, ‖S.toFun x‖*min ‖S.toFun x‖ s⁻¹ ∂logisticLocationLaw θ s := by
      rw [hpair]
      positivity
    rw [integral_radius_min (Eventually.of_forall (fun x => norm_nonneg (S.toFun x))) (inv_pos.mpr hs)] at hh
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hs)).mp hh
  rw [clippedScoreStatistic_samplingLoss _ (logisticLocationScore_isSpherical θ s) (by decide)
    (inv_pos.mpr hs) hcross]
  change ENNReal.ofReal (((1 : ℕ) : ℝ)^2*(∫ x, (min ‖S.toFun x‖ s⁻¹)^2 ∂logisticLocationLaw θ s)/
    (∫ x, ‖S.toFun x‖*min ‖S.toFun x‖ s⁻¹ ∂logisticLocationLaw θ s)^2) = _
  rw [hpair]
  simp only [hmin]
  rw [logisticLocationScore_secondMoment θ hs]
  congr 1
  field_simp
  norm_num

/-- Transfer a prescribed logistic statistic's information loss to its actual risk. -/
theorem logisticLocation_exists_fixedStatistic_uniformRisk (θ₀ : E 1) {s : ℝ} [Fact (0 < s)]
    (Φ : UnitDiameterStatistic ℝ (E 1)) {β C : ℝ} (hβ : β ∈ Set.Icc 0 1) (hC : 0 ≤ C)
    (hH : (unifiedStatisticInformation (logisticLocationScore (θ₀ 0) s Fact.out) Φ hβ).PosDef)
    (hL : extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation (logisticLocationScore (θ₀ 0) s Fact.out) Φ hβ) = ENNReal.ofReal C) :
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      (logisticLocationDQM s Fact.out).IsStatisticMeanInverse ⟨θ₀, Set.mem_univ _⟩ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (logisticLocationLaw (θ 0) s) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*Real.sqrt
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
          let θ := θ₀+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (logisticLocationLaw (θ 0) s) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-C| < ε := by
  let M := logisticLocationDQM s Fact.out
  let θb : Set.univ (α := E 1) := ⟨θ₀, Set.mem_univ _⟩
  have hs : 0 < s := Fact.out
  have hlaw (θ : E 1) : volume.withDensity (fun x => (M.density θ x : ℝ≥0∞)) =
      logisticLocationLaw (θ 0) s := logisticLocationDensity_law _ hs
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hinfo := logisticLocationDQM_statisticInformation θb (s := s) Φ hβ
  have hH' : (unifiedStatisticInformation (M.score θb) Φ hβ).PosDef := by
    rw [hinfo]
    exact hH
  have hL' : extendedInverseLoss (operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)))
      (unifiedStatisticInformation (M.score θb) Φ hβ) = ENNReal.ofReal C := by
    rw [hid, hinfo]
    exact hL
  obtain ⟨F, hm, hi, hp, hf, hr⟩ := M.exists_fixedStatistic_exact_uniformRisk
    (logisticLocationDQM_densityL1_contDiff hs).contDiffOn θb Φ _ hW hβ hC hH' hL'
  refine ⟨F, hm, hi, hp, ?_, ?_⟩
  · intro n ρ θ
    simpa only [hlaw] using hf n ρ ⟨θ, Set.mem_univ _⟩
  · intro R ρ hρ hbudget hradius hshare ε hε
    let scale := fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))
    let A := fun n => {θ : Set.univ (α := E 1) | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = θ₀+scale n • u}
    have he (n : ℕ) : ((n : ℝ)*Real.sqrt (ρ n))^2 = (n : ℝ)^2*ρ n := by
      rw [mul_pow, Real.sq_sqrt (hρ n).le]
    have hscale := commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hbudget
    have hA := affineParameterWindows_shrink θb (fun n => (R n : ℝ)) scale
      (fun n => Real.sqrt_nonneg _) hradius
    have hh := hr A ρ hA (Eventually.of_forall hρ) (by simpa only [he] using hscale)
      (by simpa only [he, samplingShare_budget_eq _ (hρ _).le] using hshare) ε hε
    filter_upwards [hh] with n hn
    intro u hu
    have ht := hn ⟨θ₀+scale n • u, Set.mem_univ _⟩ ⟨u, hu, rfl⟩
    simpa only [hlaw, he] using ht

/-- For each finite positive lambda, one prescribed clipped-score mechanism and
one mean inverse attain the exact logistic risk on every admissible local window. -/
theorem logisticLocation_exists_clipped_uniformRisk (θ₀ : E 1) {s : ℝ} [Fact (0 < s)]
    {lam : ℝ} (hlam : 0 < lam) :
    let Φ := clippedScoreStatistic (logisticLocationScore (θ₀ 0) s Fact.out) (logisticThreshold lam/s)
      (div_pos (logisticThreshold_mem_Ioo hlam).1 Fact.out)
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      (logisticLocationDQM s Fact.out).IsStatisticMeanInverse ⟨θ₀, Set.mem_univ _⟩ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (logisticLocationLaw (θ 0) s) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*Real.sqrt
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 (lam/(1+lam))) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
          let θ := θ₀+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (logisticLocationLaw (θ 0) s) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-(lam/(1+lam))*logisticSamplingFormula s lam| < ε := by
  have hs : 0 < s := Fact.out
  have hβ0 : 0 < lam/(1+lam) := div_pos hlam (by positivity)
  have hβ1 : lam/(1+lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hC : 0 ≤ (lam/(1+lam))*logisticSamplingFormula s lam := by
    unfold logisticSamplingFormula
    exact mul_nonneg hβ0.le (div_nonneg (by positivity)
      (mul_pos (logisticThreshold_mem_Ioo hlam).1 (logisticThreshold_denominator_pos hlam)).le)
  apply logisticLocation_exists_fixedStatistic_uniformRisk θ₀ _ ⟨hβ0.le, hβ1.le⟩ hC
  · rw [← logisticLocationDQM_statisticInformation ⟨θ₀, Set.mem_univ _⟩]
    exact logisticLocationDQM_clippedInformation_posDef ⟨θ₀, Set.mem_univ _⟩ (s := s)
      (div_pos (logisticThreshold_mem_Ioo hlam).1 hs) _
  · exact (logisticLocation_clipped_optimal (θ₀ 0) s hlam).trans
      (logisticLocation_unifiedConstant (θ₀ 0) s hlam)

/-- A fixed statistic and mean inverse attain the logistic private endpoint. -/
theorem logisticLocation_exists_private_uniformRisk (θ₀ : E 1) {s : ℝ} [Fact (0 < s)] :
    let Φ := directionStatistic (logisticLocationScore (θ₀ 0) s Fact.out)
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      (logisticLocationDQM s Fact.out).IsStatisticMeanInverse ⟨θ₀, Set.mem_univ _⟩ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (logisticLocationLaw (θ 0) s) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*Real.sqrt
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 (0 : ℝ)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
          let θ := θ₀+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (logisticLocationLaw (θ 0) s) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-(8*s^2)| < ε := by
  have hs : 0 < s := Fact.out
  apply logisticLocation_exists_fixedStatistic_uniformRisk θ₀ _ (by norm_num) (by positivity)
  · exact logisticLocation_direction_information_posDef (θ₀ 0) s
  · exact logisticLocation_direction_privateLoss (θ₀ 0) s

/-- A fixed statistic and mean inverse attain the logistic sampling endpoint. -/
theorem logisticLocation_exists_sampling_uniformRisk (θ₀ : E 1) {s : ℝ} [Fact (0 < s)] :
    let Φ := clippedScoreStatistic (logisticLocationScore (θ₀ 0) s Fact.out) s⁻¹ (inv_pos.mpr Fact.out)
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      (logisticLocationDQM s Fact.out).IsStatisticMeanInverse ⟨θ₀, Set.mem_univ _⟩ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (logisticLocationLaw (θ 0) s) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*Real.sqrt
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 (1 : ℝ)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
          let θ := θ₀+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (logisticLocationLaw (θ 0) s) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-(3*s^2)| < ε := by
  have hs : 0 < s := Fact.out
  apply logisticLocation_exists_fixedStatistic_uniformRisk θ₀ _ (by norm_num) (by positivity)
  · rw [← logisticLocationDQM_statisticInformation ⟨θ₀, Set.mem_univ _⟩]
    exact logisticLocationDQM_clippedInformation_posDef ⟨θ₀, Set.mem_univ _⟩ (s := s) (inv_pos.mpr hs) _
  · exact logisticLocation_clipped_samplingLoss (θ₀ 0) s

/-! ## Exact one-dimensional table interface -/

/-- The threshold in `tab:1d-examples`, in the original sampling-share parameter. -/
def logisticBetaThreshold (β : ℝ) : ℝ :=
  (1 - Real.sqrt (1-β))/(1 + Real.sqrt (1-β))

theorem logisticBetaThreshold_zero : logisticBetaThreshold 0 = 0 := by
  norm_num [logisticBetaThreshold]

theorem logisticBetaThreshold_one : logisticBetaThreshold 1 = 1 := by
  norm_num [logisticBetaThreshold]

theorem logisticBetaThreshold_mem_Icc {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    logisticBetaThreshold β ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := Real.sqrt_nonneg (1-β)
  have ht1 : Real.sqrt (1-β) ≤ 1 := (Real.sqrt_le_one).mpr (by linarith [hβ.1])
  have hd : 0 < 1 + Real.sqrt (1-β) := by positivity
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩

theorem logisticBetaThreshold_mem_Ioo {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    logisticBetaThreshold β ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht : 0 < Real.sqrt (1-β) := Real.sqrt_pos.mpr (by linarith [hβ.2])
  have ht1 : Real.sqrt (1-β) < 1 := by
    nlinarith [hβ.1, Real.sq_sqrt (show 0 ≤ 1-β by linarith [hβ.2])]
  have hd : 0 < 1 + Real.sqrt (1-β) := by positivity
  exact ⟨div_pos (by linarith) hd, (div_lt_one hd).mpr (by linarith)⟩

theorem logisticBetaThreshold_eq_lambda {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    logisticBetaThreshold β = logisticThreshold (β/(1-β)) := by
  have hp : 0 < 1-β := by linarith [hβ.2]
  have ht := Real.sq_sqrt hp.le
  have hd : 1 + Real.sqrt (1-β) ≠ 0 := ne_of_gt (by positivity)
  apply logisticThreshold_unique (div_pos hβ.1 hp) (logisticBetaThreshold_mem_Ioo hβ)
  unfold logisticBetaThreshold
  field_simp
  nlinarith [sq_nonneg (Real.sqrt (1-β))]

/-- Endpoint-safe expression for the Logistic entry of `tab:1d-examples`. -/
def logisticBetaConstant (s β : ℝ) : ℝ :=
  6*s^2*(1+Real.sqrt (1-β))^2/(3-(logisticBetaThreshold β)^2)

theorem logisticBetaConstant_zero (s : ℝ) : logisticBetaConstant s 0 = 8*s^2 := by
  norm_num [logisticBetaConstant, logisticBetaThreshold_zero]
  ring

theorem logisticBetaConstant_one (s : ℝ) : logisticBetaConstant s 1 = 3*s^2 := by
  norm_num [logisticBetaConstant, logisticBetaThreshold_one]
  ring

theorem logisticBetaConstant_eq_table (s : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) :
    logisticBetaConstant s β = 6*β*s^2/(logisticBetaThreshold β*(3-(logisticBetaThreshold β)^2)) := by
  have ht0 := Real.sqrt_nonneg (1-β)
  have ht1 : Real.sqrt (1-β) < 1 := by
    nlinarith [hβ.1, Real.sq_sqrt (show 0 ≤ 1-β by linarith [hβ.2])]
  have ht := Real.sq_sqrt (show 0 ≤ 1-β by linarith [hβ.2])
  have hp : 0 < logisticBetaThreshold β := div_pos (by linarith) (by positivity)
  have hr := logisticBetaThreshold_mem_Icc ⟨hβ.1.le, hβ.2⟩
  have hd : 3-(logisticBetaThreshold β)^2 ≠ 0 := by
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  have he : logisticBetaThreshold β*(1+Real.sqrt (1-β))^2 = β := by
    unfold logisticBetaThreshold
    field_simp
    nlinarith
  unfold logisticBetaConstant
  field_simp
  nlinarith [congrArg (fun z : ℝ => 6*s^2*z) he]

theorem logisticLocation_unifiedConstant_beta (θ s : ℝ) [Fact (0 < s)]
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant (logisticLocationScore θ s Fact.out)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ = ENNReal.ofReal (logisticBetaConstant s β) := by
  rcases eq_or_lt_of_le hβ.1 with h | h0
  · subst β
    simpa only [logisticBetaConstant_zero] using logisticLocation_unifiedConstant_zero θ s
  rcases eq_or_lt_of_le hβ.2 with h | h1
  · subst β
    simpa only [logisticBetaConstant_one] using logisticLocation_samplingConstant θ s
  have hp : 0 < 1-β := by linarith
  have he : (β/(1-β))/(1+β/(1-β)) = β := by field_simp; ring
  have hh := logisticLocation_unifiedConstant θ s (div_pos h0 hp)
  dsimp only at hh
  simp only [he] at hh
  rw [hh, logisticBetaConstant_eq_table s ⟨h0, hβ.2⟩,
    logisticBetaThreshold_eq_lambda ⟨h0,h1⟩]
  congr 1
  unfold logisticSamplingFormula
  ring

theorem logisticBetaConstant_continuousOn (s : ℝ) :
    ContinuousOn (logisticBetaConstant s) (Set.Icc 0 1) := by
  have hr : Continuous logisticBetaThreshold := by
    unfold logisticBetaThreshold
    exact (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).div
      (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
      (fun β => ne_of_gt (by positivity))
  have hn : Continuous (fun β : ℝ => 6*s^2*(1+Real.sqrt (1-β))^2) := by
    fun_prop
  apply hn.continuousOn.div ((continuous_const.sub (hr.pow 2)).continuousOn)
  intro β hβ
  have h := logisticBetaThreshold_mem_Icc hβ
  change 3 - logisticBetaThreshold β ^ 2 ≠ 0
  nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]

private theorem logisticBetaThreshold_pos {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) :
    0 < logisticBetaThreshold β := by
  rcases eq_or_lt_of_le hβ.2 with h | h
  · subst β; rw [logisticBetaThreshold_one]; norm_num
  · exact (logisticBetaThreshold_mem_Ioo ⟨hβ.1,h⟩).1

/-- The original CDF statistic, with the half-sign definition at the privacy endpoint. -/
def logisticLocationTableStatistic (θ s : ℝ) [Fact (0 < s)]
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) : UnitDiameterStatistic ℝ (E 1) where
  toFun x := if β = 0 then
    halfSign (2*logisticLocationCDF θ s x-1) • EuclideanSpace.basisFun (Fin 1) ℝ 0
    else clippedScoreVector (logisticBetaThreshold β/s) ((logisticLocationScore θ s Fact.out).toFun x)
  measurable_toFun := by
    split_ifs
    · apply Measurable.fun_smul _ measurable_const
      apply measurable_halfSign.comp
      unfold logisticLocationCDF
      fun_prop
    · apply (continuous_clippedScoreVector
        (div_pos (logisticBetaThreshold_pos ⟨lt_of_le_of_ne hβ.1 (Ne.symm ‹β ≠ 0›), hβ.2⟩) Fact.out)).measurable.comp
      change Measurable (fun x => logisticLocationScoreValue θ s x • EuclideanSpace.basisFun (Fin 1) ℝ 0)
      unfold logisticLocationScoreValue logisticLocationCDF
      fun_prop
  diameter_le x y := by
    have hn (x : ℝ) : ‖(if β = 0 then
        halfSign (2*logisticLocationCDF θ s x-1) • EuclideanSpace.basisFun (Fin 1) ℝ 0
        else clippedScoreVector (logisticBetaThreshold β/s)
          ((logisticLocationScore θ s Fact.out).toFun x))‖ ≤ 1/2 := by
      split_ifs with h
      · simpa only [norm_smul, (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one,
          mul_one, Real.norm_eq_abs] using halfSign_abs_le (2*logisticLocationCDF θ s x-1)
      · exact clippedScoreVector_norm_le
          (div_pos (logisticBetaThreshold_pos ⟨lt_of_le_of_ne hβ.1 (Ne.symm h), hβ.2⟩) Fact.out) _
    exact (norm_sub_le _ _).trans (by linarith [hn x, hn y])

private theorem logistic_clipped_scalar {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (u : ℝ) :
    clippedScoreVector (r/s) ((u/s) • EuclideanSpace.basisFun (Fin 1) ℝ 0) =
      (Real.sign u * min (|u|/r) 1 / 2) • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  rw [clippedScoreVector, norm_smul,
    (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one, mul_one,
    Real.norm_eq_abs, abs_div, abs_of_pos hs, max_div_div_right hs.le, smul_smul]
  congr 1
  by_cases h : |u| ≤ r
  · rw [max_eq_left h, min_eq_left ((div_le_one hr).mpr h)]
    have he : Real.sign u * |u| = u := by
      rcases lt_trichotomy u 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · subst u; simp
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    field_simp
    nlinarith
  · have hu : 0 < |u| := lt_trans hr (lt_of_not_ge h)
    rw [max_eq_right (le_of_not_ge h), min_eq_right ((one_le_div hr).mpr (le_of_not_ge h))]
    rcases lt_or_gt_of_ne (abs_pos.mp hu) with hn | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn]
      field_simp [hs.ne', ne_of_lt hn]
    · rw [Real.sign_of_pos hp, abs_of_pos hp]
      field_simp [hs.ne', ne_of_gt hp]

theorem logisticLocationTableStatistic_apply (θ s : ℝ) [Fact (0 < s)]
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (h0 : 0 < β) (x : ℝ) :
    (logisticLocationTableStatistic θ s hβ).toFun x =
      (Real.sign (2*logisticLocationCDF θ s x-1) *
        min (|2*logisticLocationCDF θ s x-1|/logisticBetaThreshold β) 1 / 2) •
        EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  simp only [logisticLocationTableStatistic, ite_eq_right h0.ne']
  exact logistic_clipped_scalar Fact.out (logisticBetaThreshold_pos ⟨h0,hβ.2⟩) _

theorem logisticLocationTableStatistic_zero (θ s : ℝ) [Fact (0 < s)] (x : ℝ) :
    (logisticLocationTableStatistic θ s (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toFun x =
      halfSign (2*logisticLocationCDF θ s x-1) • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  simp [logisticLocationTableStatistic]

theorem logisticLocationTableStatistic_ae_clipped (θ s : ℝ) [Fact (0 < s)]
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (h0 : 0 < β) :
    (logisticLocationTableStatistic θ s hβ).toFun =ᵐ[logisticLocationLaw θ s]
      (clippedScoreStatistic (logisticLocationScore θ s Fact.out) (logisticBetaThreshold β/s)
        (div_pos (logisticBetaThreshold_pos ⟨h0,hβ.2⟩) Fact.out)).toFun := by
  have h := (clippedScoreStatistic_ae_eq (logisticLocationScore θ s Fact.out)
    (div_pos (logisticBetaThreshold_pos ⟨h0,hβ.2⟩) (show 0 < s from Fact.out))).symm
  simpa only [logisticLocationTableStatistic, ite_eq_right h0.ne'] using h

private theorem logistic_direction_scalar {s : ℝ} (hs : 0 < s) (u : ℝ) :
    (1/2 : ℝ) • unitDirection ((u/s) • EuclideanSpace.basisFun (Fin 1) ℝ 0) =
      halfSign u • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  rw [unitDirection, norm_smul, (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one,
    mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hs, smul_smul, smul_smul]
  congr 1
  rcases lt_trichotomy u 0 with h | h | h
  · rw [halfSign, Real.sign_of_neg h, abs_of_neg h]
    field_simp [hs.ne', ne_of_lt h]
  · subst u; simp [halfSign]
  · rw [halfSign, Real.sign_of_pos h, abs_of_pos h]
    field_simp [hs.ne', ne_of_gt h]

theorem logisticLocationTableStatistic_ae_direction (θ s : ℝ) [Fact (0 < s)] :
    (logisticLocationTableStatistic θ s (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toFun =ᵐ[logisticLocationLaw θ s]
      (directionStatistic (logisticLocationScore θ s Fact.out)).toFun := by
  filter_upwards [directionStatistic_ae_eq (logisticLocationScore θ s Fact.out)] with x hx
  rw [hx, logisticLocationTableStatistic_zero]
  exact (logistic_direction_scalar Fact.out _).symm

theorem logisticLocationTableStatistic_optimal (θ s : ℝ) [Fact (0 < s)]
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation (logisticLocationScore θ s Fact.out)
        (logisticLocationTableStatistic θ s hβ) hβ) =
      ENNReal.ofReal (logisticBetaConstant s β) := by
  rcases eq_or_lt_of_le hβ.1 with h | h0
  · subst β
    rw [unifiedStatisticInformation_congr_ae _ _ _ (logisticLocationTableStatistic_ae_direction θ s),
      logisticBetaConstant_zero]
    exact logisticLocation_direction_privateLoss θ s
  rw [unifiedStatisticInformation_congr_ae _ _ _ (logisticLocationTableStatistic_ae_clipped θ s hβ h0)]
  rcases eq_or_lt_of_le hβ.2 with h | h1
  · subst β
    simpa only [logisticBetaThreshold_one, one_div, logisticBetaConstant_one] using
      logisticLocation_clipped_samplingLoss θ s
  have hs : 0 < s := Fact.out
  rw [← logisticLocation_unifiedConstant_beta θ s hβ]
  apply clippedScoreStatistic_unified_optimal _ (logisticLocationScore_isSpherical θ s)
  · rw [logisticLocationScore_secondMoment θ (show 0 < s from Fact.out)]
    positivity
  · exact h0
  · exact h1
  · rw [logisticBetaThreshold_eq_lambda ⟨h0,h1⟩,
      logisticLocation_score_threshold θ (show 0 < s from Fact.out)
        (div_pos h0 (by linarith))]
    norm_num
    field_simp

/-- The table statistic has nondegenerate information at both endpoints and in between. -/
theorem logisticLocationTableStatistic_information_posDef (θ s : ℝ) [Fact (0 < s)]
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    (unifiedStatisticInformation (logisticLocationScore θ s Fact.out)
      (logisticLocationTableStatistic θ s hβ) hβ).PosDef := by
  apply posDef_of_extendedInverseLoss_ne_top Matrix.PosDef.one
    (unifiedStatisticInformation_posSemidef _ _ hβ)
  rw [logisticLocationTableStatistic_optimal θ s hβ]
  exact ENNReal.ofReal_ne_top

/-- The exact CDF statistic in `tab:1d-examples`, released with Gaussian noise,
attains its constant uniformly on every admissible original affine window. -/
theorem logisticLocation_exists_table_uniformRisk (θ₀ : E 1) {s : ℝ} [Fact (0 < s)]
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    let Φ := logisticLocationTableStatistic (θ₀ 0) s hβ
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      (logisticLocationDQM s Fact.out).IsStatisticMeanInverse ⟨θ₀, Set.mem_univ _⟩ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (logisticLocationLaw (θ 0) s) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*Real.sqrt
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
          let θ := θ₀+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (logisticLocationLaw (θ 0) s) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-(logisticBetaConstant s β)| < ε := by
  have hC : 0 ≤ logisticBetaConstant s β := by
    have h := logisticBetaThreshold_mem_Icc hβ
    have hd : 0 < 3-(logisticBetaThreshold β)^2 := by
      nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
    exact div_nonneg (by positivity) hd.le
  exact logisticLocation_exists_fixedStatistic_uniformRisk θ₀ _ hβ hC
    (logisticLocationTableStatistic_information_posDef (θ₀ 0) s hβ)
    (logisticLocationTableStatistic_optimal (θ₀ 0) s hβ)


/-- The literal table formula is valid away from its removable privacy-endpoint singularity. -/
theorem logisticLocation_unifiedConstant_table (θ s : ℝ) [Fact (0 < s)]
    {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) :
    unifiedEfficiencyConstant (logisticLocationScore θ s Fact.out)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ⟨hβ.1.le,hβ.2⟩ =
      ENNReal.ofReal (6*β*s^2/(logisticBetaThreshold β*(3-(logisticBetaThreshold β)^2))) := by
  rw [logisticLocation_unifiedConstant_beta, logisticBetaConstant_eq_table s hβ]

/-- The actual all-mechanism local minimax risk has the endpoint-safe table value. -/
theorem logisticLocation_table_minimax_tendsto (θ₀ : E 1) {s : ℝ} [Fact (0 < s)]
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => logisticLocationLaw (θ 0) s) id n (ρ n) (ContinuousLinearMap.id ℝ (E 1))
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (ENNReal.ofReal (logisticBetaConstant s β))) := by
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hh := logisticLocation_local_minimax_tendsto θ₀ (s := s) _ hW R ρ hρ hR hbudget hradius hβ hshare
  simpa only [hid, logisticLocation_unifiedConstant_beta] using hh

end FormalDP
