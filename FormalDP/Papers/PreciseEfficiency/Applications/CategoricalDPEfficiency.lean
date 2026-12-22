import FormalDP.Papers.PreciseEfficiency.Applications.CategoricalDP
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.CompactFinite
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CompactLower

/-!
# Compact categorical efficiency of the original projected histogram

Manuscript `thm:compact-categorical-efficiency`,
`eq:compact-categorical-relative-risk`, and `eq:compact-categorical-minimax-risk`.
The lower bounds and the already constructed histogram refer to the same
categorical laws, original budgets, quadratic loss, and noise value. No
alternative attaining estimator is substituted for the manuscript procedure.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {d : ℕ}

/-- The actual saturated categorical DQM model has the manuscript sampling
constant: its inverse Fisher matrix is the indicator covariance. -/
theorem dpCategorical_sampling_constant (q : CategoricalParameter d)
    (κ : ℝ) (W : E d →L[ℝ] E d) :
    (categoricalDQM d).allRegimeEfficiencyConstant q κ ∞
      (ContinuousLinearMap.id ℝ (E d)) W =
      ENNReal.ofReal (dpCategoricalEfficiencyConstant κ ∞ W q.val) := by
  rw [DQMDensityModel.allRegimeEfficiencyConstant_top, categoricalDQM_fisher_inv,
    dpCategoricalEfficiencyConstant_sampling]
  have hid : rectangularOperatorMatrix (ContinuousLinearMap.id ℝ (E d)) = 1 := by
    change LinearMap.toMatrix _ _ LinearMap.id = _
    exact LinearMap.toMatrix_id _
  simp [hid, categoricalWeightedCovarianceTrace]

set_option maxHeartbeats 800000 in
/-- Each interior point supplies the categorical constant as a lower bound
for all original-budget DP estimators, in every extended regime. The finite
branch uses the full count-profile class; the sampling branch uses actual DQM. -/
theorem dpCategorical_minimax_lower_at_interior
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0∞)
    {K : Set (E d)} (q : CategoricalParameter d) (hq : q.val ∈ interior K)
    (hKU : K ⊆ openCategoricalSimplex d)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    ENNReal.ofReal (dpCategoricalEfficiencyConstant κ lam W q.val) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk categoricalLaw Subtype.val n (ε n) (δ n) W
          {θ : CategoricalParameter d | θ.val ∈ K}) atTop := by
  by_cases ht : lam = ∞
  · subst lam
    have hI := (operatorMatrix_posDef_iff _).mp (categoricalDQM_fisher_posDef q)
    have h := (categoricalDQM d).dpCompactMinimax_lower_at_interior q hq hI
      id (ContinuousLinearMap.id ℝ (E d)) (hasFDerivAt_id q.val) W hW
      ε δ hε hδ hγ0 hτ ∞ hlam hshare
    rw [dpCategorical_sampling_constant] at h
    exact h
  · lift lam to ℝ≥0 using ht
    have hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)) := by
      have h := ENNReal.tendsto_toReal ENNReal.coe_ne_top |>.comp hlam
      simpa only [Function.comp_def, ENNReal.coe_toReal, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _)] using h
    have he : dpExpandingWindowValue κ
        (dpCompactCountInput categoricalParameterAt
          (fun _ => ContinuousLinearMap.id ℝ (E d)) (lam : ℝ) q.val)
        (fun h => quadraticLoss W ((ContinuousLinearMap.id ℝ (E d)) h)) univ =
        ENNReal.ofReal (dpCategoricalEfficiencyConstant κ lam W q.val) := by
      have hinput : dpCompactCountInput categoricalParameterAt
          (fun _ => ContinuousLinearMap.id ℝ (E d)) (lam : ℝ) q.val =
          dpCompactCountInput (fun _ : Unit => q)
            (fun _ => ContinuousLinearMap.id ℝ (E d)) (lam : ℝ) () := by
        funext h
        apply Subtype.ext
        change (countStateLimitLaw (categoricalCountCovarianceFactor (categoricalParameterAt q.val))
          (lam : ℝ) (Real.sqrt (1 + (lam : ℝ))) h : Measure (E d)).map countStateCenteredEmbedding =
          (countStateLimitLaw (categoricalCountCovarianceFactor q)
            (lam : ℝ) (Real.sqrt (1 + (lam : ℝ))) h : Measure (E d)).map countStateCenteredEmbedding
        rw [categoricalParameterAt_apply]
      rw [hinput]
      exact dpCategorical_finiteConfiguration_constant lam q W hW hκ hκ1
    have h := dpCompactFinite_minimax_lower_of_mem_nhds categoricalParameterAt q.val
      (ContinuousLinearMap.id ℝ (E d)) (categoricalParameterAt_hasFDerivAt q)
      id (ContinuousLinearMap.id ℝ (E d)) (hasFDerivAt_id q.val) W hW
      ε δ hε hδ hτ hl hshare (mem_interior_iff_mem_nhds.mp hq)
    rw [he] at h
    have hr (n : ℕ) :
        approxDPMinimaxRisk (fun θ => categoricalLaw (categoricalParameterAt θ)) id
          n (ε n) (δ n) W K =
        approxDPMinimaxRisk categoricalLaw Subtype.val n (ε n) (δ n) W
          {θ : CategoricalParameter d | θ.val ∈ K} := by
      rw [← approxDPMinimaxRisk_subtype
        (fun θ => categoricalLaw (categoricalParameterAt θ)) id (hK := hKU)]
      simp only [categoricalParameterAt_apply, id_eq]
    simp_rw [hr] at h
    exact h

/-- Boundary points of a regular compact set contribute the same continuous
constant to the absolute minimax lower bound. Compactness itself is not needed
for this lower-bound transfer. -/
theorem dpCategorical_minimax_lower_on_closure
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0∞)
    {K : Set (E d)} (hregular : K = closure (interior K))
    (hKU : K ⊆ openCategoricalSimplex d)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    ∀ q : CategoricalParameter d, q.val ∈ K →
    ENNReal.ofReal (dpCategoricalEfficiencyConstant κ lam W q.val) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk categoricalLaw Subtype.val n (ε n) (δ n) W
          {θ : CategoricalParameter d | θ.val ∈ K}) atTop := by
  intro q hq
  obtain ⟨t, ht, hlim⟩ := mem_closure_iff_seq_limit.mp (hregular ▸ hq)
  have hCt := (dpCategoricalEfficiencyConstant_continuous κ lam W).continuousAt.tendsto.comp hlim
  apply le_of_tendsto (ENNReal.continuous_ofReal.tendsto _ |>.comp hCt)
  apply Eventually.of_forall
  intro n
  exact dpCategorical_minimax_lower_at_interior hκ hκ1 lam
    ⟨t n, hKU (interior_subset (ht n))⟩ (ht n) hKU W hW ε δ hε hδ hγ0 hτ hshare hlam

/-- The categorical relative minimax lower bound, with an interior point
selected internally. Positive dimension guarantees a positive denominator. -/
theorem dpCategorical_relative_minimax_lower
    {κ : ℝ} (hd : 0 < d) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0∞)
    {K : Set (E d)} (hne : K.Nonempty) (hregular : K = closure (interior K))
    (hKU : K ⊆ openCategoricalSimplex d)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    1 ≤ liminf (fun n => dpCompactRelativeMinimaxRisk categoricalLaw Subtype.val
      {θ : CategoricalParameter d | θ.val ∈ K}
      (fun θ => dpCategoricalEfficiencyConstant κ lam W θ.val) W n (ε n) (δ n)) atTop := by
  have hint : (interior K).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, closure_empty] at hregular
    exact hne.ne_empty hregular
  obtain ⟨t, ht⟩ := hint
  let q : CategoricalParameter d := ⟨t, hKU (interior_subset ht)⟩
  let C := dpCategoricalEfficiencyConstant κ lam W
  let r := fun n => dpCompactRelativeMinimaxRisk categoricalLaw Subtype.val
    {θ : CategoricalParameter d | θ.val ∈ K} (fun θ => C θ.val) W n (ε n) (δ n)
  have hC0 : 0 < C t := dpCategoricalEfficiencyConstant_pos hd hκ hκ1 lam W hW q
  have he (ξ : ℝ) (hξ : 0 < ξ) :
      ENNReal.ofReal ((C t + ξ)⁻¹) * ENNReal.ofReal (C t) ≤ liminf r atTop := by
    have hc : ContinuousAt C t := (dpCategoricalEfficiencyConstant_continuous κ lam W).continuousAt
    obtain ⟨a, ha, hball⟩ := Metric.continuousAt_iff.mp hc ξ hξ
    let S := K ∩ Metric.ball t a
    have hS : S ∈ 𝓝 t := inter_mem (mem_interior_iff_mem_nhds.mp ht)
      (Metric.ball_mem_nhds _ ha)
    have hlow := dpCategorical_minimax_lower_at_interior hκ hκ1 lam q
      (mem_interior_iff_mem_nhds.mpr hS) (fun _ h => hKU h.1) W hW
      ε δ hε hδ hγ0 hτ hshare hlam
    apply (mul_le_mul_right hlow (ENNReal.ofReal ((C t + ξ)⁻¹))).trans
    rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hs : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      unfold dpSigmaSq; positivity
    have hi := scaled_localMinimax_le_dpCompactRelativeMinimax categoricalLaw Subtype.val
      (S := {θ : CategoricalParameter d | θ.val ∈ S})
      (K := {θ : CategoricalParameter d | θ.val ∈ K})
      (fun _ h => h.1) (fun θ => C θ.val) W hs (add_pos hC0 hξ) (fun θ hθ =>
        ⟨dpCategoricalEfficiencyConstant_pos hd hκ hκ1 lam W hW θ, by
          have hh := hball hθ.2
          rw [Real.dist_eq] at hh
          linarith [(abs_lt.mp hh).2]⟩)
    convert hi using 1 <;> first
    | rfl
    | rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_rev]
  have htend : Tendsto (fun j : ℕ => ENNReal.ofReal ((C t + 1 / ((j : ℝ) + 1))⁻¹) *
      ENNReal.ofReal (C t)) atTop (𝓝 1) := by
    have hi := (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).inv₀ (by simpa using hC0.ne')
    have hm := ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto _ |>.comp hi)
      (Or.inr ENNReal.ofReal_ne_top : ENNReal.ofReal ((C t + 0)⁻¹) ≠ 0 ∨
        ENNReal.ofReal (C t) ≠ ⊤)
    simpa only [Function.comp_def, add_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hC0.le), inv_mul_cancel₀ hC0.ne',
      ENNReal.ofReal_one] using hm
  exact le_of_tendsto htend (Eventually.of_forall fun j => he _ (by positivity))

/-- `thm:compact-categorical-efficiency`, including both relative and absolute
minimax limits and attainment by the same original W-projected histogram.
The near-optimal noises are selected internally, before the unknown parameter.
Includes λ=0, λ=∞, κ endpoints, and all finite zero-budget fallback indices.
The zero-dimensional relative criterion is treated separately below. -/
theorem exists_dpCategoricalHistogram_compact_efficiency
    {κ : ℝ} (hd : 0 < d) (lam : ℝ≥0∞)
    {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty)
    (hregular : K = closure (interior K)) (hKU : K ⊆ openCategoricalSimplex d)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    ∃ A : ℕ → CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))),
      Tendsto (fun n => ((A n).linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).weightedSecondMoment W)
        atTop (𝓝 (dpCategoricalAdditiveNoiseValue κ W).toReal) ∧
      (∀ n, IsApproxDP (dpCategoricalHistogram (A n) W hW n
        (dpCalibratedEta κ (ε n) (δ n))) (ε n) (δ n)) ∧
      ∃ qmax : CategoricalParameter d, qmax.val ∈ K ∧
        (∀ q : CategoricalParameter d, q.val ∈ K →
          dpCategoricalEfficiencyConstant κ lam W q.val ≤ dpCategoricalEfficiencyConstant κ lam W qmax.val) ∧
        let Est := fun n => dpCategoricalHistogram (A n) W hW n (dpCalibratedEta κ (ε n) (δ n))
        let S := {q : CategoricalParameter d | q.val ∈ K}
        let C := fun q : CategoricalParameter d => dpCategoricalEfficiencyConstant κ lam W q.val
        Tendsto (fun n => dpCompactRelativeMaxRisk categoricalLaw Subtype.val S C W n (ε n) (δ n)
          (Est n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk categoricalLaw Subtype.val (Est n) W S)
          atTop (𝓝 (ENNReal.ofReal (C qmax))) ∧
        Tendsto (fun n => dpCompactRelativeMinimaxRisk categoricalLaw Subtype.val S C W n (ε n) (δ n))
          atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk categoricalLaw Subtype.val n (ε n) (δ n) W S)
          atTop (𝓝 (ENNReal.ofReal (C qmax))) := by
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ : 0 ≤ κ := ge_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  obtain ⟨A, hA, hprivate, hupper⟩ := exists_dpCategoricalHistogram_uniform_upper W hW
    ε δ lam hκ hκ1 hε hδ hγ0 hτ hshare hlam
  let C := dpCategoricalEfficiencyConstant κ lam W
  have hC : ContinuousOn C K := (dpCategoricalEfficiencyConstant_continuous κ lam W).continuousOn
  obtain ⟨qmin, hminK, hmin⟩ := hK.exists_isMinOn hne hC
  obtain ⟨qmax, hmaxK, hmax⟩ := hK.exists_isMaxOn hne hC
  let Est := fun n => dpCategoricalHistogram (A n) W hW n (dpCalibratedEta κ (ε n) (δ n))
  let S := {q : CategoricalParameter d | q.val ∈ K}
  have hCpos (q : CategoricalParameter d) : 0 < C q.val :=
    dpCategoricalEfficiencyConstant_pos hd hκ hκ1 lam W hW q
  have hphysical (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop,
      ∀ q : CategoricalParameter d, q.val ∈ K →
      iidQuadraticRisk categoricalLaw Subtype.val (Est n) W q ≤
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C q.val + e)) := by
    filter_upwards [hupper e he, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    have hs : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      unfold dpSigmaSq; positivity
    intro q _
    have hh := mul_le_mul' (le_refl (ENNReal.ofReal (dpSigmaSq n (ε n) (δ n))))
      (hn (CategoricalParameter.toClosed q))
    rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hs.le] at hh
    exact hh
  have hrelative (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop,
      dpCompactRelativeMaxRisk categoricalLaw Subtype.val S (fun q => C q.val) W
        n (ε n) (δ n) (Est n) ≤ ENNReal.ofReal (1 + e) := by
    have hminpos := hCpos ⟨qmin, hKU hminK⟩
    filter_upwards [hphysical (e * C qmin) (mul_pos he hminpos),
      eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    have hs : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      unfold dpSigmaSq; positivity
    apply dpCompactRelativeMaxRisk_le_of_pointwise _ _ S _ W (Est n) hs (fun q _ => hCpos q)
    intro q hq
    apply (hn q hq).trans
    apply ENNReal.ofReal_le_ofReal
    have hi := mul_le_mul_of_nonneg_left (hmin hq) he.le
    nlinarith
  have habsolute (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk categoricalLaw Subtype.val (Est n) W S ≤
          ENNReal.ofReal (C qmax + e) := by
    filter_upwards [hphysical e he, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    have hs : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      unfold dpSigmaSq; positivity
    apply dpCompact_scaled_maxRisk_le_of_pointwise _ _ S W (Est n) hs
    intro q hq
    exact (hn q hq).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (add_le_add (hmax hq) le_rfl) hs.le))
  have hlim {r : ℕ → ℝ≥0∞} {D : ℝ}
      (h : ∀ e > 0, ∀ᶠ n in atTop, r n ≤ ENNReal.ofReal (D + e)) :
      limsup r atTop ≤ ENNReal.ofReal D := by
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (D + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal D)) := by
      apply ENNReal.continuous_ofReal.tendsto D |>.comp
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add D
    exact ge_of_tendsto ht (Eventually.of_forall fun k =>
      limsup_le_of_le (by isBoundedDefault) (h _ (by positivity)))
  have hrelUpper : limsup (fun n => dpCompactRelativeMaxRisk categoricalLaw Subtype.val
      S (fun q => C q.val) W n (ε n) (δ n) (Est n)) atTop ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using hlim hrelative
  have habsUpper := hlim habsolute
  have hrelLower := dpCategorical_relative_minimax_lower hd hκ hκ1 lam hne hregular hKU
    W hW ε δ hε hδ hγ0 hτ hshare hlam
  have habsLower := dpCategorical_minimax_lower_on_closure hκ hκ1 lam hregular hKU
    W hW ε δ hε hδ hγ0 hτ hshare hlam ⟨qmax, hKU hmaxK⟩ hmaxK
  have hrelCompare : ∀ n, dpCompactRelativeMinimaxRisk categoricalLaw Subtype.val S
      (fun q => C q.val) W n (ε n) (δ n) ≤
      dpCompactRelativeMaxRisk categoricalLaw Subtype.val S (fun q => C q.val) W
        n (ε n) (δ n) (Est n) :=
    fun n => iInf_le_of_le ⟨Est n, hprivate n⟩ le_rfl
  have habsCompare : ∀ n,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk categoricalLaw Subtype.val n (ε n) (δ n) W S ≤
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk categoricalLaw Subtype.val (Est n) W S :=
    fun n => mul_le_mul_right
      (approxDPMinimaxRisk_le categoricalLaw Subtype.val (Est n) (hprivate n) W S) _
  refine ⟨A, hA, hprivate, ⟨qmax, hKU hmaxK⟩, hmaxK, (fun q hq => hmax hq), ?_, ?_, ?_, ?_⟩
  · exact tendsto_of_le_liminf_of_limsup_le
      (hrelLower.trans (liminf_le_liminf (Eventually.of_forall hrelCompare)
        (by isBoundedDefault) (by isBoundedDefault))) hrelUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le
      (habsLower.trans (liminf_le_liminf (Eventually.of_forall habsCompare)
        (by isBoundedDefault) (by isBoundedDefault))) habsUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le hrelLower
      ((limsup_le_limsup (Eventually.of_forall hrelCompare)
        (by isBoundedDefault) (by isBoundedDefault)).trans hrelUpper)
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le habsLower
      ((limsup_le_limsup (Eventually.of_forall habsCompare)
        (by isBoundedDefault) (by isBoundedDefault)).trans habsUpper)
      (by isBoundedDefault) (by isBoundedDefault)

/-- The ordinary minimax risk is exactly zero in a one-category model. -/
theorem dpCategoricalMinimaxRisk_zero_dim (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (W : E 0 →L[ℝ] E 0) (K : Set (CategoricalParameter 0)) :
    approxDPMinimaxRisk categoricalLaw Subtype.val n ε δ W K = 0 := by
  obtain ⟨M⟩ := nonempty_approxDPMinimaxClass (Option (Fin 0)) n 0 hε hδ
  apply le_antisymm ?_ bot_le
  have h := approxDPMinimaxRisk_le categoricalLaw Subtype.val M.val M.property W K
  have hz : W = 0 := Subsingleton.elim _ _
  simpa [worstCaseQuadraticRisk, iidQuadraticRisk, hz, quadraticRisk_zero_weight] using h

/-- In zero dimension the totalized relative criterion is zero, not one.
This records the positive-dimension boundary of the manuscript relative limit. -/
theorem dpCategoricalRelativeMinimaxRisk_zero_dim (κ : ℝ) (hκ : 0 ≤ κ) (lam : ℝ≥0∞)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (W : E 0 →L[ℝ] E 0) (K : Set (CategoricalParameter 0)) :
    dpCompactRelativeMinimaxRisk categoricalLaw Subtype.val K
      (fun q => dpCategoricalEfficiencyConstant κ lam W q.val) W n ε δ = 0 := by
  obtain ⟨M⟩ := nonempty_approxDPMinimaxClass (Option (Fin 0)) n 0 hε hδ
  apply le_antisymm ?_ bot_le
  apply (iInf_le_of_le M le_rfl).trans
  simp [dpCompactRelativeMaxRisk, dpCategoricalEfficiencyConstant_zero_dim κ hκ]


end FormalDP
