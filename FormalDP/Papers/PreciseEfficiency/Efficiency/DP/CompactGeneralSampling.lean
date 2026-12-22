import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CompactGeneral
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactGeneralSamplingAttainment
import FormalDP.Statistics.MomentMaps
import FormalDP.Probability.WeakConvergence

/-!
# Compact general-model DP efficiency in all regimes

The sampling branch and the complete `thm:compact-general-efficiency`,
`eq:compact-general-relative-risk`, and `eq:compact-general-minimax-risk`.
The actual model's canonical constant determines the relative and absolute
limits; one original-budget n-record sequence attains both. The supremum
on the compact set and the infimum over all private mechanisms remain
inside the sample-size limit. The original model may use an arbitrary common
dominating measure. The raw-density entrypoint constructs its actual DQM
score directly from the C² square-root map.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} {p m d : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U)


private theorem derivative_lower_bound_of_moment_inverse
    {m : E p → E d} (hm : ContDiffOn ℝ 1 m U)
    {K : Set (E p)} (hKU : K ⊆ U) (hU : IsOpen U)
    (hregular : K = closure (interior K)) (L : ℝ≥0)
    (hinv : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ L * dist (m x) (m y))
    {θ : E p} (hθ : θ ∈ K) (h : E p) :
    ‖h‖ ≤ L * ‖fderiv ℝ m θ h‖ := by
  have hinterior (x : E p) (hx : x ∈ interior K) :
      ‖h‖ ≤ L * ‖fderiv ℝ m x h‖ := by
    have hxK := interior_subset hx
    have hd := ((hm x (hKU hxK)).contDiffAt (hU.mem_nhds (hKU hxK))).differentiableAt
      (by norm_num)
    have hlimit := (hd.hasFDerivAt.lim_real h).norm.const_mul (L : ℝ)
    have hpath : Tendsto (fun t : ℝ => x + t⁻¹ • h) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := x)).add
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := h)))
    refine ge_of_tendsto hlimit ?_
    filter_upwards [hpath.eventually (mem_interior_iff_mem_nhds.mp hx),
      eventually_gt_atTop (0 : ℝ)] with t ht hpos
    have hscaled : t * dist (x + t⁻¹ • h) x = ‖h‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_assoc,
        mul_inv_cancel₀ hpos.ne', one_mul]
    rw [← hscaled, norm_smul, Real.norm_of_nonneg hpos.le, ← dist_eq_norm]
    calc
      t * dist (x + t⁻¹ • h) x ≤ t * ((L : ℝ) * dist (m (x + t⁻¹ • h)) (m x)) :=
        mul_le_mul_of_nonneg_left (hinv _ ht x hxK) hpos.le
      _ = (L : ℝ) * (t * dist (m (x + t⁻¹ • h)) (m x)) := by ring
  have hc := (hm.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
    (hU.mem_nhds (hKU hθ))
  have hlimit := ((ContinuousLinearMap.apply ℝ (E d) h).continuous.continuousAt.comp hc).norm.const_mul
    (L : ℝ)
  have hclosure : θ ∈ closure (interior K) := hregular ▸ hθ
  exact ge_of_tendsto_of_frequently hlimit
    ((mem_closure_iff_frequently.mp hclosure).mono hinterior)

omit [StandardBorelSpace X] in
/-- A bounded identifying moment with a Lipschitz inverse gives the Fisher
lower bound in S5.3. Its mean is continuous, and the information bound is
uniform over the whole compact set, including the boundary. -/
theorem compact_fisher_uniform_of_bounded_identifying_moment
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    {K : Set (E p)} (hKU : K ⊆ U) (hregular : K = closure (interior K))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x))) :
    ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (θ : U), θ.val ∈ K → ∀ h : E p,
        c * ‖h‖ ^ 2 ≤ ⟪h, fisherInformation (M.score θ) h⟫ := by
  let moment := fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)
  obtain ⟨B₀, hB₀⟩ := hΦbound
  let B := max B₀ 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hΦB (x : X) : ‖Φ x‖ ≤ B := (hB₀ x).trans (le_max_left _ _)
  let T := boundedVectorTestL1 Φ hΦ.aestronglyMeasurable B
    (Eventually.of_forall hΦB : ∀ᵐ x ∂μ, ‖Φ x‖ ≤ B)
  have he (θ : E p) (hθ : θ ∈ U) : T (M.densityL1Map θ) = moment θ :=
    M.boundedVectorTest_density_eq Φ hΦ.aestronglyMeasurable B
      (Eventually.of_forall hΦB) ⟨θ, hθ⟩
  have hsm : ContDiffOn ℝ 1 moment U := (T.contDiff.comp_contDiffOn hC1).congr
    (fun θ hθ => (he θ hθ).symm)
  let L := max (Linv : ℝ) 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have hfactor : 0 < (L * B) ^ 2 := sq_pos_of_pos (mul_pos hL hB)
  refine ⟨hsm.continuousOn.mono hKU, ((L * B) ^ 2)⁻¹, inv_pos.mpr hfactor, ?_⟩
  intro θ hθ h
  have hd := (T.hasFDerivAt.comp θ.val (M.densityL1Map_hasFDerivAt θ)).congr_of_eventuallyEq
    (by filter_upwards [M.open_domain.mem_nhds θ.property] with x hx
        exact (he x hx).symm)
  have hdm : fderiv ℝ moment θ.val h =
      ∫ x, ⟪(M.score θ).toFun x, h⟫ • Φ x
        ∂μ.withDensity (fun x => M.density θ.val x) := by
    rw [hd.fderiv]
    exact M.boundedVectorTest_derivative_eq Φ hΦ.aestronglyMeasurable B
      (Eventually.of_forall hΦB) θ h
  let ν := μ.withDensity (fun x => M.density θ.val x)
  letI : IsProbabilityMeasure ν := M.probability θ
  let a := fun x => ⟪(M.score θ).toFun x, h⟫
  have ha : MemLp a 2 ν := (M.score θ).memLp.inner_const h
  have hupper : ‖fderiv ℝ moment θ.val h‖ ≤ B * Real.sqrt ⟪h, fisherInformation (M.score θ) h⟫ := by
    rw [hdm, fisherInformation_quadratic]
    change ‖∫ x, a x • Φ x ∂ν‖ ≤ B * Real.sqrt (∫ x, (a x) ^ 2 ∂ν)
    calc
      ‖∫ x, a x • Φ x ∂ν‖ ≤ ∫ x, B * ‖a x‖ ∂ν := by
        apply norm_integral_le_of_norm_le ((ha.integrable (by norm_num)).norm.const_mul B)
        exact Eventually.of_forall fun x => by
          rw [norm_smul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hΦB x) (norm_nonneg _)
      _ = B * (∫ x, ‖a x‖ ∂ν) := integral_const_mul _ _
      _ ≤ B * Real.sqrt (∫ x, (a x) ^ 2 ∂ν) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        simpa only [Real.norm_eq_abs, sq_abs] using
          integral_norm_le_sqrt_second_moment ν a ha
  have hlower := derivative_lower_bound_of_moment_inverse
    hsm hKU M.open_domain hregular Linv hinv hθ h
  have hbound : ‖h‖ ≤ (L * B) * Real.sqrt ⟪h, fisherInformation (M.score θ) h⟫ := by
    calc
      ‖h‖ ≤ (Linv : ℝ) * ‖fderiv ℝ moment θ.val h‖ := hlower
      _ ≤ L * ‖fderiv ℝ moment θ.val h‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ L * (B * Real.sqrt ⟪h, fisherInformation (M.score θ) h⟫) :=
        mul_le_mul_of_nonneg_left hupper hL.le
      _ = _ := (mul_assoc _ _ _).symm
  have hsq := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hL.le hB.le) (Real.sqrt_nonneg _))).mpr hbound
  rw [mul_pow, Real.sq_sqrt ((fisherInformation_positiveSemidefinite (M.score θ)).2 h)] at hsq
  exact (inv_mul_le_iff₀ hfactor).2 (by simpa only [mul_comm] using hsq)

/-- The sampling branch of compact general-model efficiency: the same actual
original-budget sequence attains both relative and absolute minimax limits. -/
theorem exists_compact_sampling_efficiency
    (hC2 : ContDiffOn ℝ 2 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ}
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t : U, t.val ∈ K →
      M.allRegimeEfficiencyConstant t κ ⊤ (fderiv ℝ ψ t.val) W = ENNReal.ofReal (C t.val))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel X n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        Tendsto (fun n => dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n) (Est n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) ∧
        Tendsto (fun n => dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ε n) (δ n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) := by
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ0 : 0 ≤ κ := ge_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hWpsd : PositiveSemidefinite W := ⟨hW.1, fun h => by
    by_cases hh : h = 0
    · simp [hh]
    · exact (hW.2 h hh).le⟩
  let N := M.toC1DensityScoreModel (hC2.of_le (by norm_num))
  have hCtr (t : U) (ht : t.val ∈ K) : C t.val = Matrix.trace (operatorMatrix m W *
      rectangularOperatorMatrix (fderiv ℝ ψ t.val) *
      (operatorMatrix p (fisherInformation (N.score t)))⁻¹ *
      (rectangularOperatorMatrix (fderiv ℝ ψ t.val)).transpose) := by
    have he := hCeq t ht
    rw [allRegimeEfficiencyConstant_top] at he
    have hp : 0 < ENNReal.ofReal (Matrix.trace (operatorMatrix m W *
        rectangularOperatorMatrix (fderiv ℝ ψ t.val) *
        (operatorMatrix p (fisherInformation (M.score t)))⁻¹ *
        (rectangularOperatorMatrix (fderiv ℝ ψ t.val)).transpose)) := by
      rw [he]
      exact ENNReal.ofReal_pos.mpr (hCpos t.val ht)
    exact ((ENNReal.ofReal_eq_ofReal_iff (ENNReal.ofReal_pos.mp hp).le (hCpos t.val ht).le).mp he).symm
  have hu := N.exists_compact_sampling_limsup_upper hC2 hK hne hKU hI ψ hψ W hWpsd
    hκ0 hκ1 C hC hCpos hCtr Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare hlambda
  obtain ⟨θmax, hmaxK, hmax, Est, hprivate, hrelUpper, habsUpper, hrelMinUpper, habsMinUpper⟩ := hu
  have hψd (θ : U) (hθ : θ.val ∈ K) : HasFDerivAt ψ (fderiv ℝ ψ θ.val) θ.val :=
    ((hψ.contDiffAt (M.open_domain.mem_nhds (hKU hθ))).differentiableAt (by norm_num)).hasFDerivAt
  have hCsub : ContinuousOn (fun θ : U => C θ.val) {θ : U | θ.val ∈ K} :=
    hC.comp continuous_subtype_val.continuousOn (fun θ hθ => hθ)
  have hlamENN : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n)))
      atTop (𝓝 ⊤) := ENNReal.tendsto_ofReal_nhds_top.mpr hlambda
  obtain ⟨θlo, hloK, hlomax, habsLower⟩ := M.exists_dpCompactMinimax_lower_max
    hK hne hKU hregular hI ψ hψd W hW ε δ hε hδ hγ0 hτ ⊤ hlamENN hshare
    (fun θ : U => C θ.val) hCsub (fun θ hθ => (hCeq θ hθ).symm)
  have hmaxeq : C θlo.val = C θmax := le_antisymm (hmax _ hloK)
    (hlomax ⟨θmax, hKU hmaxK⟩ hmaxK)
  rw [hmaxeq] at habsLower
  have hrelLower := M.dpCompactRelativeMinimax_lower hne hKU hregular hI ψ hψd W hW
    ε δ hε hδ hγ0 hτ ⊤ hlamENN hshare (fun θ : U => C θ.val)
    (fun θ hθ => hCpos θ.val hθ) hCsub (fun θ hθ => (hCeq θ hθ).symm)
  simp_rw [approxDPMinimaxRisk_subtype (fun θ => μ.withDensity (fun x => M.density θ x))
    ψ _ _ _ W hKU] at habsLower
  simp_rw [dpCompactRelativeMinimaxRisk_subtype
    (fun θ => μ.withDensity (fun x => M.density θ x)) ψ C _ _ _ W hKU] at hrelLower
  have hrelCompare : ∀ n, dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
      ψ K C W n (ε n) (δ n) ≤
      dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ K C W n (ε n) (δ n) (Est n) :=
    fun n => iInf_le_of_le ⟨Est n, hprivate n⟩ le_rfl
  have habsCompare : ∀ n,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ε n) (δ n) W K ≤
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) W K :=
    fun n => mul_le_mul_right
      (approxDPMinimaxRisk_le (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) (hprivate n) W K) _
  refine ⟨θmax, hmaxK, hmax, Est, hprivate, ?_, ?_, ?_, ?_⟩
  · exact tendsto_of_le_liminf_of_limsup_le
      (hrelLower.trans (liminf_le_liminf (Eventually.of_forall hrelCompare)
        (by isBoundedDefault) (by isBoundedDefault))) hrelUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le
      (habsLower.trans (liminf_le_liminf (Eventually.of_forall habsCompare)
        (by isBoundedDefault) (by isBoundedDefault))) habsUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le hrelLower hrelMinUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le habsLower habsMinUpper
      (by isBoundedDefault) (by isBoundedDefault)

/-- Compact general-model efficiency for λ ∈ [0,∞], using the actual
all-regime DP constant and one original-budget n-record attaining sequence.
The supremum on K and the full private-mechanism infimum precede the limit. -/
private theorem exists_compact_general_efficiency_core
    (hC2 : ContDiffOn ℝ 2 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (lam : ℝ≥0∞)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t : U, t.val ∈ K →
      M.allRegimeEfficiencyConstant t κ lam (fderiv ℝ ψ t.val) W = ENNReal.ofReal (C t.val))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel X n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        Tendsto (fun n => dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n) (Est n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) ∧
        Tendsto (fun n => dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ε n) (δ n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) := by
  by_cases htop : lam = ⊤
  · subst lam
    exact M.exists_compact_sampling_efficiency hC2 hK hne hKU hregular hI ψ hψ W hW C hC hCpos hCeq
      Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare
      (ENNReal.tendsto_ofReal_nhds_top.mp hlambda)
  · have hlreal : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop
        (𝓝 (lam.toNNReal : ℝ)) := by
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _),
        ENNReal.coe_toNNReal_eq_toReal] using (ENNReal.tendsto_toReal htop).comp hlambda
    have hCe (t : U) (ht : t.val ∈ K) :
        M.allRegimeEfficiencyConstant t κ lam.toNNReal (fderiv ℝ ψ t.val) W = ENNReal.ofReal (C t.val) := by
      simpa only [ENNReal.coe_toNNReal htop] using hCeq t ht
    exact M.exists_compact_finite_efficiency hC2 hK hne hKU hregular hI ψ (hψ.of_le (by norm_num))
      W hW lam.toNNReal C hC hCpos hCe Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hτ hshare hlreal

/-- The full compact theorem with the prescribed deterministic output at
every zero-calibration index, for any fixed anchor in K. -/
theorem exists_compact_general_efficiency_with_zeroCalibration
    (hC2 : ContDiffOn ℝ 2 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (lam : ℝ≥0∞)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t : U, t.val ∈ K →
      M.allRegimeEfficiencyConstant t κ lam (fderiv ℝ ψ t.val) W = ENNReal.ofReal (C t.val))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) (anchor : K) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel X n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        (∀ n, dpCalibratedEta κ (ε n) (δ n) = 0 →
          Est n = Mechanism.deterministic (fun _ => ψ anchor.val) measurable_const) ∧
        Tendsto (fun n => dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n) (Est n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) ∧
        Tendsto (fun n => dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ε n) (δ n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) := by
  obtain ⟨θmax, hmax, hCmax, Est, hp, hr, ha, hmr, hma⟩ :=
    M.exists_compact_general_efficiency_core hC2 hK hne hKU hregular hI ψ hψ W hW lam
      C hC hCpos hCeq Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare hlambda
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ0 : 0 ≤ κ := ge_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hη := dpCompact_calibratedEta_eventually_ne_zero ε δ hκ0 hκ1 hε hδ hγ0 hτ hshare
  let E := fun n => dpCompactZeroScale (dpCalibratedEta κ (ε n) (δ n)) (ψ anchor.val) (Est n)
  have he : ∀ᶠ n in atTop, E n = Est n := by
    filter_upwards [hη] with n hn
    exact dpCompactZeroScale_of_ne_zero hn _ _
  refine ⟨θmax, hmax, hCmax, E,
    (fun n => dpCompactZeroScale_isApproxDP _ _ _ (hε n) (hδ n) (hp n)),
    (fun n hn => by simp [E, hn, dpCompactZeroScale]), ?_, ?_, hmr, hma⟩
  · apply hr.congr'
    filter_upwards [he] with n hn
    rw [hn]
  · apply ha.congr'
    filter_upwards [he] with n hn
    rw [hn]

/-- The original public signature uses the prescribed zero-calibration output. -/
theorem exists_compact_general_efficiency
    (hC2 : ContDiffOn ℝ 2 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (lam : ℝ≥0∞)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t : U, t.val ∈ K →
      M.allRegimeEfficiencyConstant t κ lam (fderiv ℝ ψ t.val) W = ENNReal.ofReal (C t.val))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel X n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        Tendsto (fun n => dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n) (Est n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) ∧
        Tendsto (fun n => dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ε n) (δ n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) := by
  classical
  let anchor : K := ⟨hne.choose, hne.choose_spec⟩
  obtain ⟨θmax, hmax, hCmax, Est, hp, _, hr, ha, hmr, hma⟩ :=
    M.exists_compact_general_efficiency_with_zeroCalibration hC2 hK hne hKU hregular hI ψ hψ
      W hW lam C hC hCpos hCeq Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare hlambda anchor
  exact ⟨θmax, hmax, hCmax, Est, hp, hr, ha, hmr, hma⟩

end FormalDP.DQMDensityModel


noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} {p m d : ℕ} {U : Set (E p)}

/-- Raw-density version of `thm:compact-regular-main` and
`thm:compact-general-efficiency`, including
`eq:compact-regular-relative-main`. The actual DQM score and density smoothness
are derived from the supplied C² square-root map, preserving the original
law, Fisher operator and all four compact risk limits. -/
theorem exists_dpCompact_regular_efficiency_of_sqrtDensity
    (hU : IsOpen U) (density : E p → X → ℝ≥0)
    (hm : ∀ θ : U, AEMeasurable (density θ.val) μ)
    (hprob : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ.val x))
    (F : E p → Lp ℝ 2 μ)
    (hF : ∀ θ : U, F θ.val =ᵐ[μ] fun x => Real.sqrt (density θ.val x : ℝ))
    (hF2 : ContDiffOn ℝ 2 F U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hI : ∀ t : U, t.val ∈ K →
      PositiveDefinite ((4 : ℝ) • gram (fderiv ℝ F t.val)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (lam : ℝ≥0∞)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t : U, t.val ∈ K →
      (DQMDensityModel.ofSqrtDensity hU density hm hprob F hF
        (hF2.differentiableOn (by norm_num))).allRegimeEfficiencyConstant
          t κ lam (fderiv ℝ ψ t.val) W = ENNReal.ofReal (C t.val))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel X n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        Tendsto (fun n => dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => density θ x))
          ψ K C W n (ε n) (δ n) (Est n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => density θ x)) ψ (Est n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) ∧
        Tendsto (fun n => dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => density θ x))
          ψ K C W n (ε n) (δ n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => density θ x)) ψ n (ε n) (δ n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) := by
  let M := DQMDensityModel.ofSqrtDensity hU density hm hprob F hF
    (hF2.differentiableOn (by norm_num))
  have hMC2 : ContDiffOn ℝ 2 M.densityL1Map U :=
    M.densityL1Map_contDiffOn_of_sqrtDensity hF2
  have hMI (t : U) (ht : t.val ∈ K) : PositiveDefinite (fisherInformation (M.score t)) := by
    rw [DQMDensityModel.ofSqrtDensity_fisher]
    exact hI t ht
  exact M.exists_compact_general_efficiency hMC2 hK hne hKU hregular hMI ψ hψ W hW
    lam C hC hCpos hCeq Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare hlambda
/-- Original density hypotheses with the source-prescribed zero-scale output. -/
theorem exists_dpCompact_regular_efficiency_of_sqrtDensity_with_zeroCalibration
    (hU : IsOpen U) (density : E p → X → ℝ≥0)
    (hm : ∀ θ : U, AEMeasurable (density θ.val) μ)
    (hprob : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ.val x))
    (F : E p → Lp ℝ 2 μ)
    (hF : ∀ θ : U, F θ.val =ᵐ[μ] fun x => Real.sqrt (density θ.val x : ℝ))
    (hF2 : ContDiffOn ℝ 2 F U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hI : ∀ t : U, t.val ∈ K →
      PositiveDefinite ((4 : ℝ) • gram (fderiv ℝ F t.val)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (lam : ℝ≥0∞)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t : U, t.val ∈ K →
      (DQMDensityModel.ofSqrtDensity hU density hm hprob F hF
        (hF2.differentiableOn (by norm_num))).allRegimeEfficiencyConstant
          t κ lam (fderiv ℝ ψ t.val) W = ENNReal.ofReal (C t.val))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) (anchor : K) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel X n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        (∀ n, dpCalibratedEta κ (ε n) (δ n) = 0 →
          Est n = Mechanism.deterministic (fun _ => ψ anchor.val) measurable_const) ∧
        Tendsto (fun n => dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => density θ x))
          ψ K C W n (ε n) (δ n) (Est n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => density θ x)) ψ (Est n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) ∧
        Tendsto (fun n => dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => density θ x))
          ψ K C W n (ε n) (δ n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => density θ x)) ψ n (ε n) (δ n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) := by
  let M := DQMDensityModel.ofSqrtDensity hU density hm hprob F hF
    (hF2.differentiableOn (by norm_num))
  have hMC2 : ContDiffOn ℝ 2 M.densityL1Map U :=
    M.densityL1Map_contDiffOn_of_sqrtDensity hF2
  have hMI (t : U) (ht : t.val ∈ K) : PositiveDefinite (fisherInformation (M.score t)) := by
    rw [DQMDensityModel.ofSqrtDensity_fisher]
    exact hI t ht
  exact M.exists_compact_general_efficiency_with_zeroCalibration hMC2 hK hne hKU hregular hMI ψ hψ W hW
    lam C hC hCpos hCeq Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare hlambda anchor

/-- The hypotheses of the current compact-set theorem
(`ass:compact-regularity`, `thm:compact-regular-main`).
The bounded identifying moment supplies both continuity of its mean and a
uniform Fisher lower bound. The same mechanism attains the relative and
absolute minimax limits for the canonical pointwise constant. -/
theorem exists_dpCompact_regular_efficiency_of_identifying_moment
    (hU : IsOpen U) (density : E p → X → ℝ≥0)
    (hm : ∀ θ : U, AEMeasurable (density θ.val) μ)
    (hprob : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ.val x))
    (F : E p → Lp ℝ 2 μ)
    (hF : ∀ θ : U, F θ.val =ᵐ[μ] fun x => Real.sqrt (density θ.val x : ℝ))
    (hF2 : ContDiffOn ℝ 2 F U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (lam : ℝ≥0∞)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t : U, t.val ∈ K →
      (DQMDensityModel.ofSqrtDensity hU density hm hprob F hF
        (hF2.differentiableOn (by norm_num))).allRegimeEfficiencyConstant
          t κ lam (fderiv ℝ ψ t.val) W = ENNReal.ofReal (C t.val))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel X n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        Tendsto (fun n => dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => density θ x))
          ψ K C W n (ε n) (δ n) (Est n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => density θ x)) ψ (Est n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) ∧
        Tendsto (fun n => dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => density θ x))
          ψ K C W n (ε n) (δ n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => density θ x)) ψ n (ε n) (δ n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) := by
  let M := DQMDensityModel.ofSqrtDensity hU density hm hprob F hF
    (hF2.differentiableOn (by norm_num))
  have hMC2 := M.densityL1Map_contDiffOn_of_sqrtDensity hF2
  obtain ⟨hΦcont, c, hc, hFisher⟩ := M.compact_fisher_uniform_of_bounded_identifying_moment
    (hMC2.of_le (by norm_num)) hKU hregular Φ hΦ hΦbound Linv hinv
  have hMI (θ : U) (hθ : θ.val ∈ K) : PositiveDefinite (fisherInformation (M.score θ)) := by
    refine ⟨fisherInformation_selfAdjoint _, fun h hh => ?_⟩
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hh))).trans_le (hFisher θ hθ h)
  exact M.exists_compact_general_efficiency hMC2 hK hne hKU hregular hMI ψ hψ W hW
    lam C hC hCpos hCeq Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare hlambda

end FormalDP
