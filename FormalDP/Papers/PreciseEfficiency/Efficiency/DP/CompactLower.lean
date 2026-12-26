import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.AllRegime
import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactRisk

/-!
# Local-to-compact DP lower bounds

`lem:compact-lower-transfer` uses the actual all-regime local minimax theorem.
The global privacy class is preserved when the displayed risk set is enlarged.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} {p d : ℕ} {U : Set (E p)}
  (M : DQMDensityModel μ U)

omit [StandardBorelSpace X] in
private theorem dp_fixedScoreWindow_eventually_subset
    (θ₀ : U) (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ε δ : ℕ → ℝ)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (R : ℝ) {V : Set (E p)} (hV : V ∈ 𝓝 θ₀.val) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ∀ᶠ n in atTop, (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
      {h | ‖A h‖ ≤ R} ⊆ V := by
  intro M₀ A
  have hAc : IsCompact {h : E p | ‖A h‖ ≤ R} :=
    dpAmbientScoreMap_isCompact_ball_of_fisher_pos M₀.centerLaw (M.score θ₀) hI R
  obtain ⟨S, hS⟩ := hAc.isBounded.exists_norm_le
  have hσ : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hw := affineWindow_eventually_subset θ₀.val (fun _ => S)
    (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) (fun _ => Real.sqrt_nonneg _)
    (by simpa using hσ.const_mul S) hV
  filter_upwards [hw] with n hn θ hθ
  obtain ⟨h, hh, rfl⟩ := hθ
  exact hn ⟨h, hS h hh, rfl⟩

/-- Each interior parameter contributes its actual local constant to the
compact absolute minimax lower bound. No compactness or constant-continuity
assumption is needed at this step. -/
theorem dpCompactMinimax_lower_at_interior
    {K : Set (E p)} (θ₀ : U) (hθ₀ : θ₀.val ∈ interior K)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    M.allRegimeEfficiencyConstant θ₀ κ lam J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk (fun θ : U => μ.withDensity (fun x => M.density θ.val x))
          (fun θ : U => ψ θ.val) n (ε n) (δ n) W {θ : U | θ.val ∈ K}) atTop := by
  rw [← M.allRegime_fixedWindow_minimax_characterization θ₀ hI ψ J hψ W hW
    ε δ hε hδ hγ0 hτ lam hlam hshare]
  apply iSup_le
  intro R
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [M.dp_fixedScoreWindow_eventually_subset θ₀ hI ε δ hτ R
    (mem_interior_iff_mem_nhds.mp hθ₀)] with n hn
  exact mul_le_mul_right (approxDPMinimaxRisk_mono_set (M.toCentralL1 θ₀).modelLaw
    (fun θ : U => ψ θ.val) n (ε n) (δ n) W
    (fun θ hθ => hn hθ)) _

/-- `eq:compact-relative-lower`: local continuity and positivity of the
normalizing constant at one interior center suffice. Its center value is
identified with the actual all-regime DP constant. -/
theorem dpCompactRelativeMinimax_lower_at_interior
    {K : Set (E p)} (θ₀ : U) (hθ₀ : θ₀.val ∈ interior K)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (C : U → ℝ) (hCpos : ∀ θ : U, θ.val ∈ K → 0 < C θ)
    (hCcont : ContinuousWithinAt C {θ : U | θ.val ∈ K} θ₀)
    (hCeq : ENNReal.ofReal (C θ₀) = M.allRegimeEfficiencyConstant θ₀ κ lam J W) :
    1 ≤ liminf (fun n => dpCompactRelativeMinimaxRisk
      (fun θ : U => μ.withDensity (fun x => M.density θ.val x)) (fun θ : U => ψ θ.val)
      {θ : U | θ.val ∈ K} C W n (ε n) (δ n)) atTop := by
  let r := fun n => dpCompactRelativeMinimaxRisk
    (fun θ : U => μ.withDensity (fun x => M.density θ.val x)) (fun θ : U => ψ θ.val)
    {θ : U | θ.val ∈ K} C W n (ε n) (δ n)
  have hC0 := hCpos θ₀ (interior_subset hθ₀)
  have he (ξ : ℝ) (hξ : 0 < ξ) :
      ENNReal.ofReal ((C θ₀ + ξ)⁻¹) * ENNReal.ofReal (C θ₀) ≤ liminf r atTop := by
    obtain ⟨a, ha, hball⟩ := Metric.continuousWithinAt_iff.mp hCcont ξ hξ
    rw [hCeq, ← M.allRegime_fixedWindow_minimax_characterization θ₀ hI ψ J hψ W hW
      ε δ hε hδ hγ0 hτ lam hlam hshare, ENNReal.mul_iSup]
    apply iSup_le
    intro R
    rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [M.dp_fixedScoreWindow_eventually_subset θ₀ hI ε δ hτ R
      (mem_interior_iff_mem_nhds.mp hθ₀),
      M.dp_fixedScoreWindow_eventually_subset θ₀ hI ε δ hτ R (Metric.ball_mem_nhds _ ha),
      eventually_gt_atTop (0 : ℕ)] with n hn hna hnpos
    have hs : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      unfold dpSigmaSq
      positivity
    have h := scaled_localMinimax_le_dpCompactRelativeMinimax
      (fun θ : U => μ.withDensity (fun x => M.density θ.val x)) (fun θ : U => ψ θ.val)
      (Set.preimage_mono (f := fun θ : U => θ.val) hn) C W hs (add_pos hC0 hξ) (fun θ hθ =>
        ⟨hCpos θ (hn hθ), by
          have hh := hball (hn hθ) (show dist θ θ₀ < a from hna hθ)
          rw [Real.dist_eq] at hh
          linarith [(abs_lt.mp hh).2]⟩)
    convert h using 1 <;> first
    | rfl
    | rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_rev]; rfl
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal ((C θ₀ + 1 / ((k : ℝ) + 1))⁻¹) *
      ENNReal.ofReal (C θ₀)) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).inv₀ (by simpa using hC0.ne')
    have hm := ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto _ |>.comp ht)
      (Or.inr ENNReal.ofReal_ne_top : ENNReal.ofReal ((C θ₀ + 0)⁻¹) ≠ 0 ∨ ENNReal.ofReal (C θ₀) ≠ ⊤)
    simpa only [Function.comp_def, add_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hC0.le), inv_mul_cancel₀ hC0.ne',
      ENNReal.ofReal_one] using hm
  exact le_of_tendsto ht (Eventually.of_forall fun k => he _ (by positivity))

/-- `eq:compact-unnormalized-lower`: the largest continuous pointwise
constant is attained, and is a lower bound for the absolute compact minimax
risk. Boundary maximizers are reached by actual interior parameters. -/
theorem exists_dpCompactMinimax_lower_max
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hI : ∀ θ : U, θ.val ∈ K → PositiveDefinite (fisherInformation (M.score θ)))
    (ψ : E p → E d)
    (hψ : ∀ θ : U, θ.val ∈ K → HasFDerivAt ψ (fderiv ℝ ψ θ.val) θ.val)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (C : U → ℝ) (hCcont : ContinuousOn C {θ : U | θ.val ∈ K})
    (hCeq : ∀ θ : U, θ.val ∈ K → ENNReal.ofReal (C θ) =
      M.allRegimeEfficiencyConstant θ κ lam (fderiv ℝ ψ θ.val) W) :
    ∃ θmax : U, θmax.val ∈ K ∧ (∀ θ : U, θ.val ∈ K → C θ ≤ C θmax) ∧
      ENNReal.ofReal (C θmax) ≤
        liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ : U => μ.withDensity (fun x => M.density θ.val x))
            (fun θ : U => ψ θ.val) n (ε n) (δ n) W {θ : U | θ.val ∈ K}) atTop := by
  have hpre : IsCompact (Subtype.val ⁻¹' K : Set U) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have heq : Subtype.val '' (Subtype.val ⁻¹' K : Set U) = K := by
      ext θ
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro ht; exact ⟨⟨θ, hKU ht⟩, ht, rfl⟩
    rwa [heq]
  have hnpre : (Subtype.val ⁻¹' K : Set U).Nonempty := by
    obtain ⟨θ, hθ⟩ := hne
    exact ⟨⟨θ, hKU hθ⟩, hθ⟩
  obtain ⟨b, hb, hmax⟩ := hpre.exists_isMaxOn hnpre hCcont
  refine ⟨b, hb, hmax, ?_⟩
  obtain ⟨θ, hθ, ht⟩ := mem_closure_iff_seq_limit.mp (hregular ▸ hb)
  let t : ℕ → U := fun n => ⟨θ n, hKU (interior_subset (hθ n))⟩
  have htt : Tendsto t atTop (𝓝 b) := tendsto_subtype_rng.mpr ht
  have hct := (hCcont b hb).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨htt, Eventually.of_forall fun n =>
      (show (t n).val ∈ K from interior_subset (hθ n))⟩)
  apply le_of_tendsto (ENNReal.continuous_ofReal.tendsto _ |>.comp hct)
  apply Eventually.of_forall
  intro n
  dsimp only [Function.comp_def]
  rw [hCeq (t n) (interior_subset (hθ n))]
  exact M.dpCompactMinimax_lower_at_interior (t n) (hθ n) (hI (t n) (interior_subset (hθ n)))
    ψ _ (hψ (t n) (interior_subset (hθ n))) W hW ε δ hε hδ hγ0 hτ lam hlam hshare

/-- The relative part of `lem:compact-lower-transfer`, with the interior
center selected from the nonempty compact set rather than supplied. -/
theorem dpCompactRelativeMinimax_lower
    {K : Set (E p)} (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hI : ∀ θ : U, θ.val ∈ K → PositiveDefinite (fisherInformation (M.score θ)))
    (ψ : E p → E d)
    (hψ : ∀ θ : U, θ.val ∈ K → HasFDerivAt ψ (fderiv ℝ ψ θ.val) θ.val)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (C : U → ℝ) (hCpos : ∀ θ : U, θ.val ∈ K → 0 < C θ)
    (hCcont : ContinuousOn C {θ : U | θ.val ∈ K})
    (hCeq : ∀ θ : U, θ.val ∈ K → ENNReal.ofReal (C θ) =
      M.allRegimeEfficiencyConstant θ κ lam (fderiv ℝ ψ θ.val) W) :
    1 ≤ liminf (fun n => dpCompactRelativeMinimaxRisk
      (fun θ : U => μ.withDensity (fun x => M.density θ.val x)) (fun θ : U => ψ θ.val)
      {θ : U | θ.val ∈ K} C W n (ε n) (δ n)) atTop := by
  have hint : (interior K).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, closure_empty] at hregular
    exact hne.ne_empty hregular
  obtain ⟨θ, hθ⟩ := hint
  let θ₀ : U := ⟨θ, hKU (interior_subset hθ)⟩
  exact M.dpCompactRelativeMinimax_lower_at_interior θ₀ hθ
    (hI θ₀ (interior_subset hθ)) ψ _ (hψ θ₀ (interior_subset hθ)) W hW
    ε δ hε hδ hγ0 hτ lam hlam hshare C hCpos
    (hCcont θ₀ (show θ₀.val ∈ K from interior_subset hθ))
    (hCeq θ₀ (interior_subset hθ))

end FormalDP.DQMDensityModel
