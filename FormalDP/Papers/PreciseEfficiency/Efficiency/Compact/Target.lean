import FormalDP.Papers.PreciseEfficiency.Extensions.DifferentiableTarget
import FormalDP.Papers.PreciseEfficiency.UpperBounds.Localization.TargetCompactUpper

/-!
# Compact minimax efficiency for differentiable targets

Finite-sample comparisons retain arbitrary extended-valued estimator risks.
The lower bounds use the slow windows of the nonlinear local target theorem.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

variable [SigmaFinite μ]

/-- A single interior center gives the sharp relative minimax lower bound.
Compactness and identifiability are only needed for the matching upper bound. -/
theorem compactTargetRelativeMinimax_lower
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K N : Set (E p)} (hKU : K ⊆ U)
    (θ₀ : U) (hθ₀ : θ₀.val ∈ interior K)
    (hN : IsOpen N) (hKN : K ⊆ N)
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (hD : ∀ θ ∈ K, fderiv ℝ ψ θ ≠ 0)
    (L : E d →L[ℝ] E d) (hL : PositiveDefinite L)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    1 ≤ liminf (fun n => M.compactTargetRelativeMinimaxRisk K ψ L hβ ρ n) atTop := by
  let C := (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ₀.val) L)) hβ).toReal
  have hCpos : 0 < C := M.targetEfficiencyConstant_pos θ₀ (hD θ₀.val (interior_subset hθ₀)) hL hβ
    (hI θ₀ (interior_subset hθ₀))
  let s := fun n : ℕ => commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)
  let σ := fun n => Real.sqrt (s n)
  have hLp : PositiveSemidefinite L :=
    (operatorMatrix_posSemidef_iff L).mp (((operatorMatrix_posDef_iff L).mpr hL).posSemidef)
  have hWp (θ : U) : (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)).PosSemidef :=
    (operatorMatrix_posSemidef_iff _).mpr (pullbackWeight_positiveSemidefinite _ hLp)
  have hd : HasFDerivAt ψ (fderiv ℝ ψ θ₀.val) θ₀.val :=
    ((hψ.contDiffAt (hN.mem_nhds (hKN (interior_subset hθ₀)))).differentiableAt
      (by norm_num)).hasFDerivAt
  obtain ⟨R, hR, hr, hl⟩ := M.exists_differentiableTarget_local_minimax θ₀ hC1 ψ
    (fderiv ℝ ψ θ₀.val) hd L hLp (hI θ₀ (interior_subset hθ₀)) ρ hρ hb hβ hshare
  let S := fun n => {θ : E p | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val + σ n • u}
  have hSK : ∀ᶠ n in atTop, S n ⊆ K := affineWindow_eventually_subset θ₀.val (fun n => (R n : ℝ)) σ
    (fun n => Real.sqrt_nonneg _) hr (mem_interior_iff_mem_nhds.mp hθ₀)
  have hc := M.targetEfficiencyConstant_continuousOn hC1 hN hKN ψ hψ L hLp hβ hI hF
  have he (ε : ℝ) (hε : 0 < ε) :
      ENNReal.ofReal ((C + ε)⁻¹) * unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ₀.val) L)) hβ ≤
      liminf (fun n => M.compactTargetRelativeMinimaxRisk K ψ L hβ ρ n) atTop := by
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp
      (hc θ₀ (show θ₀.val ∈ K from interior_subset hθ₀)) ε hε
    have hball := affineWindow_eventually_subset θ₀.val (fun n => (R n : ℝ)) σ (fun n => Real.sqrt_nonneg _) hr
      (Metric.ball_mem_nhds θ₀.val hδ)
    have hcomp : ∀ᶠ n in atTop,
        ENNReal.ofReal ((C + ε)⁻¹) * (ENNReal.ofReal ((s n)⁻¹) *
          privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ρ n) L (S n)) ≤
        M.compactTargetRelativeMinimaxRisk K ψ L hβ ρ n := by
      filter_upwards [hSK, hball, eventually_gt_atTop (0 : ℕ)] with n hn hnball hnpos
      have hspos : 0 < s n := commonVarianceScale_pos (by exact_mod_cast hnpos)
        (by have := hρ n; positivity)
      have hh := M.scaled_localTargetMinimax_le_compactTargetRelativeMinimax hn (hn.trans hKU) ψ L hβ ρ n
        (add_pos hCpos hε) hspos (fun θ hθ =>
          ⟨M.targetEfficiencyConstant_pos θ (hD θ.val (hn hθ)) hL hβ (hI θ (hn hθ)), by
            have ht := hd (hn hθ) (show dist θ θ₀ < δ from hnball hθ)
            rw [Real.dist_eq] at ht
            simpa only [C, add_comm] using (sub_lt_iff_lt_add.mp (abs_lt.mp ht).2).le⟩)
      convert hh using 1
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_rev]
    exact (ENNReal.Tendsto.const_mul hl (Or.inr ENNReal.ofReal_ne_top)).liminf_eq.symm.le.trans
      (liminf_le_liminf hcomp)
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal ((C + 1 / ((k : ℝ) + 1))⁻¹) *
      unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ₀.val) L)) hβ) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).inv₀ (by simpa using hCpos.ne')
    have heq : ENNReal.ofReal C = unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ₀.val) L)) hβ :=
      ENNReal.ofReal_toReal (unifiedEfficiencyConstant_ne_top (M.score θ₀) (hWp θ₀) hβ
        (hI θ₀ (interior_subset hθ₀)))
    have hm := ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto _ |>.comp ht)
      (Or.inr (unifiedEfficiencyConstant_ne_top (M.score θ₀) (hWp θ₀) hβ
        (hI θ₀ (interior_subset hθ₀))))
    simpa only [Function.comp_def, add_zero, ← heq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hCpos.le),
      inv_mul_cancel₀ hCpos.ne', ENNReal.ofReal_one] using hm
  exact le_of_tendsto ht (Eventually.of_forall fun k => he _ (by positivity))
/-- Manuscript `eq:differentiable-target-compact-risk`: exact relative minimax efficiency on a
nonempty compact set equal to the closure of its interior, for all β ∈ [0,1]. -/
theorem compactTargetRelativeMinimax_tendsto
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K N : Set (E p)}
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hN : IsOpen N) (hKN : K ⊆ N)
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (hD : ∀ θ ∈ K, fderiv ℝ ψ θ ≠ 0)
    (L : E d →L[ℝ] E d) (hL : PositiveDefinite L)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K)
    (hF : ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n => M.compactTargetRelativeMinimaxRisk K ψ L hβ ρ n) atTop (𝓝 1) := by
  have hint : (interior K).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, closure_empty] at hregular
    exact hne.ne_empty hregular
  obtain ⟨θ₀, hθ₀⟩ := hint
  have hl := M.compactTargetRelativeMinimax_lower hC1 hKU ⟨θ₀, hKU (interior_subset hθ₀)⟩
    hθ₀ hN hKN ψ hψ hD L hL hβ hI (fun _ => hF) ρ hρ hb hshare
  obtain ⟨Q, hQ, hu, _⟩ := M.exists_compact_target_private_upper hC1 hK hne hKU hN hKN ψ hψ hD L hL hβ hI hid
    (fun _ => hF) ρ hρ hb hshare
  apply tendsto_of_le_liminf_of_limsup_le hl
  apply le_trans _ hu
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  exact Eventually.of_forall fun n => iInf_le_of_le ⟨Q n, hQ n⟩ le_rfl
/-- Every interior center contributes its target local constant to the compact
absolute lower bound. Only differentiability at that center is needed. -/
theorem compactTargetMinimax_lower_at_interior
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set (E p)}
    (θ₀ : U) (hθ₀ : θ₀.val ∈ interior K)
    (ψ : E p → E d) (B : E p →L[ℝ] E d) (hd : HasFDerivAt ψ B θ₀.val)
    (L : E d →L[ℝ] E d) (hL : PositiveSemidefinite L)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p (pullbackWeight B L)) hβ ≤
      liminf (fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
        privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ρ n) L K) atTop := by
  obtain ⟨R, _, hr, hl⟩ := M.exists_differentiableTarget_local_minimax θ₀ hC1 ψ B hd L hL
    hI ρ hρ hb hβ hshare
  have hSK := affineWindow_eventually_subset θ₀.val (fun n => (R n : ℝ))
    (fun n => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
    (fun n => Real.sqrt_nonneg _) hr (mem_interior_iff_mem_nhds.mp hθ₀)
  apply hl.liminf_eq.symm.le.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hSK] with n hn
  exact mul_le_mul_right (privateMinimaxRisk_mono_set _ ψ n (ρ n) L hn) _

/-- Manuscript `eq:differentiable-target-compact-minimax`: the normalized absolute minimax risk
converges to an attained maximum of the actual parameter-dependent constants. -/
theorem exists_compactTargetMinimax_tendsto_max
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K N : Set (E p)}
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hN : IsOpen N) (hKN : K ⊆ N)
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (hD : ∀ θ ∈ K, fderiv ℝ ψ θ ≠ 0)
    (L : E d →L[ℝ] E d) (hL : PositiveDefinite L)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K)
    (hF : ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    ∃ θmax : U, θmax.val ∈ K ∧
      (∀ θ : U, θ.val ∈ K → unifiedEfficiencyConstant (M.score θ) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)) hβ ≤
        unifiedEfficiencyConstant (M.score θmax) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θmax.val) L)) hβ) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
        privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ρ n)
          L K) atTop
        (𝓝 (unifiedEfficiencyConstant (M.score θmax) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θmax.val) L)) hβ)) := by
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
  have hLp : PositiveSemidefinite L :=
    (operatorMatrix_posSemidef_iff L).mp (((operatorMatrix_posDef_iff L).mpr hL).posSemidef)
  have hWp (θ : U) : (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)).PosSemidef :=
    (operatorMatrix_posSemidef_iff _).mpr (pullbackWeight_positiveSemidefinite _ hLp)
  have hcD : ∀ θ : U, θ.val ∈ K → ContinuousAt (fun t : U => fderiv ℝ ψ t.val) θ := by
    intro θ hθ
    have hd := ((hψ.continuousOn_fderiv_of_isOpen hN (by norm_num)) θ.val
      (hKN hθ)).continuousAt (hN.mem_nhds (hKN hθ))
    exact hd.comp (f := Subtype.val) continuous_subtype_val.continuousAt
  obtain ⟨hc, a, ha, b, hbK, ha0, hbounds⟩ := M.targetEfficiencyConstant_compact_bounds hC1 hpre hnpre
    (fun θ : U => fderiv ℝ ψ θ.val) hcD (fun θ hθ => hD θ.val hθ) hL hβ hI (fun _ => hF)
  have hfin (θ : U) (hθ : θ.val ∈ K) :=
    unifiedEfficiencyConstant_ne_top (M.score θ) (hWp θ) hβ (hI θ hθ)
  have hbpos := M.targetEfficiencyConstant_pos b (hD b.val hbK) hL hβ (hI b hbK)
  refine ⟨b, hbK, ?_, ?_⟩
  · intro θ hθ
    exact (ENNReal.toReal_le_toReal (hfin θ hθ) (hfin b hbK)).mp (hbounds θ hθ).2
  · let r := fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
        privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ρ n)
          L K
    have hl : unifiedEfficiencyConstant (M.score b) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ b.val) L)) hβ ≤ liminf r atTop := by
      obtain ⟨θ, hθ, ht⟩ := mem_closure_iff_seq_limit.mp (hregular ▸ hbK)
      let t : ℕ → U := fun n => ⟨θ n, hKU (interior_subset (hθ n))⟩
      have htt : Tendsto t atTop (𝓝 b) := tendsto_subtype_rng.mpr ht
      have hct := (hc b hbK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨htt, Eventually.of_forall fun n => (show (t n).val ∈ K from interior_subset (hθ n))⟩)
      have hce := ENNReal.continuous_ofReal.tendsto _ |>.comp hct
      rw [ENNReal.ofReal_toReal (hfin b hbK)] at hce
      apply le_of_tendsto hce
      apply Eventually.of_forall
      intro n
      dsimp only [Function.comp_def]
      rw [ENNReal.ofReal_toReal (hfin (t n) (interior_subset (hθ n)))]
      have hd : HasFDerivAt ψ (fderiv ℝ ψ (t n).val) (t n).val :=
        ((hψ.contDiffAt (hN.mem_nhds (hKN (interior_subset (hθ n))))).differentiableAt
          (by norm_num)).hasFDerivAt
      exact M.compactTargetMinimax_lower_at_interior hC1 (t n) (hθ n) ψ _ hd L hLp hβ
        (hI (t n) (interior_subset (hθ n))) ρ hρ hb hshare
    obtain ⟨Q, hQ, hu, _⟩ := M.exists_compact_target_private_upper hC1 hK hne hKU hN hKN ψ hψ hD L hL hβ hI hid
      (fun _ => hF) ρ hρ hb hshare
    have hcomp : ∀ᶠ n in atTop, r n ≤
        ENNReal.ofReal (unifiedEfficiencyConstant (M.score b) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ b.val) L)) hβ).toReal *
          M.compactTargetRelativeMaxRisk K ψ L hβ ρ n (Q n) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      apply (mul_le_mul_right (privateMinimaxRisk_le _ ψ (Q n) (hQ n) _ K) _).trans
      exact M.scaled_compactTargetRisk_le_relative hKU ψ L hβ ρ n (Q n)
        (commonVarianceScale_pos (by exact_mod_cast hn) (by have := hρ n; positivity))
        (fun θ hθ => ⟨M.targetEfficiencyConstant_pos θ (hD θ.val hθ) hL hβ (hI θ hθ),
          (hbounds θ hθ).2⟩)
    apply tendsto_of_le_liminf_of_limsup_le hl
    apply (limsup_le_limsup hcomp).trans
    have hm := ENNReal.limsup_mul_le'
      (u := fun _ : ℕ => ENNReal.ofReal (unifiedEfficiencyConstant (M.score b) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ b.val) L)) hβ).toReal)
      (v := fun n => M.compactTargetRelativeMaxRisk K ψ L hβ ρ n (Q n)) (f := atTop)
      (Or.inl (by simpa using (ENNReal.ofReal_pos.mpr hbpos).ne'))
      (Or.inl (by simp))
    simp only [limsup_const] at hm
    exact hm.trans ((mul_le_mul_right hu _).trans_eq (by simp [ENNReal.ofReal_toReal (hfin b hbK)]))
/-- The absolute compact minimax limit written as the supremum of efficiency
constants. The preceding theorem proves that this supremum is attained. -/
theorem compactTargetMinimax_tendsto
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K N : Set (E p)}
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hN : IsOpen N) (hKN : K ⊆ N)
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (hD : ∀ θ ∈ K, fderiv ℝ ψ θ ≠ 0)
    (L : E d →L[ℝ] E d) (hL : PositiveDefinite L)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K)
    (hF : ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ρ n)
        L K) atTop
      (𝓝 (⨆ θ : {θ : U | θ.val ∈ K}, unifiedEfficiencyConstant (M.score θ.val) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val.val) L)) hβ)) := by
  obtain ⟨b, hbK, hmax, ht⟩ := M.exists_compactTargetMinimax_tendsto_max hC1 hK hne hKU hregular
    hN hKN ψ hψ hD L hL hβ hI hid hF ρ hρ hb hshare
  have heq : (⨆ θ : {θ : U | θ.val ∈ K}, unifiedEfficiencyConstant (M.score θ.val) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val.val) L)) hβ) =
      unifiedEfficiencyConstant (M.score b) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ b.val) L)) hβ := by
    apply le_antisymm
    · exact iSup_le fun θ => hmax θ.val θ.property
    · exact le_iSup_of_le ⟨b, hbK⟩ le_rfl
  rwa [heq]
end FormalDP.DQMDensityModel
end
