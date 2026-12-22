import FormalDP.Papers.PreciseEfficiency.Efficiency.Compact.Minimax
import FormalDP.PrivateStatistics.Risk.GDP

/-!
# Compact efficiency under GDP

Manuscript `cor:gdp-unified-efficiency`. The GDP budget b is converted to the
original variance scale with ρ=b²/2; no risk or model assumptions are changed.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Relative minimax risk over the full GDP class on the manuscript scale. -/
def compactRelativeGDPMinimaxRisk (K : Set (E p)) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (b : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ Q : {Q : EstimatorKernel X n p // IsGDP Q (b n)},
    M.compactRelativeMaxRisk K W hβ (fun n => (b n)^2/2) n Q.val

theorem compactRelativeMinimax_le_gdp (K : Set (E p)) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (b : ℕ → ℝ) (n : ℕ) :
    M.compactRelativeMinimaxRisk K W hβ (fun n => (b n)^2/2) n ≤
      M.compactRelativeGDPMinimaxRisk K W hβ b n := by
  apply le_iInf
  intro Q
  exact iInf_le_of_le ⟨Q.val, Q.property.isZCDP Q.val⟩ le_rfl

/-- The GDP compact relative minimax risk tends to one, on all privacy regimes. -/
theorem compactRelativeGDPMinimax_tendsto [SigmaFinite μ]
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set (E p)}
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K)
    (hF : ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K))
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hgrowth : Tendsto (fun n : ℕ => (n : ℝ)^2 * ((b n)^2/2)) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ((b n)^2/2) /
      (1 + (n : ℝ) * ((b n)^2/2))) atTop (𝓝 β)) :
    Tendsto (fun n => M.compactRelativeGDPMinimaxRisk K W hβ b n) atTop (𝓝 1) := by
  let ρ := fun n => (b n)^2/2
  have hρ : ∀ n, 0 < ρ n := fun n => by dsimp [ρ]; have := hb n; positivity
  have hl := M.compactRelativeMinimax_tendsto hC1 hK hne hKU hregular hW hW0 hβ
    hI hid hF ρ hρ hgrowth hshare
  obtain ⟨Q, hQ, hu, _⟩ := M.exists_compact_gdp_upper hC1 hK hne hKU hW hW0 hβ
    hI hid (fun _ => hF) ρ hρ hgrowth hshare
  have hQ' (n : ℕ) : IsGDP (Q n) (b n) := by
    have hh := hQ n
    simpa only [ρ, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_sq (hb n).le] using hh
  apply tendsto_of_le_liminf_of_limsup_le
  · exact (show (1 : ℝ≥0∞) = liminf (fun n => M.compactRelativeMinimaxRisk K W hβ ρ n) atTop
      from hl.liminf_eq.symm).trans_le
      (liminf_le_liminf (Eventually.of_forall fun n => M.compactRelativeMinimax_le_gdp K W hβ b n))
  · apply le_trans _ hu
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    exact Eventually.of_forall fun n => iInf_le_of_le ⟨Q n, hQ' n⟩ le_rfl
  · isBoundedDefault
  · isBoundedDefault

/-- Absolute GDP compact efficiency, retaining a possibly boundary maximizer. -/
theorem exists_compactGDPMinimax_tendsto_max [SigmaFinite μ]
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set (E p)}
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K)
    (hF : ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K))
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hgrowth : Tendsto (fun n : ℕ => (n : ℝ)^2 * ((b n)^2/2)) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ((b n)^2/2) /
      (1 + (n : ℝ) * ((b n)^2/2))) atTop (𝓝 β)) :
    ∃ θmax : U, θmax.val ∈ K ∧
      (∀ θ : U, θ.val ∈ K → unifiedEfficiencyConstant (M.score θ) W hβ ≤
        unifiedEfficiencyConstant (M.score θmax) W hβ) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2)))⁻¹) *
        gdpMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (b n)
          ((operatorMatrix p).symm W) K) atTop
        (𝓝 (unifiedEfficiencyConstant (M.score θmax) W hβ)) := by
  let ρ := fun n => (b n)^2/2
  have hρ : ∀ n, 0 < ρ n := fun n => by dsimp [ρ]; have := hb n; positivity
  obtain ⟨t, htK, hmax, hl⟩ := M.exists_compactMinimax_tendsto_max hC1 hK hne hKU hregular
    hW hW0 hβ hI hid hF ρ hρ hgrowth hshare
  refine ⟨t, htK, hmax, ?_⟩
  have hfin := unifiedEfficiencyConstant_ne_top (M.score t) hW hβ (hI t htK)
  have hpos := M.unifiedEfficiencyConstant_toReal_pos t hW hW0 hβ (hI t htK)
  obtain ⟨Q, hQ, hu, _⟩ := M.exists_compact_gdp_upper hC1 hK hne hKU hW hW0 hβ
    hI hid (fun _ => hF) ρ hρ hgrowth hshare
  have hQ' (n : ℕ) : IsGDP (Q n) (b n) := by
    have hh := hQ n
    simpa only [ρ, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_sq (hb n).le] using hh
  have hcomp : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
        gdpMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (b n)
          ((operatorMatrix p).symm W) K ≤
      ENNReal.ofReal (unifiedEfficiencyConstant (M.score t) W hβ).toReal *
        M.compactRelativeMaxRisk K W hβ ρ n (Q n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply (mul_le_mul_right (gdpMinimaxRisk_le _ id (Q n) (hQ' n) _ K) _).trans
    exact M.scaled_compactRisk_le_relative hKU W hβ ρ n (Q n)
      (commonVarianceScale_pos (by exact_mod_cast hn) (by have := hρ n; positivity))
      (fun θ hθ => ⟨M.unifiedEfficiencyConstant_toReal_pos θ hW hW0 hβ (hI θ hθ),
        ENNReal.toReal_mono hfin (hmax θ hθ)⟩)
  apply tendsto_of_le_liminf_of_limsup_le
  · exact hl.liminf_eq.symm.trans_le (liminf_le_liminf (Eventually.of_forall fun n =>
      mul_le_mul_right (privateMinimaxRisk_le_gdpMinimaxRisk _ id n (b n) _ K) _))
  · apply (limsup_le_limsup hcomp).trans
    have hm := ENNReal.limsup_mul_le'
      (u := fun _ : ℕ => ENNReal.ofReal (unifiedEfficiencyConstant (M.score t) W hβ).toReal)
      (v := fun n => M.compactRelativeMaxRisk K W hβ ρ n (Q n)) (f := atTop)
      (Or.inl (by simpa using (ENNReal.ofReal_pos.mpr hpos).ne'))
      (Or.inl (by simp))
    simp only [limsup_const] at hm
    exact hm.trans ((mul_le_mul_right hu _).trans_eq (by simp [ENNReal.ofReal_toReal hfin]))
  · isBoundedDefault
  · isBoundedDefault

/-- Absolute GDP minimax efficiency as the supremum of the original constants. -/
theorem compactGDPMinimax_tendsto [SigmaFinite μ]
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set (E p)}
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K)
    (hF : ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K))
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hgrowth : Tendsto (fun n : ℕ => (n : ℝ)^2 * ((b n)^2/2)) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ((b n)^2/2) /
      (1 + (n : ℝ) * ((b n)^2/2))) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2)))⁻¹) *
      gdpMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (b n)
        ((operatorMatrix p).symm W) K) atTop
      (𝓝 (⨆ θ : {θ : U | θ.val ∈ K}, unifiedEfficiencyConstant (M.score θ.val) W hβ)) := by
  obtain ⟨t, htK, hmax, ht⟩ := M.exists_compactGDPMinimax_tendsto_max
    hC1 hK hne hKU hregular hW hW0 hβ hI hid hF b hb hgrowth hshare
  have heq : (⨆ θ : {θ : U | θ.val ∈ K}, unifiedEfficiencyConstant (M.score θ.val) W hβ) =
      unifiedEfficiencyConstant (M.score t) W hβ := by
    apply le_antisymm
    · exact iSup_le fun θ => hmax θ.val θ.property
    · exact le_iSup_of_le ⟨t, htK⟩ le_rfl
  rwa [heq]

end FormalDP.DQMDensityModel
end
