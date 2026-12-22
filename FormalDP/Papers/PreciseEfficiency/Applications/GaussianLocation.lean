import FormalDP.Statistics.Models.GaussianLocation
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local
import FormalDP.Papers.PreciseEfficiency.Efficiency.Compact.Minimax
import FormalDP.Papers.PreciseEfficiency.Reductions.Spherical

/-!
# Gaussian location efficiency constants

`prop:gauss-mean` and `eq:gauss-unified-constant`: exact fixed-score variational
constants at every center and positive known scale. The unique threshold is
expressed in standard Gaussian radius units. The actual DQM/C1 model also
instantiates the local minimax theorem at every privacy share and PSD loss.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace FormalDP
variable {p : ℕ}

/-- `eq:gauss-unified-threshold`: the standardized threshold is unique. -/
theorem gaussianLocation_unique_threshold (hp : 0 < p) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! b : ℝ, 0 < b ∧ (∫ z : E p, max (‖z‖/b-1) 0 ∂stdGaussian (E p)) =
      2*(p : ℝ)*(1-β)/β := by
  apply existsUnique_radial_threshold_of_secondMoment
    (standardGaussianScore p).memLp.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  · change 0 < ∫ z : E p, ‖z‖^2 ∂stdGaussian (E p)
    rw [standardGaussian_norm_secondMoment]
    exact_mod_cast hp
  · have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
    positivity

/-- Convert a standard-radius root to the actual score-radius root. -/
theorem gaussianLocation_score_threshold (θ : E p) {σ b : ℝ} (hσ : 0 < σ) :
    (∫ x, max (‖(gaussianLocationScore θ σ hσ).toFun x‖/(σ⁻¹*b)-1) 0
      ∂gaussianLocationLaw θ σ) =
      ∫ z : E p, max (‖z‖/b-1) 0 ∂stdGaussian (E p) := by
  rw [gaussianLocationScore_radius_integral θ hσ (fun r => max (r/(σ⁻¹*b)-1) 0) (by fun_prop)]
  congr 1
  funext z
  rw [mul_div_mul_left _ _ (inv_ne_zero hσ.ne')]

/-- The clipping denominator scales by the inverse variance. -/
theorem gaussianLocation_score_denominator (θ : E p) {σ b : ℝ} (hσ : 0 < σ) :
    (∫ x, ‖(gaussianLocationScore θ σ hσ).toFun x‖ *
      min ‖(gaussianLocationScore θ σ hσ).toFun x‖ (σ⁻¹*b) ∂gaussianLocationLaw θ σ) =
      σ⁻¹^2 * ∫ z : E p, ‖z‖ * min ‖z‖ b ∂stdGaussian (E p) := by
  rw [gaussianLocationScore_radius_integral θ hσ (fun r => r*min r (σ⁻¹*b)) (by fun_prop)]
  simp_rw [← mul_min_of_nonneg _ _ (inv_nonneg.mpr hσ.le)]
  calc
    _ = ∫ z : E p, σ⁻¹^2 * (‖z‖ * min ‖z‖ b) ∂stdGaussian (E p) := by
      congr 1
      funext z
      ring
    _ = _ := integral_const_mul _ _

/-- Exact interior constant for the actual Gaussian score, in standard units. -/
theorem gaussianLocation_unifiedConstant (θ : E p) {σ β b : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hβ0 : 0 < β) (hβ1 : β < 1) (hb : 0 < b)
    (hroot : (∫ z : E p, max (‖z‖/b-1) 0 ∂stdGaussian (E p)) = 2*(p : ℝ)*(1-β)/β) :
    unifiedEfficiencyConstant (gaussianLocationScore θ σ hσ) (1 : Matrix (Fin p) (Fin p) ℝ)
      ⟨hβ0.le, hβ1.le⟩ =
      ENNReal.ofReal (β*(p : ℝ)^2*σ^2/(∫ z : E p, ‖z‖*min ‖z‖ b ∂stdGaussian (E p))) := by
  have ht : 0 < σ⁻¹*b := mul_pos (inv_pos.mpr hσ) hb
  have hh : (∫ x, max (‖(gaussianLocationScore θ σ hσ).toFun x‖/(σ⁻¹*b)-1) 0
      ∂gaussianLocationLaw θ σ) = 2*(p : ℝ)*(1-β)/β := by
    rw [gaussianLocation_score_threshold θ hσ, hroot]
  rw [spherical_unifiedEfficiencyConstant _ (gaussianLocationScore_isSpherical θ hσ)
    (gaussianLocationScore_secondMoment_pos θ hσ hp) hβ0 hβ1 ht hh,
    gaussianLocation_score_denominator θ hσ]
  congr 1
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The actual clipped statistic attains the Gaussian interior constant. -/
theorem gaussianLocation_clipped_optimal (θ : E p) {σ β b : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hβ0 : 0 < β) (hβ1 : β < 1) (hb : 0 < b)
    (hroot : (∫ z : E p, max (‖z‖/b-1) 0 ∂stdGaussian (E p)) = 2*(p : ℝ)*(1-β)/β) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation (gaussianLocationScore θ σ hσ)
        (clippedScoreStatistic (gaussianLocationScore θ σ hσ) (σ⁻¹*b)
          (mul_pos (inv_pos.mpr hσ) hb)) ⟨hβ0.le, hβ1.le⟩) =
      unifiedEfficiencyConstant (gaussianLocationScore θ σ hσ)
        (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  apply clippedScoreStatistic_unified_optimal _ (gaussianLocationScore_isSpherical θ hσ)
    (gaussianLocationScore_secondMoment_pos θ hσ hp) hβ0 hβ1
  rw [gaussianLocation_score_threshold θ hσ, hroot]

/-- Exact privacy endpoint, with its standard Gaussian first-radius moment. -/
theorem gaussianLocation_privateConstant (θ : E p) {σ : ℝ} (hσ : 0 < σ) (hp : 0 < p) :
    privateEfficiencyConstant (gaussianLocationScore θ σ hσ) (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (2*σ^2*(p : ℝ)^3/(∫ z : E p, ‖z‖ ∂stdGaussian (E p))^2) := by
  rw [spherical_privateEfficiencyConstant _ (gaussianLocationScore_isSpherical θ hσ)
    (gaussianLocationScore_secondMoment_pos θ hσ hp)]
  have he := gaussianLocationScore_radius_integral θ hσ id measurable_id
  simp only [id_eq] at he
  rw [he, integral_const_mul]
  congr 1
  simp [mul_pow, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Exact sampling endpoint pσ². -/
theorem gaussianLocation_samplingConstant (θ : E p) {σ : ℝ} (hσ : 0 < σ) (hp : 0 < p) :
    unifiedEfficiencyConstant (gaussianLocationScore θ σ hσ) (1 : Matrix (Fin p) (Fin p) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal ((p : ℝ)*σ^2) := by
  have hI := (gaussianLocationScore_isSpherical θ hσ).fisherMatrix_posDef
    (gaussianLocationScore_secondMoment_pos θ hσ hp)
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher _ Matrix.PosSemidef.one hI,
    gaussianLocationScore_fisher θ hσ hp, map_smul]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) =
      (1 : Matrix (Fin p) (Fin p) ℝ) := LinearMap.toMatrix_id _
  rw [hid, finiteInverseLoss_smul_information _ Matrix.PosDef.one (by positivity)]
  simp [finiteInverseLoss, inv_one, mul_comm]

/-- The spatial sign attains the privacy endpoint at every center and scale. -/
theorem gaussianLocation_direction_optimal (θ : E p) {σ : ℝ} (hσ : 0 < σ) (hp : 0 < p) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation (gaussianLocationScore θ σ hσ)
        (directionStatistic (gaussianLocationScore θ σ hσ))
        (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
      privateEfficiencyConstant (gaussianLocationScore θ σ hσ) (1 : Matrix (Fin p) (Fin p) ℝ) :=
  directionStatistic_private_optimal _ (gaussianLocationScore_isSpherical θ hσ)
    (gaussianLocationScore_secondMoment_pos θ hσ hp)

/-- Replacing the density presentation by the actual Gaussian law preserves
its full information-region constant. -/
theorem gaussianLocationDQM_unifiedConstant (θ : Set.univ (α := E p)) {σ : ℝ} (hσ : 0 < σ)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant ((gaussianLocationDQM p σ hσ).score θ) W hβ =
      unifiedEfficiencyConstant (gaussianLocationScore θ.val σ hσ) W hβ := by
  haveI : IsProbabilityMeasure ((gaussianLocationReference p).withDensity
      (fun x => (gaussianLocationDensity θ.val σ x : ENNReal))) := by
    rw [gaussianLocationDensity_law θ.val hσ]
    infer_instance
  have htransport {μ ν : Measure (E p)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Score μ p) (t : Score ν p) (hμ : μ = ν) (hf : s.toFun = t.toFun) :
      unifiedEfficiencyConstant s W hβ = unifiedEfficiencyConstant t W hβ := by
    subst ν
    have hst : s = t := by
      cases s
      cases t
      cases hf
      rfl
    rw [hst]
  exact htransport ((gaussianLocationDQM p σ hσ).score θ) (gaussianLocationScore θ.val σ hσ)
    (gaussianLocationDensity_law θ.val hσ) rfl

/-- Exact local minimax efficiency for the actual Gaussian observation family,
at every privacy share and under arbitrary PSD loss. -/
theorem gaussianLocation_local_minimax_tendsto (θ₀ : E p) {σ : ℝ} (hσ : 0 < σ)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ => gaussianLocationLaw θ σ) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (gaussianLocationScore θ₀ σ hσ) (operatorMatrix p W) hβ)) := by
  have hh := (gaussianLocationDQM p σ hσ).unifiedLocal_minimax_tendsto
    (⟨θ₀, Set.mem_univ _⟩ : Set.univ (α := E p))
    (gaussianLocationDQM_densityL1_contDiff hσ).contDiffOn W hW
    (gaussianLocationDQM_fisher_posDef _ hσ) R ρ hρ hR hbudget hradius hβ hshare
  rw [gaussianLocationDQM_unifiedConstant _ hσ] at hh
  have hlaw (θ : E p) : (gaussianLocationReference p).withDensity
      (fun x => ((gaussianLocationDQM p σ hσ).density θ x : ENNReal)) = gaussianLocationLaw θ σ :=
    gaussianLocationDensity_law θ hσ
  simpa only [hlaw] using hh

/-- The isotropic-loss constant is independent of the center in every regime. -/
theorem gaussianLocation_unifiedConstant_center (θ η : E p) {σ : ℝ} (hσ : 0 < σ)
    (hp : 0 < p) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant (gaussianLocationScore θ σ hσ) (1 : Matrix (Fin p) (Fin p) ℝ) hβ =
      unifiedEfficiencyConstant (gaussianLocationScore η σ hσ) (1 : Matrix (Fin p) (Fin p) ℝ) hβ := by
  by_cases h0 : β = 0
  · subst β
    rw [unifiedEfficiencyConstant_zero, unifiedEfficiencyConstant_zero,
      gaussianLocation_privateConstant θ hσ hp, gaussianLocation_privateConstant η hσ hp]
  by_cases h1 : β = 1
  · subst β
    rw [gaussianLocation_samplingConstant θ hσ hp, gaussianLocation_samplingConstant η hσ hp]
  have hb0 : 0 < β := lt_of_le_of_ne hβ.1 (Ne.symm h0)
  have hb1 : β < 1 := lt_of_le_of_ne hβ.2 h1
  obtain ⟨b, ⟨hb, hr⟩, _⟩ := gaussianLocation_unique_threshold hp hb0 hb1
  rw [gaussianLocation_unifiedConstant θ hσ hp hb0 hb1 hb hr,
    gaussianLocation_unifiedConstant η hσ hp hb0 hb1 hb hr]

/-- Absolute compact minimax efficiency for the actual Gaussian family,
with every model regularity and identifiability condition discharged. -/
theorem gaussianLocation_compact_minimax_tendsto {σ : ℝ} (hσ : 0 < σ)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hregular : K = closure (interior K))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ => gaussianLocationLaw θ σ) id n (ρ n)
        ((operatorMatrix p).symm W) K) atTop
      (𝓝 (⨆ θ : K, unifiedEfficiencyConstant (gaussianLocationScore θ.val σ hσ) W hβ)) := by
  have hlaw (θ : E p) : (gaussianLocationReference p).withDensity
      (fun x => ((gaussianLocationDQM p σ hσ).density θ x : ENNReal)) = gaussianLocationLaw θ σ :=
    gaussianLocationDensity_law θ hσ
  have hid : Set.InjOn (fun θ => (gaussianLocationReference p).withDensity
      (fun x => ((gaussianLocationDQM p σ hσ).density θ x : ENNReal))) K := by
    simpa only [hlaw] using (gaussianLocationLaw_injective (p := p) σ).injOn (s := K)
  have hh := (gaussianLocationDQM p σ hσ).compactMinimax_tendsto
    (gaussianLocationDQM_densityL1_contDiff hσ).contDiffOn hK hne (Set.subset_univ K) hregular
    hW hW0 hβ (fun θ _ => gaussianLocationDQM_fisher_posDef θ hσ) hid
    (gaussianLocationDQM_fisher_continuous hσ).continuousOn ρ hρ hb hshare
  have heq : (⨆ θ : {θ : Set.univ (α := E p) | θ.val ∈ K},
      unifiedEfficiencyConstant ((gaussianLocationDQM p σ hσ).score θ.val) W hβ) =
      ⨆ θ : K, unifiedEfficiencyConstant (gaussianLocationScore θ.val σ hσ) W hβ := by
    apply le_antisymm
    · apply iSup_le
      intro θ
      rw [gaussianLocationDQM_unifiedConstant θ.val hσ]
      exact le_iSup_of_le (⟨θ.val.val, θ.property⟩ : K) le_rfl
    · apply iSup_le
      intro θ
      apply le_iSup_of_le (⟨⟨θ.val, Set.mem_univ _⟩, θ.property⟩ : {θ : Set.univ (α := E p) | θ.val ∈ K})
      rw [gaussianLocationDQM_unifiedConstant _ hσ]
  rw [heq] at hh
  simpa only [hlaw] using hh

/-- For squared Euclidean loss the compact limit is the same exact constant
as at any prescribed center, including all privacy endpoints. -/
theorem gaussianLocation_compact_isotropic_tendsto (θ₀ : E p) {σ : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hregular : K = closure (interior K)) {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ => gaussianLocationLaw θ σ) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E p)) K) atTop
      (𝓝 (unifiedEfficiencyConstant (gaussianLocationScore θ₀ σ hσ) (1 : Matrix (Fin p) (Fin p) ℝ) hβ)) := by
  haveI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have hw : (1 : Matrix (Fin p) (Fin p) ℝ) ≠ 0 := one_ne_zero
  have hh := gaussianLocation_compact_minimax_tendsto hσ hK hne hregular
    Matrix.PosSemidef.one hw hβ ρ hρ hb hshare
  have hid : (operatorMatrix p).symm (1 : Matrix (Fin p) (Fin p) ℝ) = ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (LinearMap.toMatrix_id _).symm
  rw [hid] at hh
  haveI : Nonempty K := hne.to_subtype
  simpa only [gaussianLocation_unifiedConstant_center _ θ₀ hσ hp hβ, ciSup_const] using hh

/-- Compact relative minimax efficiency is one for the same actual Gaussian
model; all regularity and identification assumptions are proved internally. -/
theorem gaussianLocation_compact_relative_tendsto {σ : ℝ} (hσ : 0 < σ)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hregular : K = closure (interior K))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n => (gaussianLocationDQM p σ hσ).compactRelativeMinimaxRisk K W hβ ρ n)
      atTop (𝓝 1) := by
  have hlaw (θ : E p) : (gaussianLocationReference p).withDensity
      (fun x => ((gaussianLocationDQM p σ hσ).density θ x : ENNReal)) = gaussianLocationLaw θ σ :=
    gaussianLocationDensity_law θ hσ
  have hid : Set.InjOn (fun θ => (gaussianLocationReference p).withDensity
      (fun x => ((gaussianLocationDQM p σ hσ).density θ x : ENNReal))) K := by
    simpa only [hlaw] using (gaussianLocationLaw_injective (p := p) σ).injOn (s := K)
  exact (gaussianLocationDQM p σ hσ).compactRelativeMinimax_tendsto
    (gaussianLocationDQM_densityL1_contDiff hσ).contDiffOn hK hne (Set.subset_univ K) hregular
    hW hW0 hβ (fun θ _ => gaussianLocationDQM_fisher_posDef θ hσ) hid
    (gaussianLocationDQM_fisher_continuous hσ).continuousOn ρ hρ hb hshare

/-- Every positive diverging standardized clipping sequence attains the
Gaussian Fisher benchmark in the sampling information problem. The statistics
retain their actual all-input diameter constraint at every finite radius. -/
theorem gaussianLocation_clipped_sampling_tendsto (θ : E p) {σ : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto b atTop atTop) :
    Tendsto (fun n => extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation (gaussianLocationScore θ σ hσ)
        (clippedScoreStatistic (gaussianLocationScore θ σ hσ) (σ⁻¹*b n)
          (mul_pos (inv_pos.mpr hσ) (hb n)))
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1))) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)*σ^2))) := by
  have hh := clippedScoreStatistic_samplingLoss_tendsto (gaussianLocationScore θ σ hσ)
    (gaussianLocationScore_isSpherical θ hσ) (gaussianLocationScore_secondMoment_pos θ hσ hp)
    (fun n => σ⁻¹*b n) (fun n => mul_pos (inv_pos.mpr hσ) (hb n))
    (hlim.const_mul_atTop (inv_pos.mpr hσ))
  rw [gaussianLocationScore_secondMoment θ hσ] at hh
  have he : (p : ℝ)^2/(σ⁻¹^2*(p : ℝ)) = (p : ℝ)*σ^2 := by
    have hp' : (p : ℝ) ≠ 0 := by positivity
    field_simp
  rwa [he] at hh

/-- Controlled diverging Gaussian clipping attains the Fisher benchmark for
budget shares tending to the sampling endpoint. -/
theorem gaussianLocation_clipped_loss_tendsto (θ : E p) {σ : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto b atTop atTop) (β : ℕ → ℝ) (hβ : ∀ n, β n ∈ Set.Icc 0 1)
    (hshare : Tendsto β atTop (𝓝 1))
    (hnoise : Tendsto (fun n => (1-β n)*(b n)^2) atTop (𝓝 0)) :
    Tendsto (fun n => extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation (gaussianLocationScore θ σ hσ)
        (clippedScoreStatistic (gaussianLocationScore θ σ hσ) (σ⁻¹*b n)
          (mul_pos (inv_pos.mpr hσ) (hb n)))
        (hβ n))) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)*σ^2))) := by
  have hn : Tendsto (fun n => (1-β n)*(σ⁻¹*b n)^2) atTop (𝓝 0) := by
    convert hnoise.const_mul (σ⁻¹^2) using 1
    · funext n
      ring
    · simp
  have hh := clippedScoreStatistic_loss_tendsto (gaussianLocationScore θ σ hσ)
    (gaussianLocationScore_isSpherical θ hσ) (gaussianLocationScore_secondMoment_pos θ hσ hp)
    (fun n => σ⁻¹*b n) (fun n => mul_pos (inv_pos.mpr hσ) (hb n))
    (hlim.const_mul_atTop (inv_pos.mpr hσ)) β hβ hshare hn
  rw [gaussianLocationScore_secondMoment θ hσ] at hh
  have he : (p : ℝ)^2/(σ⁻¹^2*(p : ℝ)) = (p : ℝ)*σ^2 := by
    have hp' : (p : ℝ) ≠ 0 := by positivity
    field_simp
  rwa [he] at hh


/-- `eq:trans-gauss-clipping-threshold`: the root in the original λ scale. -/
theorem gaussianLocation_unique_lambda_threshold (hp : 0 < p) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃! b : ℝ, 0 < b ∧ (∫ z : E p, max (‖z‖/b-1) 0 ∂stdGaussian (E p)) =
      2*(p : ℝ)/lam := by
  apply existsUnique_radial_threshold_of_secondMoment
    (standardGaussianScore p).memLp.norm (Eventually.of_forall fun _ => norm_nonneg _)
  · change 0 < ∫ z : E p, ‖z‖^2 ∂stdGaussian (E p)
    rw [standardGaussian_norm_secondMoment]
    exact_mod_cast hp
  · positivity

/-- `eq:trans-gauss-location-constant`: λ/(1+λ) times the sampling-normalized
radial constant is the actual unified efficiency constant. -/
theorem gaussianLocation_lambdaConstant (θ : E p) {σ lam b : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hlam : 0 < lam) (hb : 0 < b)
    (hroot : (∫ z : E p, max (‖z‖/b-1) 0 ∂stdGaussian (E p)) = 2*(p : ℝ)/lam) :
    unifiedEfficiencyConstant (gaussianLocationScore θ σ hσ) (1 : Matrix (Fin p) (Fin p) ℝ)
      ⟨(div_pos hlam (by positivity)).le, (div_lt_one (by positivity : 0 < 1+lam)).mpr (by linarith) |>.le⟩ =
      ENNReal.ofReal ((lam/(1+lam))*((p : ℝ)^2*σ^2/
        (∫ z : E p, ‖z‖*min ‖z‖ b ∂stdGaussian (E p)))) := by
  have h0 : 0 < lam/(1+lam) := div_pos hlam (by positivity)
  have h1 : lam/(1+lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr : 2*(p : ℝ)*(1-lam/(1+lam))/(lam/(1+lam)) = 2*(p : ℝ)/lam := by
    field_simp
    ring
  have hh := gaussianLocation_unifiedConstant θ hσ hp h0 h1 hb (hroot.trans hr.symm)
  simpa only [mul_div_assoc, mul_assoc] using hh

/-- The unique Gaussian clipping roots shrink to zero in the privacy regime. -/
theorem gaussianLocation_threshold_tendsto_zero (hp : 0 < p)
    (lam b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto lam atTop (𝓝 0))
    (hroot : ∀ n, (∫ z : E p, max (‖z‖/b n-1) 0 ∂stdGaussian (E p)) = 2*(p : ℝ)/lam n) :
    Tendsto b atTop (𝓝 0) := by
  exact radial_threshold_tendsto_zero ((standardGaussianScore p).memLp.norm.integrable (by norm_num))
    (Eventually.of_forall fun _ => norm_nonneg _) (by positivity) lam b hlam hb hlim hroot

/-- `eq:trans-gauss-location-regime-limits`, privacy endpoint: the actual
root-defined λ C_n tends to the exact spatial-sign constant. -/
theorem gaussianLocation_lambdaConstant_tendsto_private {σ : ℝ}
    (hp : 0 < p) (lam b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto lam atTop (𝓝 0))
    (hroot : ∀ n, (∫ z : E p, max (‖z‖/b n-1) 0 ∂stdGaussian (E p)) = 2*(p : ℝ)/lam n) :
    Tendsto (fun n => lam n*((p : ℝ)^2*σ^2/
      (∫ z : E p, ‖z‖*min ‖z‖ (b n) ∂stdGaussian (E p)))) atTop
      (𝓝 (2*σ^2*(p : ℝ)^3/(∫ z : E p, ‖z‖ ∂stdGaussian (E p))^2)) := by
  have hm : 0 < ∫ z : E p, ‖z‖ ∂stdGaussian (E p) := by
    apply (standardGaussianScore p).norm_mean_pos_of_secondMoment
    change 0 < ∫ z : E p, ‖z‖^2 ∂stdGaussian (E p)
    rw [standardGaussian_norm_secondMoment]
    exact_mod_cast hp
  have hh := radial_threshold_ratio_tendsto
    ((standardGaussianScore p).memLp.norm.integrable (by norm_num))
    (Eventually.of_forall fun _ => norm_nonneg _) hm (by positivity : 0 < 2*(p : ℝ))
    lam b hlam hb hlim hroot
  simp only [standardGaussianScore, id_eq] at hh
  convert hh.const_mul ((p : ℝ)^2*σ^2) using 1
  · funext n
    ring
  · congr 1
    ring


/-- `eq:trans-gauss-location-regime-limits`, sampling endpoint: the root-defined
sampling-normalized constant tends to the Fisher benchmark. -/
theorem gaussianLocation_lambdaConstant_tendsto_sampling (θ : E p) {σ : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (lam b : ℕ → ℝ)
    (hlam : ∀ n, 0 < lam n) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto lam atTop atTop)
    (hroot : ∀ n, (∫ z : E p, max (‖z‖/b n-1) 0 ∂stdGaussian (E p)) = 2*(p : ℝ)/lam n) :
    Tendsto (fun n => (p : ℝ)^2*σ^2/
      (∫ z : E p, ‖z‖*min ‖z‖ (b n) ∂stdGaussian (E p))) atTop
      (𝓝 ((p : ℝ)*σ^2)) := by
  have hβ n : lam n/(1+lam n) ∈ Set.Icc (0 : ℝ) 1 := by
    have hn := hlam n
    exact ⟨(div_pos (hlam n) (by positivity)).le,
      ((div_lt_one (by positivity : 0 < 1+lam n)).mpr (by linarith)).le⟩
  have hshare : Tendsto (fun n => lam n/(1+lam n)) atTop (𝓝 1) := by
    have hi := tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hlim :
      Tendsto (fun n => 1+lam n) atTop atTop)
    have hh : Tendsto (fun n => 1-(1+lam n)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hi
    apply hh.congr
    intro n
    have hpos := hlam n
    have hn : 1+lam n ≠ 0 := ne_of_gt (by positivity)
    field_simp
    ring
  have hsub : Tendsto (fun n => (⟨lam n/(1+lam n), hβ n⟩ : Set.Icc (0 : ℝ) 1))
      atTop (𝓝 (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) := tendsto_subtype_rng.mpr hshare
  have hc := (unifiedEfficiencyConstant_continuousAt_sampling (gaussianLocationScore θ σ hσ)
    Matrix.PosSemidef.one ((gaussianLocationScore_isSpherical θ hσ).fisherMatrix_posDef
      (gaussianLocationScore_secondMoment_pos θ hσ hp))).tendsto.comp hsub
  rw [gaussianLocation_samplingConstant θ hσ hp] at hc
  have hr := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hc
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  have hh := hr.div hshare (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [] with n
  have hn := hlam n
  change (unifiedEfficiencyConstant (gaussianLocationScore θ σ hσ)
    (1 : Matrix (Fin p) (Fin p) ℝ) (hβ n)).toReal/(lam n/(1+lam n)) = _
  rw [gaussianLocation_lambdaConstant θ hσ hp (hlam n) (hb n) (hroot n)]
  have hM : 0 ≤ ∫ z : E p, ‖z‖*min ‖z‖ (b n) ∂stdGaussian (E p) :=
    integral_nonneg fun z => mul_nonneg (norm_nonneg z) (le_min (norm_nonneg z) (hb n).le)
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact mul_div_cancel_left₀ _ (ne_of_gt (div_pos (hlam n) (by positivity)))


/-- The optimal Gaussian clipping threshold diverges in the sampling regime. -/
theorem gaussianLocation_threshold_tendsto_atTop (hp : 0 < p)
    (lam b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto lam atTop atTop)
    (hroot : ∀ n, (∫ z : E p, max (‖z‖/b n-1) 0 ∂stdGaussian (E p)) = 2*(p : ℝ)/lam n) :
    Tendsto b atTop atTop := by
  have hc : Tendsto (fun n => 2*(p : ℝ)/lam n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hlim).const_mul (2*(p : ℝ))
  exact radial_threshold_tendsto_atTop
    ((standardGaussianScore p).memLp.norm.integrable (by norm_num))
    (standardGaussian_radialExcess_pos hp) (fun n => 2*(p : ℝ)/lam n) b
    (fun n => div_pos (by positivity) (hlam n)) hb hc hroot

/-- Optimal Gaussian thresholds grow slowly enough that b²/λ vanishes, so
residual privacy noise disappears at the sampling endpoint. -/
theorem gaussianLocation_threshold_sq_div_tendsto (hp : 0 < p)
    (lam b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto lam atTop atTop)
    (hroot : ∀ n, (∫ z : E p, max (‖z‖/b n-1) 0 ∂stdGaussian (E p)) = 2*(p : ℝ)/lam n) :
    Tendsto (fun n => (b n)^2/lam n) atTop (𝓝 0) := by
  have hh := radial_threshold_scaled_sq_tendsto (standardGaussianScore p).memLp.norm
    (Eventually.of_forall fun _ => norm_nonneg _) (fun n => 2*(p : ℝ)/lam n) b hb
    (gaussianLocation_threshold_tendsto_atTop hp lam b hlam hb hlim hroot) hroot
  have he := hh.div_const (2*(p : ℝ))
  rw [zero_div] at he
  apply he.congr
  intro n
  have hp' : (p : ℝ) ≠ 0 := by positivity
  field_simp


/-- Exact roots automatically satisfy the vanishing privacy-noise condition for
joint clipping and budget-share convergence. -/
theorem gaussianLocation_threshold_noise_tendsto (hp : 0 < p)
    (lam b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto lam atTop atTop)
    (hroot : ∀ n, (∫ z : E p, max (‖z‖/b n-1) 0 ∂stdGaussian (E p)) = 2*(p : ℝ)/lam n) :
    Tendsto (fun n => (1-lam n/(1+lam n))*(b n)^2) atTop (𝓝 0) := by
  have he n : (1-lam n/(1+lam n))*(b n)^2 = (b n)^2/(1+lam n) := by
    have hn := hlam n
    have hd : 1+lam n ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [he]
  apply squeeze_zero (fun n => div_nonneg (sq_nonneg _) (by have := hlam n; positivity))
    (fun n => div_le_div_of_nonneg_left (sq_nonneg _) (hlam n) (by linarith))
  exact gaussianLocation_threshold_sq_div_tendsto hp lam b hlam hb hlim hroot


/-- `eq:trans-scalar-gauss-constant`: the vector root is the familiar one-sided
normal-density and tail-probability equation in dimension one. -/
theorem gaussianLocation_scalar_threshold_iff {b lam : ℝ} (hb : 0 < b) :
    ((∫ z : E 1, max (‖z‖/b-1) 0 ∂stdGaussian (E 1)) = 2/lam) ↔
      gaussianPDFReal 0 1 b/b-(gaussianReal 0 1).real (Set.Ioi b) = 1/lam := by
  rw [standardGaussian_one_radius_integral (fun r => max (r/b-1) 0) (by fun_prop), standardNormal_abs_tail_excess hb]
  simp only [div_eq_mul_inv, one_mul]
  constructor <;> intro h <;> linarith

/-- The one-dimensional Gaussian denominator is exactly a normal interval probability. -/
theorem gaussianLocation_scalar_denominator {b : ℝ} (hb : 0 ≤ b) :
    (∫ z : E 1, ‖z‖*min ‖z‖ b ∂stdGaussian (E 1)) =
      (gaussianReal 0 1).real (Set.Icc (-b) b) := by
  rw [standardGaussian_one_radius_integral (fun r => r*min r b) (by fun_prop)]
  exact standardNormal_clipped_crossMoment hb

/-- Scalar Gaussian unified efficiency in density/probability form, using the
actual Gaussian score and the original one-root equation. -/
theorem gaussianLocation_scalar_unifiedConstant (θ : E 1) {σ β b : ℝ}
    (hσ : 0 < σ) (hβ0 : 0 < β) (hβ1 : β < 1) (hb : 0 < b)
    (hroot : gaussianPDFReal 0 1 b/b-(gaussianReal 0 1).real (Set.Ioi b) = (1-β)/β) :
    unifiedEfficiencyConstant (gaussianLocationScore θ σ hσ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ⟨hβ0.le, hβ1.le⟩ =
      ENNReal.ofReal (β*σ^2/(gaussianReal 0 1).real (Set.Icc (-b) b)) := by
  have hr : (∫ z : E 1, max (‖z‖/b-1) 0 ∂stdGaussian (E 1)) = 2*(1 : ℝ)*(1-β)/β := by
    rw [standardGaussian_one_radius_integral (fun r => max (r/b-1) 0) (by fun_prop), standardNormal_abs_tail_excess hb, hroot]
    ring
  rw [gaussianLocation_unifiedConstant θ hσ (by norm_num) hβ0 hβ1 hb (by simpa using hr),
    gaussianLocation_scalar_denominator hb.le]
  norm_num


/-- The scalar Gaussian privacy constant is πσ². -/
theorem gaussianLocation_scalar_privateConstant (θ : E 1) {σ : ℝ} (hσ : 0 < σ) :
    privateEfficiencyConstant (gaussianLocationScore θ σ hσ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (Real.pi*σ^2) := by
  have hr := standardGaussian_one_radius_integral id measurable_id
  simp only [id_eq] at hr
  rw [gaussianLocation_privateConstant θ hσ (by norm_num), hr, standardNormal_abs_mean_sq]
  congr 1
  norm_num
  field_simp


/-- Gamma-function form of the exact Gaussian privacy constant in every positive dimension. -/
theorem gaussianLocation_privateConstant_gamma (θ : E p) {σ : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) :
    privateEfficiencyConstant (gaussianLocationScore θ σ hσ) (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (σ^2*(p : ℝ)^3*
        (Real.Gamma ((p : ℝ)/2)/Real.Gamma (((p : ℝ)+1)/2))^2) := by
  rw [gaussianLocation_privateConstant θ hσ hp, standardGaussian_norm_mean hp]
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hG0 : Real.Gamma ((p : ℝ)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG1 : Real.Gamma (((p : ℝ)+1)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp


/-- In the sampling regime, any prescribed positive diverging clipping family
admits a slow index schedule whose actual private moment-inverse estimators
attain pσ² uniformly on the original shrinking affine windows. -/
theorem gaussianLocation_exists_clipped_sampling_risk (θ₀ : E p) {σ : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hblim : Tendsto b atTop atTop) (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 1)) :
    let M := gaussianLocationDQM p σ hσ
    let θb : Set.univ (α := E p) := ⟨θ₀, Set.mem_univ _⟩
    let Φ := fun k => clippedScoreStatistic (M.score θb) (σ⁻¹*b k)
      (mul_pos (inv_pos.mpr hσ) (hb k))
    ∃ (j : ℕ → ℕ) (F : ℕ → E p → E p) (hm : ∀ k, Measurable (F k)),
      Tendsto j atTop atTop ∧
      Tendsto (fun n => b (j n)) atTop atTop ∧
      (∀ k, M.IsStatisticMeanInverse θb (Φ k) (F k)) ∧
      (∀ n, IsZCDP ((gaussianEmpiricalMean (Φ (j n)) n (ρ n)).postprocess
        (F (j n)) (hm (j n))) (ρ n)) ∧
      (∀ n θ, quadraticRisk ((gaussianEmpiricalMean (Φ (j n)) n (ρ n)).postprocess
        (F (j n)) (hm (j n))) (iidLaw (gaussianLocationLaw θ σ) n)
        (ContinuousLinearMap.id ℝ (E p)) θ ≠ ⊤) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : E p, ‖u‖ ≤ (R n : ℝ) →
        let θ := θ₀+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
        |(quadraticRisk ((gaussianEmpiricalMean (Φ (j n)) n (ρ n)).postprocess
          (F (j n)) (hm (j n))) (iidLaw (gaussianLocationLaw θ σ) n)
          (ContinuousLinearMap.id ℝ (E p)) θ).toReal /
          commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-(p : ℝ)*σ^2| < ε := by
  let M := gaussianLocationDQM p σ hσ
  let θb : Set.univ (α := E p) := ⟨θ₀, Set.mem_univ _⟩
  let Φ := fun k => clippedScoreStatistic (M.score θb) (σ⁻¹*b k)
    (mul_pos (inv_pos.mpr hσ) (hb k))
  let scale := fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))
  let A := fun n => {θ : Set.univ (α := E p) | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = θ₀+scale n • u}
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hsecond : 0 < ∫ x, ‖(M.score θb).toFun x‖^2
      ∂(gaussianLocationReference p).withDensity (fun x => (M.density θ₀ x : ENNReal)) := by
    rw [gaussianLocationDQM_score_secondMoment θb hσ]
    positivity
  have hH k := clippedScoreStatistic_information_posDef (M.score θb)
    (gaussianLocationDQM_score_isSpherical θb hσ) hsecond
    (mul_pos (inv_pos.mpr hσ) (hb k)) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  have hdet k : (statisticScoreMatrix (M.score θb) (Φ k)).det ≠ 0 :=
    (unifiedMatrixInformation_posDef_inversion _ (statisticCovarianceMatrix_posSemidef _)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (hH k)).1
  have hloss := clippedScoreStatistic_samplingLoss_tendsto (M.score θb)
    (gaussianLocationDQM_score_isSpherical θb hσ) hsecond (fun k => σ⁻¹*b k)
    (fun k => mul_pos (inv_pos.mpr hσ) (hb k)) (hblim.const_mul_atTop (inv_pos.mpr hσ))
  rw [gaussianLocationDQM_score_secondMoment θb hσ] at hloss
  have hc : (p : ℝ)^2/(σ⁻¹^2*(p : ℝ)) = (p : ℝ)*σ^2 := by field_simp
  rw [hc] at hloss
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) =
      (1 : Matrix (Fin p) (Fin p) ℝ) := LinearMap.toMatrix_id _
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E p)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hC := M.statisticSequence_inverseRisk_tendsto θb Φ (ContinuousLinearMap.id ℝ (E p)) hW
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (by positivity : 0 ≤ (p : ℝ)*σ^2) hH
    (by simpa only [hid] using hloss)
  have he (n : ℕ) : ((n : ℝ)*Real.sqrt (ρ n))^2 = (n : ℝ)^2*ρ n := by
    rw [mul_pow, Real.sq_sqrt (hρ n).le]
  have hscale := commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hbudget
  have hA := affineParameterWindows_shrink θb (fun n => (R n : ℝ)) scale
    (fun n => Real.sqrt_nonneg _) hradius
  obtain ⟨j, F, hm, hj, hInv, hpriv, hfinite, hrisk⟩ :=
    M.exists_prescribedStatistic_diagonal_uniformRisk (gaussianLocationDQM_densityL1_contDiff hσ).contDiffOn
      θb Φ hdet (ContinuousLinearMap.id ℝ (E p)) hW 1 ((p : ℝ)*σ^2) hC A ρ hA
      (Eventually.of_forall hρ) (by simpa only [he] using hscale)
      (by simpa only [he, samplingShare_budget_eq _ (hρ _).le] using hshare)
  have hlaw θ : (gaussianLocationReference p).withDensity (fun x => (M.density θ x : ENNReal)) =
      gaussianLocationLaw θ σ := gaussianLocationDensity_law θ hσ
  refine ⟨j, F, hm, hj, (by simpa only [Function.comp_def] using hblim.comp hj),
    hInv, fun n => hpriv n (hρ n), ?_, ?_⟩
  · intro n θ
    simpa only [hlaw] using hfinite n ⟨θ, Set.mem_univ _⟩
  · intro ε hε
    filter_upwards [hrisk ε hε] with n hn
    intro u hu
    have hh := hn ⟨θ₀+scale n • u, Set.mem_univ _⟩ ⟨u, hu, rfl⟩
    simpa only [hlaw, he] using hh

end FormalDP
