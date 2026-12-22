import FormalDP.Statistics.Models.RadialLaplaceLocation
import FormalDP.Papers.PreciseEfficiency.Applications.FixedRadius
import FormalDP.Papers.PreciseEfficiency.Efficiency.Compact.Minimax
/-!
# Radial Laplace location efficiency

`eq:trans-radial-laplace-constant`: the exact full-share constant, both original
lambda normalizations, spatial-sign optimality and actual-model local/compact
minimax limits. Positive dimension and positive scale are retained throughout.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace FormalDP
variable {p : ℕ}
theorem radialLaplaceScore_fixedRadius (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    ∀ᵐ x ∂radialLaplaceLocationLaw b θ,
      ‖(radialLaplaceScore hp hb θ).toFun x‖^2 = (p : ℝ)*((p : ℝ)*b^2)⁻¹ := by
  filter_upwards [radialLaplaceScore_norm hp hb θ] with x hx
  rw [hx]
  have hp' : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  field_simp

theorem radialLaplace_unifiedConstant (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    letI := radialLaplaceLocationLaw_probability hp hb θ
    unifiedEfficiencyConstant (radialLaplaceScore hp hb θ) (1 : Matrix (Fin p) (Fin p) ℝ) hβ =
      ENNReal.ofReal ((p : ℝ)^2*b^2*(β+2*p*(1-β))) := by
  letI := radialLaplaceLocationLaw_probability hp hb θ
  rw [fixedRadius_unifiedEfficiencyConstant (radialLaplaceScore hp hb θ) hp (by positivity)
    (radialLaplaceScore_fixedRadius hp hb θ) (radialLaplaceScore_fisherInformation hp hb θ)
    (radialLaplaceScore_isSpherical hp hb θ).centralSymmetry hβ]
  congr 1
  simp only [div_inv_eq_mul]
  ring

theorem radialLaplace_constant_normalizations (hp : 0 < p) {b lam : ℝ}
    (hb : 0 < b) (hlam : 0 < lam) (θ : E p) :
    letI := radialLaplaceLocationLaw_probability hp hb θ
    let hβ : lam/(1+lam) ∈ Set.Icc 0 1 :=
      ⟨(div_pos hlam (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    let C := (unifiedEfficiencyConstant (radialLaplaceScore hp hb θ)
      (1 : Matrix (Fin p) (Fin p) ℝ) hβ).toReal
    C/(lam/(1+lam)) = (p : ℝ)^2*b^2*(1+2*p/lam) ∧
      (1+lam)*C = (p : ℝ)^2*b^2*(lam+2*p) := by
  dsimp only
  rw [radialLaplace_unifiedConstant hp hb θ]
  have hl : lam/(1+lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hnon : 0 ≤ (p : ℝ)^2*b^2*(lam/(1+lam)+2*p*(1-lam/(1+lam))) := by
    have hd : 0 ≤ 1-lam/(1+lam) := by linarith
    positivity
  rw [ENNReal.toReal_ofReal hnon]
  have hz := hlam.ne'
  have hd : 1+lam ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

theorem radialLaplaceDQM_unifiedConstant (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (θ : Set.univ (α := E p)) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    letI := radialLaplaceLocationLaw_probability hp hb θ.val
    unifiedEfficiencyConstant ((radialLaplaceDQM hp hb).score θ) W hβ =
      unifiedEfficiencyConstant (radialLaplaceScore hp hb θ.val) W hβ := by
  letI := radialLaplaceLocationLaw_probability hp hb θ.val
  have htransport {μ ν : Measure (E p)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Score μ p) (t : Score ν p) (hμ : μ = ν) (hf : s.toFun = t.toFun) :
      unifiedEfficiencyConstant s W hβ = unifiedEfficiencyConstant t W hβ := by
    subst ν
    have he : s = t := by cases s; cases t; cases hf; rfl
    rw [he]
  exact htransport ((radialLaplaceDQM hp hb).score θ) (radialLaplaceScore hp hb θ.val) (radialLaplaceDQM_law hp hb θ) (radialLaplaceDQM_score hp hb θ)
theorem radialLaplaceDQM_constant (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (θ : Set.univ (α := E p)) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant ((radialLaplaceDQM hp hb).score θ) 1 hβ =
      ENNReal.ofReal ((p : ℝ)^2*b^2*(β+2*p*(1-β))) := by
  letI := radialLaplaceLocationLaw_probability hp hb θ.val
  rw [radialLaplaceDQM_unifiedConstant hp hb θ, radialLaplace_unifiedConstant hp hb θ.val]

theorem radialLaplace_local_minimax_tendsto (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ₀ : E p)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (radialLaplaceLocationLaw b) id n (ρ n) (ContinuousLinearMap.id ℝ (E p))
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)^2*b^2*(β+2*p*(1-β))))) := by
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  have hw : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E p)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hh := (radialLaplaceDQM hp hb).unifiedLocal_minimax_tendsto ⟨θ₀, Set.mem_univ _⟩
    (radialLaplaceDQM_densityL1_contDiff hp hb).contDiffOn _ hw
    (radialLaplaceDQM_fisher_posDef hp hb _) R ρ hρ hR hbudget hradius hβ hshare
  rw [hid, radialLaplaceDQM_constant hp hb] at hh
  have hlaw (θ : E p) : volume.withDensity
      (fun x => ((radialLaplaceDQM hp hb).density θ x : ℝ≥0∞)) = radialLaplaceLocationLaw b θ :=
    radialLaplaceDensity_law hp hb θ
  simpa only [hlaw] using hh

theorem radialLaplace_compact_minimax_tendsto (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hregular : K = closure (interior K))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (radialLaplaceLocationLaw b) id n (ρ n) (ContinuousLinearMap.id ℝ (E p)) K) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)^2*b^2*(β+2*p*(1-β))))) := by
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have hh := (radialLaplaceDQM hp hb).compactMinimax_tendsto
    (radialLaplaceDQM_densityL1_contDiff hp hb).contDiffOn hK hne (Set.subset_univ K) hregular
    (W := 1) Matrix.PosSemidef.one one_ne_zero hβ (fun θ _ => radialLaplaceDQM_fisher_posDef hp hb θ)
    ((radialLaplaceDQM_injOn hp hb).mono (Set.subset_univ K))
    (radialLaplaceDQM_fisher_continuous hp hb).continuousOn ρ hρ hbudget hshare
  have hid : (operatorMatrix p).symm (1 : Matrix (Fin p) (Fin p) ℝ) = ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (LinearMap.toMatrix_id _).symm
  have hlaw (θ : E p) : volume.withDensity
      (fun x => ((radialLaplaceDQM hp hb).density θ x : ℝ≥0∞)) = radialLaplaceLocationLaw b θ :=
    radialLaplaceDensity_law hp hb θ
  obtain ⟨θ,hθ⟩ := hne
  letI : Nonempty {θ : Set.univ (α := E p) | θ.val ∈ K} := ⟨⟨⟨θ,Set.mem_univ _⟩,hθ⟩⟩
  simpa only [hid, hlaw, radialLaplaceDQM_constant hp hb, ciSup_const] using hh

theorem radialLaplace_compact_relative_tendsto (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hregular : K = closure (interior K))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n => (radialLaplaceDQM hp hb).compactRelativeMinimaxRisk K W hβ ρ n) atTop (𝓝 1) :=
  (radialLaplaceDQM hp hb).compactRelativeMinimax_tendsto
    (radialLaplaceDQM_densityL1_contDiff hp hb).contDiffOn hK hne (Set.subset_univ K) hregular
    hW hW0 hβ (fun θ _ => radialLaplaceDQM_fisher_posDef hp hb θ)
    ((radialLaplaceDQM_injOn hp hb).mono (Set.subset_univ K))
    (radialLaplaceDQM_fisher_continuous hp hb).continuousOn ρ hρ hbudget hshare
/-- The spatial sign is defined on every input, with value zero at the location. -/
def radialLaplaceSpatialSign (θ : E p) : UnitDiameterStatistic (E p) (E p) where
  toFun x := (1/2 : ℝ) • unitDirection (x-θ)
  measurable_toFun := (unitDirection_measurable.comp (measurable_id.sub measurable_const)).const_smul (1/2 : ℝ)
  diameter_le x y := by
    have hn (z : E p) : ‖(1/2 : ℝ) • unitDirection (z-θ)‖ ≤ 1/2 := by
      simpa [norm_smul] using mul_le_mul_of_nonneg_left (unitDirection_norm_le (z-θ)) (by norm_num : (0:ℝ) ≤ 1/2)
    exact (norm_sub_le _ _).trans (by linarith [hn x, hn y])

theorem radialLaplaceSpatialSign_fixedRadius_ae (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    letI := radialLaplaceLocationLaw_probability hp hb θ
    (fixedRadiusStatistic (radialLaplaceScore hp hb θ) hp ((p : ℝ)*b^2)⁻¹ (by positivity)).toFun =ᵐ[radialLaplaceLocationLaw b θ]
      (radialLaplaceSpatialSign θ).toFun := by
  letI := radialLaplaceLocationLaw_probability hp hb θ
  have he := fixedRadiusStatistic_ae_eq (radialLaplaceScore hp hb θ) hp (by positivity)
    (radialLaplaceScore_fixedRadius hp hb θ)
  have hp' : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have hsq : (p : ℝ)*((p : ℝ)*b^2)⁻¹ = (b⁻¹)^2 := by field_simp
  have hr : Real.sqrt ((p : ℝ)*((p : ℝ)*b^2)⁻¹) = b⁻¹ := by rw [hsq, Real.sqrt_sq (by positivity)]
  filter_upwards [he] with x hx
  rw [hx, hr]
  change (2*b⁻¹)⁻¹ • (b⁻¹ • unitDirection (x-θ)) = (1/2 : ℝ) • unitDirection (x-θ)
  rw [smul_smul]
  congr 1
  field_simp

theorem radialLaplaceSpatialSign_optimal (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    letI := radialLaplaceLocationLaw_probability hp hb θ
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation (radialLaplaceScore hp hb θ) (radialLaplaceSpatialSign θ) hβ) =
      unifiedEfficiencyConstant (radialLaplaceScore hp hb θ) 1 hβ := by
  letI := radialLaplaceLocationLaw_probability hp hb θ
  rw [← unifiedStatisticInformation_congr_ae _ _ _ (radialLaplaceSpatialSign_fixedRadius_ae hp hb θ) hβ]
  exact fixedRadiusStatistic_unified_optimal (radialLaplaceScore hp hb θ) hp (by positivity)
    (radialLaplaceScore_fixedRadius hp hb θ) (radialLaplaceScore_fisherInformation hp hb θ)
    (radialLaplaceScore_isSpherical hp hb θ).centralSymmetry hβ

theorem radialLaplaceSpatialSign_information (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    letI := radialLaplaceLocationLaw_probability hp hb θ
    unifiedStatisticInformation (radialLaplaceScore hp hb θ) (radialLaplaceSpatialSign θ) hβ =
      (((p : ℝ)*b^2)⁻¹/(β+2*(1-β)*p)) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  letI := radialLaplaceLocationLaw_probability hp hb θ
  rw [← unifiedStatisticInformation_congr_ae _ _ _ (radialLaplaceSpatialSign_fixedRadius_ae hp hb θ) hβ]
  exact fixedRadiusStatistic_unifiedInformation (radialLaplaceScore hp hb θ) hp (by positivity)
    (radialLaplaceScore_fixedRadius hp hb θ) (radialLaplaceScore_fisherInformation hp hb θ) hβ

theorem radialLaplaceSpatialSign_DQM_information (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (θ : Set.univ (α := E p)) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedStatisticInformation ((radialLaplaceDQM hp hb).score θ) (radialLaplaceSpatialSign θ.val) hβ =
      (((p : ℝ)*b^2)⁻¹/(β+2*(1-β)*p)) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  letI := radialLaplaceLocationLaw_probability hp hb θ.val
  have htransport {μ ν : Measure (E p)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Score μ p) (t : Score ν p) (hμ : μ = ν) (hf : s.toFun = t.toFun) :
      unifiedStatisticInformation s (radialLaplaceSpatialSign θ.val) hβ =
        unifiedStatisticInformation t (radialLaplaceSpatialSign θ.val) hβ := by
    subst ν
    have he : s = t := by cases s; cases t; cases hf; rfl
    rw [he]
  rw [htransport ((radialLaplaceDQM hp hb).score θ) (radialLaplaceScore hp hb θ.val)
    (radialLaplaceDQM_law hp hb θ) (radialLaplaceDQM_score hp hb θ)]
  exact radialLaplaceSpatialSign_information hp hb θ.val hβ

theorem radialLaplaceSpatialSign_DQM_loss (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (θ : Set.univ (α := E p)) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation ((radialLaplaceDQM hp hb).score θ) (radialLaplaceSpatialSign θ.val) hβ) =
      ENNReal.ofReal ((p : ℝ)^2*b^2*(β+2*p*(1-β))) := by
  letI := radialLaplaceLocationLaw_probability hp hb θ.val
  rw [radialLaplaceSpatialSign_DQM_information hp hb θ,
    ← radialLaplaceSpatialSign_information hp hb θ.val hβ,
    radialLaplaceSpatialSign_optimal hp hb θ.val hβ, radialLaplace_unifiedConstant hp hb θ.val hβ]

/-- One spatial-sign statistic and one mean inverse attain every privacy share
on arbitrary shrinking parameter sets, with actual finite risks and privacy. -/
theorem radialLaplace_exists_spatialSign_uniformRisk (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ₀ : E p) :
    ∃ (F : E p → E p) (hm : Measurable F),
      (radialLaplaceDQM hp hb).IsStatisticMeanInverse ⟨θ₀, Set.mem_univ _⟩ (radialLaplaceSpatialSign θ₀) F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean (radialLaplaceSpatialSign θ₀) n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (t : Set.univ (α := E p)), quadraticRisk
        ((gaussianEmpiricalMean (radialLaplaceSpatialSign θ₀) n ρ).postprocess F hm)
        (iidLaw (radialLaplaceLocationLaw b t.val) n) (ContinuousLinearMap.id ℝ (E p)) t.val ≠ ⊤) ∧
      ∀ (β : ℝ) (_ : β ∈ Set.Icc (0 : ℝ) 1) (A : ℕ → Set (Set.univ (α := E p))) (ρ : ℕ → ℝ),
        (∀ V ∈ 𝓝 (⟨θ₀, Set.mem_univ _⟩ : Set.univ (α := E p)), ∀ᶠ n in atTop, ∀ t ∈ A n, t ∈ V) →
        (∀ᶠ n in atTop, 0 < ρ n) →
        Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => samplingShare (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 β) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A n,
          |(quadraticRisk ((gaussianEmpiricalMean (radialLaplaceSpatialSign θ₀) n (ρ n)).postprocess F hm)
            (iidLaw (radialLaplaceLocationLaw b t.val) n) (ContinuousLinearMap.id ℝ (E p)) t.val).toReal /
            commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)-(p : ℝ)^2*b^2*(β+2*p*(1-β))| < ε := by
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  have hw : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E p)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hC (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (p : ℝ)^2*b^2*(β+2*p*(1-β)) := by
    have h0 := hβ.1
    have h1 : 0 ≤ 1-β := sub_nonneg.mpr hβ.2
    positivity
  have hH (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
      (unifiedStatisticInformation ((radialLaplaceDQM hp hb).score ⟨θ₀,Set.mem_univ _⟩)
        (radialLaplaceSpatialSign θ₀) hβ).PosDef := by
    rw [radialLaplaceSpatialSign_DQM_information hp hb ⟨θ₀,Set.mem_univ _⟩ hβ]
    exact Matrix.PosDef.one.smul (div_pos (by positivity) (fixedRadius_unified_denominator_pos hp hβ))
  have hL (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
      extendedInverseLoss (operatorMatrix p (ContinuousLinearMap.id ℝ (E p)))
        (unifiedStatisticInformation ((radialLaplaceDQM hp hb).score ⟨θ₀,Set.mem_univ _⟩)
          (radialLaplaceSpatialSign θ₀) hβ) = ENNReal.ofReal ((p : ℝ)^2*b^2*(β+2*p*(1-β))) := by
    rw [hid]
    exact radialLaplaceSpatialSign_DQM_loss hp hb ⟨θ₀,Set.mem_univ _⟩ hβ
  have hh := (radialLaplaceDQM hp hb).exists_fixedStatistic_allShares_uniformRisk
    (radialLaplaceDQM_densityL1_contDiff hp hb).contDiffOn ⟨θ₀,Set.mem_univ _⟩
    (radialLaplaceSpatialSign θ₀) _ hw _ hC hH hL
  have hlaw (t : E p) : volume.withDensity (fun x => ((radialLaplaceDQM hp hb).density t x : ℝ≥0∞)) =
      radialLaplaceLocationLaw b t := radialLaplaceDensity_law hp hb t
  simpa only [hlaw] using hh
end FormalDP
