import FormalDP.Statistics.Models.LaplaceLocation
import FormalDP.Papers.PreciseEfficiency.Reductions.Binary
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local
import FormalDP.Papers.PreciseEfficiency.Efficiency.Compact.Minimax

/-! # Laplace location efficiency
`eq:trans-laplace-constant`: the exact constant and the same threshold indicator
are valid at all sampling shares, with actual-model local minimax efficiency.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace FormalDP

/-- The all-input threshold statistic in the original real observation space. -/
def laplaceLocationIndicator (θ : ℝ) : UnitDiameterStatistic ℝ (E 1) :=
  binaryIndicator (laplaceUpperIndicator θ) (laplaceUpperIndicator_measurable θ)

/-- Exact unified constant and simultaneous optimality, including both endpoints. -/
theorem laplaceLocation_constant_and_optimal (θ : ℝ) {b : ℝ} (hb : 0 < b)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant (laplaceLocationScore θ b hb) (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ =
      ENNReal.ofReal (b^2*(2-β)) ∧
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation (laplaceLocationScore θ b hb) (laplaceLocationIndicator θ) hβ) =
      unifiedEfficiencyConstant (laplaceLocationScore θ b hb) (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ := by
  have ha : (1/2 : ℝ)*(1-1/2)*(b⁻¹- -b⁻¹) ≠ 0 := by
    have hi := inv_pos.mpr hb
    apply ne_of_gt
    nlinarith
  have hh := binaryScore_constant (laplaceLocationScore θ b hb) (laplaceUpperIndicator θ)
    (laplaceUpperIndicator_measurable θ) (⟨1/2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)
    (-b⁻¹) b⁻¹ 1 (laplaceUpperIndicator_probability θ hb)
    (Eventually.of_forall (laplaceLocationScore_apply θ b hb)) ha hβ
  simp only [one_pow, one_smul, one_mul] at hh
  have he : (β*(1/2)*(1-1/2)+(1-β)/2)/((1/2)*(1-1/2)*(b⁻¹- -b⁻¹))^2 = b^2*(2-β) := by
    have hz := hb.ne'
    field_simp
    ring
  rw [he] at hh
  exact hh

theorem laplaceLocation_unifiedConstant (θ : ℝ) {b : ℝ} (hb : 0 < b)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant (laplaceLocationScore θ b hb) (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ =
      ENNReal.ofReal (b^2*(2-β)) := (laplaceLocation_constant_and_optimal θ hb hβ).1

/-- Both original normalizations retain the same exact transition constant. -/
theorem laplaceLocation_constant_normalizations (θ : ℝ) {b lam : ℝ}
    (hb : 0 < b) (hlam : 0 < lam) :
    let hβ : lam/(1+lam) ∈ Set.Icc 0 1 :=
      ⟨(div_pos hlam (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    let C := (unifiedEfficiencyConstant (laplaceLocationScore θ b hb)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ).toReal
    C/(lam/(1+lam)) = b^2*(1+2/lam) ∧ (1+lam)*C = b^2*(lam+2) := by
  dsimp only
  rw [laplaceLocation_unifiedConstant]
  have hl : lam/(1+lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg b) (by linarith))]
  have hz := hlam.ne'
  have hd : 1+lam ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

/-- Transport the variational constant without changing the observation law or score. -/
theorem laplaceLocationDQM_unifiedConstant (θ : Set.univ (α := E 1))
    {b : ℝ} (hb : 0 < b) (W : Matrix (Fin 1) (Fin 1) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant ((laplaceLocationDQM b hb).score θ) W hβ =
      unifiedEfficiencyConstant (laplaceLocationScore (θ.val 0) b hb) W hβ := by
  have htransport {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Score μ 1) (t : Score ν 1) (hμ : μ = ν) (hf : s.toFun = t.toFun) :
      unifiedEfficiencyConstant s W hβ = unifiedEfficiencyConstant t W hβ := by
    subst ν
    have he : s = t := by
      cases s
      cases t
      cases hf
      rfl
    rw [he]
  exact htransport _ _ (laplaceLocationDQM_law θ hb) (laplaceLocationDQM_score θ hb)

/-- All-regime local minimax equality on the original affine windows. -/
theorem laplaceLocation_local_minimax_tendsto (θ₀ : E 1) {b : ℝ} (hb : 0 < b)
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
      privateMinimaxRisk (fun θ : E 1 => laplaceLocationLaw (θ 0) b) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (laplaceLocationScore (θ₀ 0) b hb)
        (operatorMatrix 1 W) hβ)) := by
  have hh := (laplaceLocationDQM b hb).unifiedLocal_minimax_tendsto ⟨θ₀, Set.mem_univ _⟩
    (laplaceLocationDQM_densityL1_contDiff hb).contDiffOn W hW
    (laplaceLocationDQM_fisher_posDef _ hb) R ρ hρ hR hbudget hradius hβ hshare
  rw [laplaceLocationDQM_unifiedConstant] at hh
  have hlaw (θ : E 1) : volume.withDensity
      (fun x => ((laplaceLocationDQM b hb).density θ x : ℝ≥0∞)) =
        laplaceLocationLaw (θ 0) b := laplaceLocationDensity_law _ hb
  simpa only [hlaw] using hh

/-- Squared-error local risk has the explicit constant b²(2−β), including endpoints. -/
theorem laplaceLocation_local_squaredRisk_tendsto (θ₀ : E 1) {b : ℝ} (hb : 0 < b)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => laplaceLocationLaw (θ 0) b) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (ENNReal.ofReal (b^2*(2-β)))) := by
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    constructor
    · simp only [ContinuousLinearMap.adjoint_id]
    · intro x
      exact real_inner_self_nonneg
  have hh := laplaceLocation_local_minimax_tendsto θ₀ hb _ hW R ρ hρ hR hbudget hradius hβ hshare
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
  simpa only [hid, laplaceLocation_unifiedConstant] using hh

/-- Absolute compact efficiency for the actual location family and any nonzero PSD loss. -/
theorem laplaceLocation_compact_minimax_tendsto {b : ℝ} (hb : 0 < b)
    {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    (hregular : K = closure (interior K))
    {W : Matrix (Fin 1) (Fin 1) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => laplaceLocationLaw (θ 0) b) id n (ρ n)
        ((operatorMatrix 1).symm W) K) atTop
      (𝓝 (⨆ θ : K, unifiedEfficiencyConstant (laplaceLocationScore (θ.val 0) b hb) W hβ)) := by
  have hh := (laplaceLocationDQM b hb).compactMinimax_tendsto
    (laplaceLocationDQM_densityL1_contDiff hb).contDiffOn hK hne (Set.subset_univ K) hregular
    hW hW0 hβ (fun θ _ => laplaceLocationDQM_fisher_posDef θ hb)
    ((laplaceLocationDQM_injOn hb).mono (Set.subset_univ K))
    (laplaceLocationDQM_fisher_continuous hb).continuousOn ρ hρ hbudget hshare
  have heq : (⨆ θ : {θ : Set.univ (α := E 1) | θ.val ∈ K},
      unifiedEfficiencyConstant ((laplaceLocationDQM b hb).score θ.val) W hβ) =
      ⨆ θ : K, unifiedEfficiencyConstant (laplaceLocationScore (θ.val 0) b hb) W hβ := by
    apply le_antisymm
    · apply iSup_le
      intro θ
      rw [laplaceLocationDQM_unifiedConstant θ.val hb]
      exact le_iSup_of_le (⟨θ.val.val, θ.property⟩ : K) le_rfl
    · apply iSup_le
      intro θ
      apply le_iSup_of_le (⟨⟨θ.val, Set.mem_univ _⟩, θ.property⟩ :
        {θ : Set.univ (α := E 1) | θ.val ∈ K})
      rw [laplaceLocationDQM_unifiedConstant _ hb]
  rw [heq] at hh
  have hlaw (θ : E 1) : volume.withDensity
      (fun x => ((laplaceLocationDQM b hb).density θ x : ℝ≥0∞)) =
        laplaceLocationLaw (θ 0) b := laplaceLocationDensity_law _ hb
  simpa only [hlaw] using hh

/-- Squared-loss compact efficiency has the same explicit constant at every location. -/
theorem laplaceLocation_compact_squaredRisk_tendsto {b : ℝ} (hb : 0 < b)
    {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    (hregular : K = closure (interior K)) {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => laplaceLocationLaw (θ 0) b) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1)) K) atTop
      (𝓝 (ENNReal.ofReal (b^2*(2-β)))) := by
  have hh := laplaceLocation_compact_minimax_tendsto hb hK hne hregular
    Matrix.PosSemidef.one (one_ne_zero : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0) hβ ρ hρ hbudget hshare
  have hid : (operatorMatrix 1).symm (1 : Matrix (Fin 1) (Fin 1) ℝ) = ContinuousLinearMap.id ℝ (E 1) := by
    apply (operatorMatrix 1).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (LinearMap.toMatrix_id _).symm
  rw [hid] at hh
  haveI : Nonempty K := hne.to_subtype
  simpa only [laplaceLocation_unifiedConstant, ciSup_const] using hh

/-- Relative compact minimax efficiency is one for the same actual DQM model. -/
theorem laplaceLocation_compact_relative_tendsto {b : ℝ} (hb : 0 < b)
    {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    (hregular : K = closure (interior K))
    {W : Matrix (Fin 1) (Fin 1) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n => (laplaceLocationDQM b hb).compactRelativeMinimaxRisk K W hβ ρ n)
      atTop (𝓝 1) :=
  (laplaceLocationDQM b hb).compactRelativeMinimax_tendsto
    (laplaceLocationDQM_densityL1_contDiff hb).contDiffOn hK hne (Set.subset_univ K) hregular
    hW hW0 hβ (fun θ _ => laplaceLocationDQM_fisher_posDef θ hb)
    ((laplaceLocationDQM_injOn hb).mono (Set.subset_univ K))
    (laplaceLocationDQM_fisher_continuous hb).continuousOn ρ hρ hbudget hshare

/-- The prescribed threshold retains the nonzero mean derivative in the DQM model. -/
theorem laplaceLocationIndicator_DQM_scoreMatrix (θ : Set.univ (α := E 1))
    {b : ℝ} (hb : 0 < b) :
    statisticScoreMatrix ((laplaceLocationDQM b hb).score θ) (laplaceLocationIndicator (θ.val 0)) =
      (1/(2*b)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply binaryIndicator_scoreMatrix _ _ _ (⟨1/2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)
  · apply binaryObservation_law _ (laplaceUpperIndicator_measurable _)
    rw [laplaceLocationDQM_law θ hb]
    exact laplaceUpperIndicator_probability _ hb
  · exact Eventually.of_forall fun x => by
      change (laplaceLocationScore (θ.val 0) b hb).toFun x 0 = _
      rw [laplaceLocationScore_apply]
      split <;> dsimp <;> ring

theorem laplaceLocationIndicator_DQM_covariance (θ : Set.univ (α := E 1))
    {b : ℝ} (hb : 0 < b) :
    statisticCovarianceMatrix (laplaceLocationIndicator (θ.val 0))
      (volume.withDensity (fun x => ((laplaceLocationDQM b hb).density θ.val x : ℝ≥0∞))) =
      (1/4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hlaw : (volume.withDensity (fun x => ((laplaceLocationDQM b hb).density θ.val x : ℝ≥0∞)))
      {x | laplaceUpperIndicator (θ.val 0) x = true} = ENNReal.ofReal (1/2 : ℝ) := by
    rw [laplaceLocationDQM_law θ hb]
    exact laplaceUpperIndicator_probability _ hb
  have hh := binaryIndicator_covariance (laplaceUpperIndicator (θ.val 0))
    (laplaceUpperIndicator_measurable _) (⟨1/2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)
    (binaryObservation_law _ (laplaceUpperIndicator_measurable _)
      (⟨1/2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1) hlaw)
  convert! hh using 1; norm_num

/-- The same fixed indicator has the exact inverse-map risk constant for every share. -/
theorem laplaceLocationIndicator_DQM_inverseRisk (θ : Set.univ (α := E 1))
    {b : ℝ} (hb : 0 < b) (β : ℝ) :
    Matrix.trace ((statisticScoreMatrix ((laplaceLocationDQM b hb).score θ)
      (laplaceLocationIndicator (θ.val 0)))⁻¹ *
      mixedCovariance (statisticCovarianceMatrix (laplaceLocationIndicator (θ.val 0))
        (volume.withDensity (fun x => ((laplaceLocationDQM b hb).density θ.val x : ℝ≥0∞)))) β *
      ((statisticScoreMatrix ((laplaceLocationDQM b hb).score θ)
        (laplaceLocationIndicator (θ.val 0)))⁻¹).conjTranspose) = b^2*(2-β) := by
  rw [laplaceLocationIndicator_DQM_scoreMatrix θ hb, laplaceLocationIndicator_DQM_covariance θ hb]
  simp [Matrix.inv_subsingleton, Matrix.trace, Matrix.mul_apply, mixedCovariance]
  ring

/-- One prescribed indicator and one mean inverse, chosen before the privacy regime,
attain the exact risk uniformly on every admissible original affine window. -/
theorem laplaceLocation_exists_indicator_uniformRisk (θ₀ : E 1) {b : ℝ} (hb : 0 < b) :
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      (laplaceLocationDQM b hb).IsStatisticMeanInverse ⟨θ₀, Set.mem_univ _⟩
        (laplaceLocationIndicator (θ₀ 0)) F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP
        ((gaussianEmpiricalMean (laplaceLocationIndicator (θ₀ 0)) n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk
        ((gaussianEmpiricalMean (laplaceLocationIndicator (θ₀ 0)) n ρ).postprocess F hm)
        (iidLaw (laplaceLocationLaw (θ 0) b) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
            let θ := θ₀+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
            |(quadraticRisk
              ((gaussianEmpiricalMean (laplaceLocationIndicator (θ₀ 0)) n (ρ n)).postprocess F hm)
              (iidLaw (laplaceLocationLaw (θ 0) b) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
              commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-b^2*(2-β)| < ε := by
  let M := laplaceLocationDQM b hb
  let θb : Set.univ (α := E 1) := ⟨θ₀, Set.mem_univ _⟩
  let Φ := laplaceLocationIndicator (θ₀ 0)
  have hdet : (statisticScoreMatrix (M.score θb) Φ).det ≠ 0 := by
    rw [laplaceLocationIndicator_DQM_scoreMatrix θb hb]
    simp only [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
    positivity
  obtain ⟨F, L, B, hproj, hF, hm, hleft, hd, hB, hp⟩ := M.exists_private_momentInverse
    (laplaceLocationDQM_densityL1_contDiff hb).contDiffOn θb Φ hdet
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hlaw (θ : E 1) : volume.withDensity
      (fun x => (M.density θ x : ℝ≥0∞)) = laplaceLocationLaw (θ 0) b :=
    laplaceLocationDensity_law _ hb
  refine ⟨F, hm, ⟨L, B, hF, hleft, hd, hproj⟩, ?_, ?_, ?_⟩
  · intro n ρ hρ
    exact (hp n ρ hρ).choose_spec
  · intro n ρ θ
    exact gaussianEstimator_quadraticRisk_ne_top Φ n ρ hF hm _ hW θ
  · intro R ρ hρ hbudget hradius β _ hshare ε hε
    let scale := fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))
    let A := fun n => {θ : Set.univ (α := E 1) | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = θ₀+scale n • u}
    have he (n : ℕ) : ((n : ℝ)*Real.sqrt (ρ n))^2 = (n : ℝ)^2*ρ n := by
      rw [mul_pow, Real.sq_sqrt (hρ n).le]
    have hs := commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hbudget
    have hA := affineParameterWindows_shrink θb (fun n => (R n : ℝ)) scale
      (fun n => Real.sqrt_nonneg _) hradius
    have hh := M.momentInverse_quadraticRisk_uniform Φ B θb hF hm hleft hd _ hW A ρ β hA
      (Eventually.of_forall hρ) (by simpa only [he] using hs)
      (by simpa only [he, samplingShare_budget_eq _ (hρ _).le] using hshare) ε hε
    rw [hid, Matrix.one_mul, hB, laplaceLocationIndicator_DQM_inverseRisk θb hb β] at hh
    filter_upwards [hh] with n hn
    intro u hu
    have ht := hn ⟨θ₀+scale n • u, Set.mem_univ _⟩ ⟨u, hu, rfl⟩
    simpa only [hlaw, he] using ht

/-! ## Exact one-dimensional table interface -/

/-- The exact half-sign statistic printed in `tab:1d-examples`, zero at the cusp. -/
def laplaceLocationHalfSign (θ : ℝ) : UnitDiameterStatistic ℝ (E 1) where
  toFun x := halfSign (x-θ) • EuclideanSpace.basisFun (Fin 1) ℝ 0
  measurable_toFun := (measurable_halfSign.comp (measurable_id.sub measurable_const)).smul measurable_const
  diameter_le x y := by
    have hnorm (x : ℝ) : ‖halfSign (x-θ) • EuclideanSpace.basisFun (Fin 1) ℝ 0‖ ≤ 1/2 := by
      rw [norm_smul, (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0,
        mul_one, Real.norm_eq_abs]
      exact halfSign_abs_le _
    exact (norm_sub_le _ _).trans (by linarith [hnorm x, hnorm y])

theorem laplaceLocationHalfSign_ae_indicator (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    (laplaceLocationHalfSign θ).toFun =ᵐ[laplaceLocationLaw θ b]
      ((laplaceLocationIndicator θ).translate
        ((-1/2 : ℝ) • EuclideanSpace.basisFun (Fin 1) ℝ 0)).toFun := by
  have hne : ∀ᵐ x ∂laplaceLocationLaw θ b, x ≠ θ := by
    simpa only [ae_iff, not_not, Set.setOf_eq_eq_singleton] using laplaceLocationLaw_singleton θ θ hb
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp [laplaceLocationHalfSign, laplaceLocationIndicator, UnitDiameterStatistic.translate,
      binaryIndicator, laplaceUpperIndicator, not_le.mpr h, halfSign, Real.sign_of_neg (sub_neg.mpr h)]
  · simp [laplaceLocationHalfSign, laplaceLocationIndicator, UnitDiameterStatistic.translate,
      binaryIndicator, laplaceUpperIndicator, h.le, halfSign, Real.sign_of_pos (sub_pos.mpr h)]
    module

theorem laplaceLocationHalfSign_optimal (θ : ℝ) {b : ℝ} (hb : 0 < b)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation (laplaceLocationScore θ b hb) (laplaceLocationHalfSign θ) hβ) =
      ENNReal.ofReal (b^2*(2-β)) := by
  rw [unifiedStatisticInformation_congr_ae _ _ _ (laplaceLocationHalfSign_ae_indicator θ hb) hβ,
    unifiedStatisticInformation_translate]
  exact (laplaceLocation_constant_and_optimal θ hb hβ).2.trans
    (laplaceLocation_unifiedConstant θ hb hβ)

/-- Information of the same statistic under the original Laplace DQM representation. -/
theorem laplaceLocationDQM_statisticInformation (θ : Set.univ (α := E 1))
    {b : ℝ} (hb : 0 < b) (Φ : UnitDiameterStatistic ℝ (E 1))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedStatisticInformation ((laplaceLocationDQM b hb).score θ) Φ hβ =
      unifiedStatisticInformation (laplaceLocationScore (θ.val 0) b hb) Φ hβ := by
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
  exact htransport _ _ (laplaceLocationDQM_law θ hb) (laplaceLocationDQM_score θ hb)


theorem laplaceLocationHalfSign_information_posDef (θ : ℝ) {b : ℝ} (hb : 0 < b)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    (unifiedStatisticInformation (laplaceLocationScore θ b hb)
      (laplaceLocationHalfSign θ) hβ).PosDef := by
  apply posDef_of_extendedInverseLoss_ne_top Matrix.PosDef.one
    (unifiedStatisticInformation_posSemidef _ _ hβ)
  rw [laplaceLocationHalfSign_optimal θ hb hβ]
  exact ENNReal.ofReal_ne_top

/-- Gaussian release of the exact table half-sign statistic attains the original
window risk constant, including both privacy and sampling endpoints. -/
theorem laplaceLocation_exists_halfSign_uniformRisk (θ₀ : E 1) {b : ℝ} (hb : 0 < b)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    let Φ := laplaceLocationHalfSign (θ₀ 0)
    let C := b^2*(2-β)
    ∃ (F : E 1 → E 1) (hm : Measurable F),
      (laplaceLocationDQM b hb).IsStatisticMeanInverse ⟨θ₀, Set.mem_univ _⟩ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : E 1), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (laplaceLocationLaw (θ 0) b) n) (ContinuousLinearMap.id ℝ (E 1)) θ ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ)*Real.sqrt
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
          let θ := θ₀+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (laplaceLocationLaw (θ 0) b) n) (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-C| < ε := by
  let Φ := laplaceLocationHalfSign (θ₀ 0)
  let C := b^2*(2-β)
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg b) (by linarith [hβ.2])
  have hH := laplaceLocationHalfSign_information_posDef (θ₀ 0) hb hβ
  have hL := laplaceLocationHalfSign_optimal (θ₀ 0) hb hβ
  let M := laplaceLocationDQM b hb
  let θb : Set.univ (α := E 1) := ⟨θ₀, Set.mem_univ _⟩
  have hlaw (θ : E 1) : volume.withDensity (fun x => (M.density θ x : ℝ≥0∞)) =
      laplaceLocationLaw (θ 0) b := laplaceLocationDensity_law _ hb
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hinfo := laplaceLocationDQM_statisticInformation θb hb Φ hβ
  have hH' : (unifiedStatisticInformation (M.score θb) Φ hβ).PosDef := by
    rw [hinfo]
    exact hH
  have hL' : extendedInverseLoss (operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)))
      (unifiedStatisticInformation (M.score θb) Φ hβ) = ENNReal.ofReal C := by
    rw [hid, hinfo]
    exact hL
  obtain ⟨F, hm, hi, hp, hf, hr⟩ := M.exists_fixedStatistic_exact_uniformRisk
    (laplaceLocationDQM_densityL1_contDiff hb).contDiffOn θb Φ _ hW hβ hC hH' hL'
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

end FormalDP
