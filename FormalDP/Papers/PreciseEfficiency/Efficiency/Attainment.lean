import FormalDP.Papers.PreciseEfficiency.Efficiency.Local
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization
import FormalDP.Papers.PreciseEfficiency.UpperBounds.GaussianLimit

/-!
# Papers / PreciseEfficiency / Efficiency / Attainment

A single sequence of private moment-inverse estimators attains the local minimax risk limit.
-/

section

/-! Actual attaining moment-inverse estimators on the original unified windows.
Manuscript: `thm:local-attain-seq`; the matching lower bound strengthens the
stated limsup guarantee to an exact risk limit. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Every private sequence with the matching uniform upper bound has the
exact local risk limit. Shared by risk-only and Gaussian attaining sequences. -/
theorem unifiedLocal_estimatorRisk_tendsto_of_upper (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β))
    (K : (n : ℕ) → EstimatorKernel X n p) (hp : ∀ n, IsZCDP (K n) (ρ n))
    (hu : limsup (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      worstCaseQuadraticRisk (fun θ : U => μ.withDensity (fun x => M.density θ.val x))
        Subtype.val (K n) W
        {θ : U | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop ≤
      unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id (K n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ (by isBoundedDefault) (by isBoundedDefault)
  · have hmin := M.unifiedLocal_minimax_tendsto θ₀ hC1 W hW hI R ρ hρ hR hbudget hradius hβ hshare
    rw [← hmin.liminf_eq]
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    exact Eventually.of_forall fun n => mul_le_mul_right (privateMinimaxRisk_le _ id (K n) (hp n) W _) _
  · apply le_trans (le_of_eq (limsup_congr ?_)) hu
    filter_upwards [affineParameterWindows_eventually_subset M.open_domain θ₀.val θ₀.property
      (fun n => (R n : ℝ))
      (fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
      (fun _ => Real.sqrt_nonneg _) hradius] with n hn
    congr 1
    symm
    have he := worstCaseQuadraticRisk_subtype (fun θ : E p => μ.withDensity fun x => M.density θ x)
      id (K n) W (U := U)
      (T := {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
        Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) (by
          rintro θ ⟨u, hu, rfl⟩
          exact hn u hu)
    simpa only [id_eq, Set.mem_ofPred_eq] using he


/-- One actual sequence attains the exact unified efficiency constant. Every
term is private and is a globally Lipschitz local inverse of the mean of its
own diameter-one, p-dimensional statistic, applied to its Gaussian release. -/
theorem exists_unifiedLocal_attaining_sequence (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    ∃ K : (n : ℕ) → EstimatorKernel X n p,
      (∀ n, IsZCDP (K n) (ρ n)) ∧
      (∀ n, ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (hm : Measurable F),
        M.IsStatisticMeanInverse θ₀ Φ F ∧
        K n = (gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id (K n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) := by
  obtain ⟨K, hp, hrep, hu⟩ := M.exists_unifiedLocal_private_upper hC1 θ₀ W hW hβ hI ρ
    (fun n => (R n : ℝ)) hρ hbudget hshare hradius
  exact ⟨K, hp, hrep, M.unifiedLocal_estimatorRisk_tendsto_of_upper θ₀ hC1 W hW hI R ρ
    hρ hR hbudget hradius hβ hshare K hp hu⟩

end FormalDP.DQMDensityModel
end

end

section

/-! One actual sequence has both exact local minimax risk and the uniform
Gaussian limit at any prescribed optimizing information matrix. The canonical
entry point uses the proved unique optimizer; the general interface also
accepts any specified optimizer. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The original local window admits one private moment-inverse sequence with
exact attaining risk and a uniform BL Gaussian limit. Distribution is stated
on the parameter-domain window, equal to the ambient window eventually. -/
theorem exists_unifiedLocal_gaussian_attaining_sequence (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : (operatorMatrix p W).PosDef)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β))
    (H : Matrix (Fin p) (Fin p) ℝ)
    (hH : H ∈ unifiedInformationRegion (M.score θ₀) hβ)
    (hm : IsMinOn (extendedInverseLoss (operatorMatrix p W))
      (unifiedInformationRegion (M.score θ₀) hβ) H) :
    ∃ (hp : H.PosDef) (K : (n : ℕ) → EstimatorKernel X n p),
      (∀ n, IsZCDP (K n) (ρ n)) ∧
      (∀ n, ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (hF : Measurable F),
        M.IsStatisticMeanInverse θ₀ Φ F ∧
        K n = (gaussianEmpiricalMean Φ n (ρ n)).postprocess F hF) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id (K n) W
          {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
            Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
        (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) ∧
      Tendsto (fun n => ⨆ θ : {θ : U | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u},
        boundedLipschitzDist
          (normalizedEstimatorLaw (K n) (μ.withDensity (fun x => M.density θ.val.val x))
            θ.val.val (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
          (matrixGaussianLaw H⁻¹ hp.inv.posSemidef)) atTop (𝓝 0) := by
  have hT := affineParameterWindows_shrink θ₀ (fun n => (R n : ℝ))
    (fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
    (fun _ => Real.sqrt_nonneg _) hradius
  obtain ⟨hp, K, hpriv, hrep, hu, hdist⟩ := M.exists_private_gaussian_diagonal hC1 θ₀ W hW hβ hI
    H hH hm ρ hρ hbudget hshare _ hT
  refine ⟨hp, K, hpriv, hrep, ?_, hdist⟩
  exact M.unifiedLocal_estimatorRisk_tendsto_of_upper θ₀ hC1 W
    ((operatorMatrix_posSemidef_iff W).mp hW.posSemidef) hI R ρ hρ hR hbudget hradius hβ hshare K hpriv hu

/-- `thm:gauss-attain-limit` with its uniquely specified Gaussian target.
No optimizer, Gaussian limit or risk bound is supplied as an extra assumption. -/
theorem exists_optimalGaussian_attaining_sequence (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : (operatorMatrix p W).PosDef)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    ∃ K : (n : ℕ) → EstimatorKernel X n p,
      (∀ n, IsZCDP (K n) (ρ n)) ∧
      (∀ n, ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (hF : Measurable F),
        M.IsStatisticMeanInverse θ₀ Φ F ∧
        K n = (gaussianEmpiricalMean Φ n (ρ n)).postprocess F hF) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id (K n) W
          {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
            Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
        (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) ∧
      Tendsto (fun n => ⨆ θ : {θ : U | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u},
        boundedLipschitzDist
          (normalizedEstimatorLaw (K n) (μ.withDensity (fun x => M.density θ.val.val x))
            θ.val.val (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
          (matrixGaussianLaw (optimalUnifiedInformation (M.score θ₀) hW hβ hI)⁻¹
            (optimalUnifiedInformation_posDef (M.score θ₀) hW hβ hI).inv.posSemidef)) atTop (𝓝 0) := by
  have hs := optimalUnifiedInformation_spec (M.score θ₀) hW hβ hI
  obtain ⟨_, K, hp, hrep, hrisk, hdist⟩ := M.exists_unifiedLocal_gaussian_attaining_sequence
    θ₀ hC1 W hW hI R ρ hρ hR hbudget hradius hβ hshare
    (optimalUnifiedInformation (M.score θ₀) hW hβ hI) hs.1 hs.2
  exact ⟨K, hp, hrep, hrisk, hdist⟩
end FormalDP.DQMDensityModel
end

end
