import FormalDP.Papers.PreciseEfficiency.Applications.GaussianDPContrasts
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CompactGeneralSampling
import FormalDP.Statistics.Models.GaussianSmoothness
import FormalDP.Statistics.Models.GaussianIdentifier

/-!
# Gaussian contrasts without a prespecified center

The Gaussian application following `thm:compact-regular-main`.
Translation transports the full
canonical constant, preserving all partitions, kernels, and window quantifiers.
A positive partition bounds the finite constants; the scalar profile and
Fisher bounds supply positivity for every nonzero contrast and positive
scalar loss weight. The actual smooth density and bounded coordinate
identifier then instantiate the general compact theorem on the original law.
One estimator sequence has all four relative and absolute limits, including
both lambda endpoints and the prescribed zero-calibration output.
Zero contrasts have exact zero risk, without a relative-risk claim.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {p m : ℕ}

/-- All-regime canonical values are unchanged by translating the Gaussian center. -/
theorem gaussianDPAllRegimeConstant_center_eq (B : E p ≃L[ℝ] E p) (θ η : E p)
    (κ : ℝ) (lam : ℝ≥0∞) (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    (gaussianLinearLocationDQM B).allRegimeEfficiencyConstant ⟨θ, mem_univ _⟩ κ lam J W =
      (gaussianLinearLocationDQM B).allRegimeEfficiencyConstant ⟨η, mem_univ _⟩ κ lam J W := by
  classical
  let M := gaussianDPCentral B θ
  let N := gaussianDPCentral B η
  let e : E p ≃ᵐ E p := (Homeomorph.addRight (η-θ)).toMeasurableEquiv
  have hlaw (u : E p) : (gaussianDPCentral B u).centerLaw = gaussianLinearLocationLaw B u :=
    gaussianDPCentral_law B u ⟨u, mem_univ _⟩
  have he : MeasurePreserving e M.centerLaw N.centerLaw := by
    refine ⟨e.measurable, ?_⟩
    change M.centerLaw.map (fun x => x+(η-θ)) = N.centerLaw
    rw [hlaw, hlaw, gaussianLinearLocationLaw_map_add]
    congr 1
    abel
  have hs : ∀ᵐ x ∂M.centerLaw, N.score (e x) = M.score x := by
    filter_upwards [] with x
    change ((gaussianLinearLocationDQM B).score ⟨η, mem_univ _⟩).toFun (x+(η-θ)) =
      ((gaussianLinearLocationDQM B).score ⟨θ, mem_univ _⟩).toFun x
    rw [gaussianLinearLocationDQM_score, gaussianLinearLocationDQM_score]
    congr 2
    abel
  unfold DQMDensityModel.allRegimeEfficiencyConstant
  dsimp only
  by_cases htop : lam = ⊤
  · simp only [htop, ite_eq_left, gaussianLinearLocationDQM_fisher]
  · simp only [ite_eq_right htop]
    exact dpCanonicalProjectiveConstant_ambient_recordEquiv M.centerLaw N.centerLaw e he
      M.score (M.score_integrable.integrable (by norm_num)) M.score_centered
      N.score (N.score_integrable.integrable (by norm_num)) N.score_centered hs κ lam.toNNReal J W

private theorem gaussianDP_unitWeight_pos : PositiveDefinite (ContinuousLinearMap.id ℝ (E 1)) := by
  refine ⟨by simp, fun h hh => ?_⟩
  exact real_inner_self_pos.mpr hh

/-- The scalar linear contrast in the actual Euclidean action space. -/
def gaussianDPContrastTarget (a : E p) : E p →L[ℝ] E 1 :=
  (innerSL ℝ a).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0)

/-- The target is exactly the source contrast, with its scalar embedding. -/
@[simp] theorem gaussianDPContrastTarget_apply (a h : E p) :
    gaussianDPContrastTarget a h = scalarE1 ⟪a,h⟫ := rfl

/-- Every canonical Gaussian value is finite, for all targets and positive losses. -/
theorem gaussianDPAllRegimeConstant_ne_top (B : E p ≃L[ℝ] E p) (θ : E p)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0∞)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W) :
    (gaussianLinearLocationDQM B).allRegimeEfficiencyConstant ⟨θ, mem_univ _⟩ κ lam J W ≠ ⊤ := by
  classical
  let M := gaussianLinearLocationDQM B
  let t : Set.univ (α := E p) := ⟨θ, mem_univ _⟩
  have hI := gaussianLinearLocationDQM_fisher_posDef B t
  by_cases ht : lam = ⊤
  · subst lam
    rw [DQMDensityModel.allRegimeEfficiencyConstant_top]
    exact ENNReal.ofReal_ne_top
  by_cases hz : lam = 0
  · subst lam
    rw [DQMDensityModel.allRegimeEfficiencyConstant_zero _ _ hI J W hW hκ hκ1]
    have hW' : PositiveSemidefinite W := by
      refine ⟨hW.1, fun x => ?_⟩
      by_cases hx : x = 0
      · simp [hx]
      · exact (hW.2 x hx).le
    exact ambientProfileConstant_ne_top_of_injective _ J.toLinearMap
      (gaussianDPCentral_identifiable B θ) W hW' hκ
  have hl : 0 < lam.toNNReal := ENNReal.toNNReal_pos hz ht
  obtain ⟨d, f, hf, hp, hpart, _, _, _, _, _, _⟩ :=
    exists_nonsingular_score_partitions (M.score t) hI
  have hu := M.canonicalProjective_partition_upper t hI (f 0) (hf 0) (hp 0)
    (hpart 0) J W hW hκ hκ1 lam.toNNReal hl
  have he : M.allRegimeEfficiencyConstant t κ lam J W =
      M.allRegimeEfficiencyConstant t κ (lam.toNNReal : ℝ≥0∞) J W := by
    rw [ENNReal.coe_toNNReal ht]
  rw [he, DQMDensityModel.allRegimeEfficiencyConstant_coe]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu

/-- The privacy endpoint equals the sharp scalar contrast constant. -/
theorem gaussianDPContrastAllRegime_zero (B : E p ≃L[ℝ] E p) (θ a : E p)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (gaussianLinearLocationDQM B).allRegimeEfficiencyConstant ⟨θ, mem_univ _⟩ κ 0
      (gaussianDPContrastTarget a) (ContinuousLinearMap.id ℝ (E 1)) =
      ENNReal.ofReal (2 * Real.pi * scalarProfileMoment κ * ⟪a, gaussianLinearLocationCovariance B a⟫) := by
  rw [DQMDensityModel.allRegimeEfficiencyConstant_zero _ _
    (gaussianLinearLocationDQM_fisher_posDef B _) _ _ gaussianDP_unitWeight_pos hκ hκ1]
  have hh := (gaussianDPCentral B θ).scalarDP_ambient_constant
    (gaussianDPCentral_identifiable B θ) (innerSL ℝ a) hκ hκ1
  rw [gaussianDPContrast_constant] at hh
  exact hh

/-- The actual inverse Fisher trace is the covariance quadratic form. -/
theorem gaussianDPContrast_fisher_trace (B : E p ≃L[ℝ] E p) (θ a : E p) :
    Matrix.trace (operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) *
      rectangularOperatorMatrix (gaussianDPContrastTarget a) *
      (operatorMatrix p (fisherInformation ((gaussianLinearLocationDQM B).score ⟨θ, mem_univ _⟩)))⁻¹ *
        (rectangularOperatorMatrix (gaussianDPContrastTarget a)).transpose) =
      ⟪a, gaussianLinearLocationCovariance B a⟫ := by
  have hinv : (operatorMatrix p (fisherInformation ((gaussianLinearLocationDQM B).score ⟨θ, mem_univ _⟩)))⁻¹ =
      operatorMatrix p (gaussianLinearLocationCovariance B) := by
    apply Matrix.inv_eq_right_inv
    rw [← operatorMatrix_comp, (gaussianLinearLocationDQM_fisher_inverse B ⟨θ, mem_univ _⟩).1]
    exact LinearMap.toMatrix_id _
  rw [hinv, show operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 from LinearMap.toMatrix_id _, Matrix.one_mul]
  rw [← operatorMatrix_rectangular_covariance]
  have hadj : (gaussianDPContrastTarget a).adjoint (EuclideanSpace.basisFun (Fin 1) ℝ 0) = a := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [gaussianDPContrastTarget, EuclideanSpace.inner_single_left]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, operatorMatrix_apply,
    ContinuousLinearMap.comp_apply, hadj, gaussianDPContrastTarget_apply]
  simp [scalarE1, EuclideanSpace.inner_single_left]

/-- The sampling endpoint retains the original covariance. -/
theorem gaussianDPContrastAllRegime_top (B : E p ≃L[ℝ] E p) (θ a : E p) (κ : ℝ) :
    (gaussianLinearLocationDQM B).allRegimeEfficiencyConstant ⟨θ, mem_univ _⟩ κ ⊤
      (gaussianDPContrastTarget a) (ContinuousLinearMap.id ℝ (E 1)) =
      ENNReal.ofReal ⟪a, gaussianLinearLocationCovariance B a⟫ := by
  rw [DQMDensityModel.allRegimeEfficiencyConstant_top, gaussianDPContrast_fisher_trace]

/-- Nonzero scalar contrasts have positive constants in every regime. -/
theorem gaussianDPContrastAllRegime_pos (B : E p ≃L[ℝ] E p) (θ a : E p) (ha : a ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0∞) :
    0 < (gaussianLinearLocationDQM B).allRegimeEfficiencyConstant ⟨θ, mem_univ _⟩ κ lam
      (gaussianDPContrastTarget a) (ContinuousLinearMap.id ℝ (E 1)) := by
  have hv := (gaussianLinearLocationCovariance_posDef B).2 a ha
  by_cases ht : lam = ⊤
  · subst lam
    rw [gaussianDPContrastAllRegime_top]
    exact ENNReal.ofReal_pos.mpr hv
  by_cases hz : lam = 0
  · subst lam
    rw [gaussianDPContrastAllRegime_zero B θ a hκ hκ1]
    exact ENNReal.ofReal_pos.mpr (by positivity [scalarProfileMoment_pos hκ hκ1])
  have hl : 0 < lam.toNNReal := ENNReal.toNNReal_pos hz ht
  have hr : 0 < (lam.toNNReal : ℝ) := by exact_mod_cast hl
  have hlo := (gaussianLinearLocationDQM B).canonicalProjective_fisher_lower ⟨θ, mem_univ _⟩
    (gaussianLinearLocationDQM_fisher_posDef B _) (gaussianDPContrastTarget a)
    (ContinuousLinearMap.id ℝ (E 1)) gaussianDP_unitWeight_pos hκ hκ1 lam.toNNReal hl
  dsimp only at hlo
  rw [gaussianDPContrast_fisher_trace] at hlo
  rw [← ENNReal.coe_toNNReal ht, DQMDensityModel.allRegimeEfficiencyConstant_coe]
  have hratio : 0 < (lam.toNNReal : ℝ) / (1 + (lam.toNNReal : ℝ)) := div_pos hr (by positivity)
  have hp : 0 < ENNReal.ofReal ((lam.toNNReal : ℝ) / (1 + (lam.toNNReal : ℝ))) *
      ENNReal.ofReal ⟪a, gaussianLinearLocationCovariance B a⟫ := by
    rw [← ENNReal.ofReal_mul hratio.le]
    exact ENNReal.ofReal_pos.mpr (mul_pos hratio hv)
  exact hp.trans_le hlo

private theorem scalarWeight_eq (W : E 1 →L[ℝ] E 1) :
    W = ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0, W (EuclideanSpace.basisFun (Fin 1) ℝ 0)⟫ •
      ContinuousLinearMap.id ℝ (E 1) := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : x = x 0 • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [EuclideanSpace.basisFun_apply]
  rw [hx]
  simp only [map_smul, smul_apply, ContinuousLinearMap.id_apply]
  apply PiLp.ext
  intro i
  fin_cases i
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, mul_comm]

private theorem scalarWeight_pos (W : E 1 →L[ℝ] E 1) (hW : PositiveDefinite W) :
    0 < ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0, W (EuclideanSpace.basisFun (Fin 1) ℝ 0)⟫ := by
  apply hW.2
  exact (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.ne_zero 0

/-- The original privacy constant for any positive scalar loss weight. -/
theorem gaussianDPContrastAllRegime_zero_weight (B : E p ≃L[ℝ] E p) (θ a : E p)
    (W : E 1 →L[ℝ] E 1) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (gaussianLinearLocationDQM B).allRegimeEfficiencyConstant ⟨θ, mem_univ _⟩ κ 0
      (gaussianDPContrastTarget a) W =
      ENNReal.ofReal (⟪EuclideanSpace.basisFun (Fin 1) ℝ 0, W (EuclideanSpace.basisFun (Fin 1) ℝ 0)⟫ *
        (2 * Real.pi * scalarProfileMoment κ * ⟪a, gaussianLinearLocationCovariance B a⟫)) := by
  rw [DQMDensityModel.allRegimeEfficiencyConstant_zero _ _
    (gaussianLinearLocationDQM_fisher_posDef B _) _ _ hW hκ hκ1]
  nth_rw 1 [scalarWeight_eq W]
  rw [ambientProfileConstant_smul_weight _ _ _ _ _ (scalarWeight_pos W hW)]
  have hh := gaussianDPContrastAllRegime_zero B θ a hκ hκ1
  rw [DQMDensityModel.allRegimeEfficiencyConstant_zero _ _
    (gaussianLinearLocationDQM_fisher_posDef B _) _ _ gaussianDP_unitWeight_pos hκ hκ1] at hh
  rw [hh, ← ENNReal.ofReal_mul (scalarWeight_pos W hW).le]

/-- The weighted Fisher trace for the same contrast and actual model. -/
theorem gaussianDPContrast_fisher_trace_weight (B : E p ≃L[ℝ] E p) (θ a : E p)
    (W : E 1 →L[ℝ] E 1) :
    Matrix.trace (operatorMatrix 1 W * rectangularOperatorMatrix (gaussianDPContrastTarget a) *
      (operatorMatrix p (fisherInformation ((gaussianLinearLocationDQM B).score ⟨θ, mem_univ _⟩)))⁻¹ *
        (rectangularOperatorMatrix (gaussianDPContrastTarget a)).transpose) =
      ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0, W (EuclideanSpace.basisFun (Fin 1) ℝ 0)⟫ *
        ⟪a, gaussianLinearLocationCovariance B a⟫ := by
  nth_rw 1 [scalarWeight_eq W]
  simp only [map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, gaussianDPContrast_fisher_trace]

/-- Strict positivity with arbitrary positive scalar loss weight, at all endpoints. -/
theorem gaussianDPContrastAllRegime_pos_weight (B : E p ≃L[ℝ] E p) (θ a : E p) (ha : a ≠ 0)
    (W : E 1 →L[ℝ] E 1) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0∞) :
    0 < (gaussianLinearLocationDQM B).allRegimeEfficiencyConstant ⟨θ, mem_univ _⟩ κ lam
      (gaussianDPContrastTarget a) W := by
  have hv := (gaussianLinearLocationCovariance_posDef B).2 a ha
  have hw := scalarWeight_pos W hW
  by_cases ht : lam = ⊤
  · subst lam
    rw [DQMDensityModel.allRegimeEfficiencyConstant_top, gaussianDPContrast_fisher_trace_weight]
    exact ENNReal.ofReal_pos.mpr (mul_pos hw hv)
  by_cases hz : lam = 0
  · subst lam
    rw [gaussianDPContrastAllRegime_zero_weight B θ a W hW hκ hκ1]
    exact ENNReal.ofReal_pos.mpr (by positivity [scalarProfileMoment_pos hκ hκ1])
  have hl : 0 < lam.toNNReal := ENNReal.toNNReal_pos hz ht
  have hr : 0 < (lam.toNNReal : ℝ) := by exact_mod_cast hl
  have hlo := (gaussianLinearLocationDQM B).canonicalProjective_fisher_lower ⟨θ, mem_univ _⟩
    (gaussianLinearLocationDQM_fisher_posDef B _) (gaussianDPContrastTarget a)
    W hW hκ hκ1 lam.toNNReal hl
  dsimp only at hlo
  rw [gaussianDPContrast_fisher_trace_weight] at hlo
  rw [← ENNReal.coe_toNNReal ht, DQMDensityModel.allRegimeEfficiencyConstant_coe]
  have hratio : 0 < (lam.toNNReal : ℝ) / (1 + (lam.toNNReal : ℝ)) := div_pos hr (by positivity)
  have hp : 0 < ENNReal.ofReal ((lam.toNNReal : ℝ) / (1 + (lam.toNNReal : ℝ))) *
      ENNReal.ofReal (⟪EuclideanSpace.basisFun (Fin 1) ℝ 0, W (EuclideanSpace.basisFun (Fin 1) ℝ 0)⟫ *
        ⟪a, gaussianLinearLocationCovariance B a⟫) := by
    rw [← ENNReal.ofReal_mul hratio.le]
    exact ENNReal.ofReal_pos.mpr (mul_pos hratio (mul_pos hw hv))
  exact hp.trans_le hlo

/-- A finite real representative of the center-independent canonical value. -/
def gaussianDPContrastEfficiencyConstant (B : E p ≃L[ℝ] E p) (a : E p)
    (κ : ℝ) (lam : ℝ≥0∞) (W : E 1 →L[ℝ] E 1) : ℝ :=
  ((gaussianLinearLocationDQM B).allRegimeEfficiencyConstant ⟨0, mem_univ _⟩ κ lam
    (gaussianDPContrastTarget a) W).toReal

/-- The real constant represents the exact canonical value at every center. -/
theorem gaussianDPContrastEfficiencyConstant_eq (B : E p ≃L[ℝ] E p) (θ a : E p)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0∞)
    (W : E 1 →L[ℝ] E 1) (hW : PositiveDefinite W) :
    (gaussianLinearLocationDQM B).allRegimeEfficiencyConstant ⟨θ, mem_univ _⟩ κ lam
      (gaussianDPContrastTarget a) W = ENNReal.ofReal (gaussianDPContrastEfficiencyConstant B a κ lam W) := by
  rw [gaussianDPAllRegimeConstant_center_eq B θ 0]
  exact (ENNReal.ofReal_toReal (gaussianDPAllRegimeConstant_ne_top B 0 hκ hκ1 lam _ W hW)).symm

/-- The real risk normalization is strictly positive for a nonzero contrast. -/
theorem gaussianDPContrastEfficiencyConstant_pos (B : E p ≃L[ℝ] E p) (a : E p) (ha : a ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0∞)
    (W : E 1 →L[ℝ] E 1) (hW : PositiveDefinite W) :
    0 < gaussianDPContrastEfficiencyConstant B a κ lam W :=
  ENNReal.toReal_pos (ne_of_gt (gaussianDPContrastAllRegime_pos_weight B 0 a ha W hW hκ hκ1 lam))
    (gaussianDPAllRegimeConstant_ne_top B 0 hκ hκ1 lam _ W hW)

/-- `thm:compact-regular-main`, Gaussian application: one unknown-center procedure
attains all four compact risk limits under the original budgets. The anchor
is arbitrary and only determines the prescribed zero-calibration fallback. -/
theorem exists_gaussianDPContrast_compact_efficiency
    (B : E p ≃L[ℝ] E p) (a : E p) (ha : a ≠ 0)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hregular : K = closure (interior K))
    (W : E 1 →L[ℝ] E 1) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (κ : ℝ) (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (lam : ℝ≥0∞)
    (hlambda : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    (anchor : K) :
    let C := gaussianDPContrastEfficiencyConstant B a κ lam W
    ∃ Est : (n : ℕ) → EstimatorKernel (E p) n 1,
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      (∀ n, dpCalibratedEta κ (ε n) (δ n) = 0 →
        Est n = Mechanism.deterministic (fun _ => gaussianDPContrastTarget a anchor.val) measurable_const) ∧
      Tendsto (fun n => dpCompactRelativeMaxRisk (gaussianLinearLocationLaw B)
        (gaussianDPContrastTarget a) K (fun _ => C) W n (ε n) (δ n) (Est n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk (gaussianLinearLocationLaw B) (gaussianDPContrastTarget a) (Est n) W K)
        atTop (𝓝 (ENNReal.ofReal C)) ∧
      Tendsto (fun n => dpCompactRelativeMinimaxRisk (gaussianLinearLocationLaw B)
        (gaussianDPContrastTarget a) K (fun _ => C) W n (ε n) (δ n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk (gaussianLinearLocationLaw B) (gaussianDPContrastTarget a) n (ε n) (δ n) W K)
        atTop (𝓝 (ENNReal.ofReal C)) := by
  classical
  intro C
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ : 0 ≤ κ := ge_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  let M := gaussianLinearLocationDQM B
  have hlaw (θ : E p) : (gaussianLinearLocationReference B).withDensity
      (fun x => (M.density θ x : ℝ≥0∞)) = gaussianLinearLocationLaw B θ :=
    gaussianLinearLocationDQM_law B ⟨θ, mem_univ _⟩
  obtain ⟨L, hL⟩ := gaussianCoordinateIdentifier_compact_identifies B hK
  have hΦcont : ContinuousOn (fun θ => ∫ x, gaussianCoordinateIdentifier x
      ∂(gaussianLinearLocationReference B).withDensity (fun x => (M.density θ x : ℝ≥0∞))) K := by
    simpa only [hlaw] using (gaussianCoordinateIdentifier_mean_contDiff B).continuous.continuousOn
  have hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L *
      dist (∫ x, gaussianCoordinateIdentifier x ∂(gaussianLinearLocationReference B).withDensity
        (fun x => (M.density θ x : ℝ≥0∞)))
      (∫ x, gaussianCoordinateIdentifier x ∂(gaussianLinearLocationReference B).withDensity
        (fun x => (M.density t x : ℝ≥0∞))) := by
    simpa only [hlaw] using hL
  have hCeq : ∀ t : Set.univ (α := E p), t.val ∈ K →
      M.allRegimeEfficiencyConstant t κ lam (fderiv ℝ (gaussianDPContrastTarget a) t.val) W = ENNReal.ofReal C := by
    intro t ht
    rw [(gaussianDPContrastTarget a).fderiv]
    exact gaussianDPContrastEfficiencyConstant_eq B t.val a hκ hκ1 lam W hW
  obtain ⟨t, ht, hmax, Est, hdp, hzero, hr, haR, hmr, hma⟩ :=
    M.exists_compact_general_efficiency_with_zeroCalibration
      (gaussianLinearLocationDQM_densityL1_contDiff_two B).contDiffOn hK hne (subset_univ _) hregular
      (fun t _ => gaussianLinearLocationDQM_fisher_posDef B t)
      (gaussianDPContrastTarget a) (gaussianDPContrastTarget a).contDiff.contDiffOn W hW lam
      (fun _ => C) continuousOn_const
      (fun _ _ => gaussianDPContrastEfficiencyConstant_pos B a ha hκ hκ1 lam W hW)
      hCeq gaussianCoordinateIdentifier gaussianCoordinateIdentifier_measurable
      ⟨(p : ℝ), gaussianCoordinateIdentifier_norm_le⟩ hΦcont L hinv ε δ hε hδ hγ0 hτ hshare hlambda anchor
  refine ⟨Est, hdp, hzero, ?_, ?_, ?_, ?_⟩
  · simpa only [hlaw] using hr
  · simpa only [hlaw] using haR
  · simpa only [hlaw] using hmr
  · simpa only [hlaw] using hma

/-- Zero contrasts have zero risk for the deterministic zero estimator on any set. -/
theorem gaussianDPContrastCompact_zero_risk (B : E p ≃L[ℝ] E p)
    (n : ℕ) (W : E 1 →L[ℝ] E 1) (K : Set (E p)) :
    worstCaseQuadraticRisk (gaussianLinearLocationLaw B) (gaussianDPContrastTarget 0)
      (Mechanism.deterministic (fun _ : Dataset (E p) n => (0 : E 1)) measurable_const) W K = 0 := by
  unfold worstCaseQuadraticRisk iidQuadraticRisk quadraticRisk
  simp_rw [mechanismRisk_deterministic _ _ _ _ (measurable_quadraticLoss _ _)]
  simp [gaussianDPContrastTarget, scalarE1, quadraticLoss]

/-- The complete DP minimax risk is zero for the zero contrast, at every sample size. -/
theorem gaussianDPContrastCompact_zero_minimax (B : E p ≃L[ℝ] E p)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (W : E 1 →L[ℝ] E 1) (K : Set (E p)) :
    approxDPMinimaxRisk (gaussianLinearLocationLaw B) (gaussianDPContrastTarget 0)
      n ε δ W K = 0 := by
  apply le_antisymm _ bot_le
  refine (approxDPMinimaxRisk_le _ _ _ (isApproxDP_constant (0 : E 1) ε δ hε hδ) W K).trans ?_
  exact (gaussianDPContrastCompact_zero_risk B n W K).le
end FormalDP
