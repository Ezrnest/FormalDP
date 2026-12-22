import FormalDP.PrivateStatistics.Risk.AffineTarget
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Statistics.DQM.Basic
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Region
import FormalDP.Papers.PreciseEfficiency.Geometry.MatrixInformation

/-!
# Common compact parameter and target risks

Relative and absolute risks on compact sets are compared to rescaled local minimax risks.
-/

section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Actual extended maximal relative quadratic risk, on the original common
variance scale and with the parameter-dependent unified efficiency constant. -/
def compactRelativeMaxRisk (K : Set (E p)) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (ρ : ℕ → ℝ) (n : ℕ)
    (Q : EstimatorKernel X n p) : ℝ≥0∞ :=
  ⨆ θ : {θ : U | θ.val ∈ K},
    ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) *
      (unifiedEfficiencyConstant (M.score θ.val) W hβ).toReal)⁻¹) *
      (∫⁻ y, quadraticLoss ((operatorMatrix p).symm W) θ.val.val y ∂iidOutputLaw Q
        (μ.withDensity (fun x => M.density θ.val.val x)))

/-- The private kernel is selected before taking the maximal relative risk. -/
def compactRelativeMinimaxRisk (K : Set (E p)) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (ρ : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ Q : {Q : EstimatorKernel X n p // IsZCDP Q (ρ n)},
    M.compactRelativeMaxRisk K W hβ ρ n Q.val

/-- Finite-sample comparison with any local window and an upper bound for its
parameter-dependent efficiency constants. Infinite estimator risks are retained. -/
theorem scaled_localRisk_le_compactRelativeMaxRisk
    {K S : Set (E p)} (hSK : S ⊆ K) (hSU : S ⊆ U)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (ρ : ℕ → ℝ) (n : ℕ) (Q : EstimatorKernel X n p)
    {D : ℝ} (hD : 0 < D)
    (hs : 0 < commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))
    (hC : ∀ θ : U, θ.val ∈ S →
      0 < (unifiedEfficiencyConstant (M.score θ) W hβ).toReal ∧
      (unifiedEfficiencyConstant (M.score θ) W hβ).toReal ≤ D) :
    ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) * D)⁻¹) *
      worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id Q
        ((operatorMatrix p).symm W) S ≤ M.compactRelativeMaxRisk K W hβ ρ n Q := by
  rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
  apply iSup_le
  intro θ
  let t : U := ⟨θ.val, hSU θ.property⟩
  have hc := hC t θ.property
  calc
    _ ≤ ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) *
        (unifiedEfficiencyConstant (M.score t) W hβ).toReal)⁻¹) *
        iidQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id Q
          ((operatorMatrix p).symm W) θ.val := by
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      exact (inv_le_inv₀ (mul_pos hs hD) (mul_pos hs hc.1)).mpr
        (mul_le_mul_of_nonneg_left hc.2 hs.le)
    _ ≤ _ := by
      rw [iidQuadraticRisk_output]
      unfold compactRelativeMaxRisk
      exact le_iSup_of_le ⟨t, hSK θ.property⟩ le_rfl

/-- The local-to-compact comparison holds after optimizing over the entire
private kernel class; it does not require a minimizing estimator. -/
theorem scaled_localMinimax_le_compactRelativeMinimax
    {K S : Set (E p)} (hSK : S ⊆ K) (hSU : S ⊆ U)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (ρ : ℕ → ℝ) (n : ℕ) {D : ℝ} (hD : 0 < D)
    (hs : 0 < commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))
    (hC : ∀ θ : U, θ.val ∈ S →
      0 < (unifiedEfficiencyConstant (M.score θ) W hβ).toReal ∧
      (unifiedEfficiencyConstant (M.score θ) W hβ).toReal ≤ D) :
    ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) * D)⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n)
        ((operatorMatrix p).symm W) S ≤ M.compactRelativeMinimaxRisk K W hβ ρ n := by
  apply le_iInf
  intro Q
  exact (mul_le_mul_right (privateMinimaxRisk_le _ id Q.val Q.property _ S) _).trans
    (M.scaled_localRisk_le_compactRelativeMaxRisk hSK hSU W hβ ρ n Q.val hD hs hC)

/-- Bounded efficiency constants convert maximal relative risk to maximal
absolute risk without assuming integrability of an arbitrary estimator. -/
theorem scaled_compactRisk_le_relative
    {K : Set (E p)} (hKU : K ⊆ U)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (ρ : ℕ → ℝ) (n : ℕ) (Q : EstimatorKernel X n p) {D : ℝ}
    (hs : 0 < commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))
    (hC : ∀ θ : U, θ.val ∈ K →
      0 < (unifiedEfficiencyConstant (M.score θ) W hβ).toReal ∧
      (unifiedEfficiencyConstant (M.score θ) W hβ).toReal ≤ D) :
    ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id Q
        ((operatorMatrix p).symm W) K ≤
      ENNReal.ofReal D * M.compactRelativeMaxRisk K W hβ ρ n Q := by
  rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
  apply iSup_le
  intro θ
  let t : U := ⟨θ.val, hKU θ.property⟩
  let C := (unifiedEfficiencyConstant (M.score t) W hβ).toReal
  have hc := hC t θ.property
  have hid : ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) =
      ENNReal.ofReal C * ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) * C)⁻¹) := by
    rw [← ENNReal.ofReal_mul hc.1.le]
    congr 1
    dsimp [C]
    field_simp [hc.1.ne', hs.ne']
  rw [hid, mul_assoc, iidQuadraticRisk_output]
  apply mul_le_mul (ENNReal.ofReal_le_ofReal hc.2) _ bot_le bot_le
  unfold compactRelativeMaxRisk
  exact le_iSup_of_le ⟨t, θ.property⟩ le_rfl
end FormalDP.DQMDensityModel
end

end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Actual maximal relative target risk, retaining extended-valued losses. -/
def compactTargetRelativeMaxRisk (K : Set (E p)) (ψ : E p → E d) (L : E d →L[ℝ] E d)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (ρ : ℕ → ℝ) (n : ℕ)
    (Q : EstimatorKernel X n d) : ℝ≥0∞ :=
  ⨆ θ : {θ : U | θ.val ∈ K},
    ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) *
      (unifiedEfficiencyConstant (M.score θ.val)
        (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val.val) L)) hβ).toReal)⁻¹) *
      (∫⁻ y, quadraticLoss L (ψ θ.val.val) y ∂iidOutputLaw Q
        (μ.withDensity (fun x => M.density θ.val.val x)))

/-- The private kernel is selected before taking the maximal relative risk. -/
def compactTargetRelativeMinimaxRisk (K : Set (E p)) (ψ : E p → E d) (L : E d →L[ℝ] E d)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (ρ : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ Q : {Q : EstimatorKernel X n d // IsZCDP Q (ρ n)},
    M.compactTargetRelativeMaxRisk K ψ L hβ ρ n Q.val

/-- Finite-sample comparison with any local window and an upper bound for its
parameter-dependent efficiency constants. Infinite estimator risks are retained. -/
theorem scaled_localTargetRisk_le_compactTargetRelativeMaxRisk
    {K S : Set (E p)} (hSK : S ⊆ K) (hSU : S ⊆ U)
    (ψ : E p → E d) (L : E d →L[ℝ] E d) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (ρ : ℕ → ℝ) (n : ℕ) (Q : EstimatorKernel X n d)
    {D : ℝ} (hD : 0 < D)
    (hs : 0 < commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))
    (hC : ∀ θ : U, θ.val ∈ S →
      0 < (unifiedEfficiencyConstant (M.score θ) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)) hβ).toReal ∧
      (unifiedEfficiencyConstant (M.score θ) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)) hβ).toReal ≤ D) :
    ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) * D)⁻¹) *
      worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ Q
        L S ≤ M.compactTargetRelativeMaxRisk K ψ L hβ ρ n Q := by
  rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
  apply iSup_le
  intro θ
  let t : U := ⟨θ.val, hSU θ.property⟩
  have hc := hC t θ.property
  calc
    _ ≤ ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) *
        (unifiedEfficiencyConstant (M.score t) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ t.val) L)) hβ).toReal)⁻¹) *
        iidQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ Q
          L θ.val := by
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      exact (inv_le_inv₀ (mul_pos hs hD) (mul_pos hs hc.1)).mpr
        (mul_le_mul_of_nonneg_left hc.2 hs.le)
    _ ≤ _ := by
      rw [iidQuadraticRisk_output]
      unfold compactTargetRelativeMaxRisk
      exact le_iSup_of_le ⟨t, hSK θ.property⟩ le_rfl

/-- The local-to-compact comparison holds after optimizing over the entire
private kernel class; it does not require a minimizing estimator. -/
theorem scaled_localTargetMinimax_le_compactTargetRelativeMinimax
    {K S : Set (E p)} (hSK : S ⊆ K) (hSU : S ⊆ U)
    (ψ : E p → E d) (L : E d →L[ℝ] E d) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (ρ : ℕ → ℝ) (n : ℕ) {D : ℝ} (hD : 0 < D)
    (hs : 0 < commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))
    (hC : ∀ θ : U, θ.val ∈ S →
      0 < (unifiedEfficiencyConstant (M.score θ) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)) hβ).toReal ∧
      (unifiedEfficiencyConstant (M.score θ) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)) hβ).toReal ≤ D) :
    ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) * D)⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ρ n)
        L S ≤ M.compactTargetRelativeMinimaxRisk K ψ L hβ ρ n := by
  apply le_iInf
  intro Q
  exact (mul_le_mul_right (privateMinimaxRisk_le _ ψ Q.val Q.property _ S) _).trans
    (M.scaled_localTargetRisk_le_compactTargetRelativeMaxRisk hSK hSU ψ L hβ ρ n Q.val hD hs hC)

/-- Bounded efficiency constants convert maximal relative risk to maximal
absolute risk without assuming integrability of an arbitrary estimator. -/
theorem scaled_compactTargetRisk_le_relative
    {K : Set (E p)} (hKU : K ⊆ U)
    (ψ : E p → E d) (L : E d →L[ℝ] E d) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (ρ : ℕ → ℝ) (n : ℕ) (Q : EstimatorKernel X n d) {D : ℝ}
    (hs : 0 < commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))
    (hC : ∀ θ : U, θ.val ∈ K →
      0 < (unifiedEfficiencyConstant (M.score θ) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)) hβ).toReal ∧
      (unifiedEfficiencyConstant (M.score θ) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)) hβ).toReal ≤ D) :
    ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ Q
        L K ≤
      ENNReal.ofReal D * M.compactTargetRelativeMaxRisk K ψ L hβ ρ n Q := by
  rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
  apply iSup_le
  intro θ
  let t : U := ⟨θ.val, hKU θ.property⟩
  let C := (unifiedEfficiencyConstant (M.score t) (operatorMatrix p (pullbackWeight (fderiv ℝ ψ t.val) L)) hβ).toReal
  have hc := hC t θ.property
  have hid : ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) =
      ENNReal.ofReal C * ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) * C)⁻¹) := by
    rw [← ENNReal.ofReal_mul hc.1.le]
    congr 1
    dsimp [C]
    field_simp [hc.1.ne', hs.ne']
  rw [hid, mul_assoc, iidQuadraticRisk_output]
  apply mul_le_mul (ENNReal.ofReal_le_ofReal hc.2) _ bot_le bot_le
  unfold compactTargetRelativeMaxRisk
  exact le_iSup_of_le ⟨t, θ.property⟩ le_rfl
end FormalDP.DQMDensityModel
end
