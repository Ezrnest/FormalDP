import FormalDP.Papers.PreciseEfficiency.Reductions.Simplex
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local

/-!
# Regular-simplex score models

Manuscript `prop:simplex-score-reduction`: actual local minimax risk for every
regular model with uniform simplex scores, in arbitrary isometric tangent coordinates.
Fisher positivity follows from the feasible information matrix; it is not an extra premise.
-/
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {p k : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)
theorem simplexScore_local_minimax (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (H : Matrix (Fin k) (Fin p) ℝ) (hk : 0 < k)
    (hleft : H.transpose * H = 1) (hright : H * H.transpose = centeringMatrix k)
    (hs : ∀ᵐ x ∂μ.withDensity (fun x => M.density θ₀.val x),
      (M.score θ₀).toFun x ∈ Set.range (fun i => (k : ℝ) • WithLp.toLp 2 (H i)))
    (hp : ∀ i, (μ.withDensity (fun x => M.density θ₀.val x)).real
      ((M.score θ₀).toFun ⁻¹' {(k : ℝ) • WithLp.toLp 2 (H i)}) = (k : ℝ)⁻¹)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id
        n (ρ n) (ContinuousLinearMap.id ℝ (E p))
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal ((k : ℝ) - 1))) := by
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  have hw : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E p)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef := by
    apply (exists_posDef_matrixInformation_iff (M.score θ₀)).mp
    refine ⟨_, (simplexScore_information _ H hk hleft hright (M.score θ₀) hs hp).2, ?_⟩
    exact Matrix.PosDef.one.smul (by norm_num)
  have ht := M.privateLocal_minimax_tendsto_of_C1 θ₀ hC1 _ hw hI R ρ hρ hR hratio
    (privacyLocalRate_tendsto_atTop_of_budget ρ (fun n => (hρ n).le) hbudget) hlocal
  rw [hid, simplexScore_privateEfficiencyConstant _ H hk hleft hright (M.score θ₀) hs hp] at ht
  convert ht using 1
  funext n
  congr 2
  simp [privacyLocalRate, mul_pow, Real.sq_sqrt (hρ n).le]
end FormalDP.DQMDensityModel

namespace FormalDP.DQMDensityModel
variable {p k : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)
theorem simplexIsometry_local_minimax (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (L : E p →ₗᵢ[ℝ] E k) (hk : 0 < k)
    (hrange : ∀ y : E k, (∑ i, y i) = 0 ↔ ∃ x, L x = y)
    (hs : ∀ᵐ x ∂μ.withDensity (fun x => M.density θ₀.val x),
      (M.score θ₀).toFun x ∈ Set.range (fun i => (k : ℝ) •
        L.toContinuousLinearMap.adjoint (EuclideanSpace.basisFun (Fin k) ℝ i)))
    (hp : ∀ i, (μ.withDensity (fun x => M.density θ₀.val x)).real
      ((M.score θ₀).toFun ⁻¹' {(k : ℝ) •
        L.toContinuousLinearMap.adjoint (EuclideanSpace.basisFun (Fin k) ℝ i)}) = (k : ℝ)⁻¹)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id
        n (ρ n) (ContinuousLinearMap.id ℝ (E p))
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal ((k : ℝ) - 1))) := by
  obtain ⟨hleft, hright⟩ := simplexIsometry_matrix L hk hrange
  simp_rw [simplexIsometry_adjoint_basis] at hs hp
  exact M.simplexScore_local_minimax θ₀ hC1 _ hk hleft hright hs hp R ρ hρ hR hratio hbudget hlocal
end FormalDP.DQMDensityModel
