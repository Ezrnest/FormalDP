import FormalDP.Statistics.DensityModels.TangentL1
import FormalDP.PrivateStatistics.ApproximateDPTV
import FormalDP.Papers.PreciseEfficiency.Setup.DPRecordTV
import FormalDP.Papers.PreciseEfficiency.LowerBounds.ApproximateDP

/-!
# Papers / PreciseEfficiency / LowerBounds / DP / Ambient

Minimal ambient bridge for the central `L¹` tangent interface.  The result
keeps the local parameter line and its one-record TV scale explicit; it does
not identify the full tangent-space profile or claim a minimax limit.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace FormalDP

/-- A central local parameter pair, after `n` iid records, has the exact
record-contraction TV certificate required by the pair-risk lower bound.
The hypothesis is deliberately an explicit TV scaling assumption; it is the
place where the model-specific local expansion and the chosen profile radius
enter. -/
theorem CentralL1DensityModel.iid_localPair_outputTV_le
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {U : Set (E 1)} {n : ℕ}
    (M₀ : CentralL1DensityModel μ U)
    (M : Mechanism X Z n) {ε δ d : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hn : 0 < n) (hd : 0 ≤ d) (hγ : dpGamma ε δ ≠ 0)
    (hscale : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      (probabilityTV
        (μ.withDensity fun x => M₀.density (localParameterLine
          ⟨M₀.center, M₀.center_mem⟩ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t).val x)
        (μ.withDensity fun x => M₀.density M₀.center x)).toReal =
        d / dpTau n ε δ) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      probabilityTV
        (M.kernel ∘ₘ mixedIIDLaw
          (μ.withDensity fun x => M₀.density (localParameterLine
            ⟨M₀.center, M₀.center_mem⟩ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t).val x)
          (μ.withDensity fun x => M₀.density M₀.center x) n n)
        (M.kernel ∘ₘ mixedIIDLaw
          (μ.withDensity fun x => M₀.density (localParameterLine
            ⟨M₀.center, M₀.center_mem⟩ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t).val x)
          (μ.withDensity fun x => M₀.density M₀.center x) 0 n) ≤
        ENNReal.ofReal
          (dpFiniteProfileFactor n ε δ d - 1 +
            dpFiniteProfileDefect n ε δ d) := by
  filter_upwards [hscale] with t ht
  exact probabilityTV_mixedIID_record_contraction_dpFiniteProfile
    _ _ M hM hε hδ hn hd hγ ht

/-! The next two results are the smallest risk-level bridge from the central
`L¹` line to record-level DP.  The first keeps the exact finite contraction
factor.  The second rewrites the quadratic separation by the tangent direction
on the neighborhood where the local line is genuinely affine.  Neither result
asserts a profile-kernel limit or a full tangent-space minimax theorem. -/

theorem CentralL1DensityModel.iid_localPair_quadraticRisk_lower
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} {n : ℕ}
    (M₀ : CentralL1DensityModel μ U)
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h : E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (g : Z → E p) (hg : Measurable g) (t : ℝ) :
    ENNReal.ofReal
        (⟪(CentralL1DensityModel.localLinePoint M₀ h t - M₀.center),
          W (CentralL1DensityModel.localLinePoint M₀ h t - M₀.center)⟫ / 4) *
        (1 - ENNReal.ofReal
          ((recordContractionFactor ε
              (probabilityTV (CentralL1DensityModel.localLineLaw M₀ h t) (CentralL1DensityModel.centerLaw M₀)).toReal ^ n).toReal - 1 +
            (recordContractionDefect ε δ
              (probabilityTV (CentralL1DensityModel.localLineLaw M₀ h t) (CentralL1DensityModel.centerLaw M₀)).toReal n).toReal)) ≤
      quadraticRisk (M.postprocess g hg)
          (mixedIIDLaw (CentralL1DensityModel.localLineLaw M₀ h t) (CentralL1DensityModel.centerLaw M₀) n n) W
          (CentralL1DensityModel.localLinePoint M₀ h t) +
        quadraticRisk (M.postprocess g hg)
          (mixedIIDLaw (CentralL1DensityModel.localLineLaw M₀ h t) (CentralL1DensityModel.centerLaw M₀) 0 n) W M₀.center := by
  letI := CentralL1DensityModel.localLineLaw_isProbability M₀ h t
  letI := CentralL1DensityModel.centerLaw_isProbability M₀
  exact IsApproxDP.quadraticRisk_mixedIID_pair_lower M hM hε hδ
    (CentralL1DensityModel.localLineLaw M₀ h t) (CentralL1DensityModel.centerLaw M₀)
    (CentralL1DensityModel.localLinePoint M₀ h t) M₀.center W hW g hg

theorem CentralL1DensityModel.iid_localPair_quadraticRisk_lower_tangent
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} {n : ℕ}
    (M₀ : CentralL1DensityModel μ U)
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h : E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (g : Z → E p) (hg : Measurable g) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      ENNReal.ofReal (t ^ 2 * (⟪h, W h⟫) / 4) *
          (1 - ENNReal.ofReal
            ((recordContractionFactor ε
                (probabilityTV (CentralL1DensityModel.localLineLaw M₀ h t) (CentralL1DensityModel.centerLaw M₀)).toReal ^ n).toReal - 1 +
              (recordContractionDefect ε δ
                (probabilityTV (CentralL1DensityModel.localLineLaw M₀ h t) (CentralL1DensityModel.centerLaw M₀)).toReal n).toReal)) ≤
        quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (CentralL1DensityModel.localLineLaw M₀ h t) (CentralL1DensityModel.centerLaw M₀) n n) W
            (CentralL1DensityModel.localLinePoint M₀ h t) +
          quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (CentralL1DensityModel.localLineLaw M₀ h t) (CentralL1DensityModel.centerLaw M₀) 0 n) W M₀.center := by
  have hline : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      CentralL1DensityModel.localLinePoint M₀ h t = M₀.center + t • h := by
    filter_upwards [
      (M₀.parameterLine_eventually_eq h).filter_mono nhdsWithin_le_nhds] with t ht
    exact ht
  filter_upwards [hline] with t ht
  have hpair := CentralL1DensityModel.iid_localPair_quadraticRisk_lower M₀ M hM hε hδ h W hW g hg t
  have hquad :
      ⟪CentralL1DensityModel.localLinePoint M₀ h t - M₀.center,
        W (CentralL1DensityModel.localLinePoint M₀ h t - M₀.center)⟫ =
        t ^ 2 * ⟪h, W h⟫ := by
    rw [ht]
    simp only [add_sub_cancel_left]
    rw [map_smul]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    ring
  rw [hquad] at hpair
  exact hpair

/-! The same finite pair certificate can be consumed directly in the
finite-profile coordinates.  The one-record TV scaling remains an explicit
local-model hypothesis; this theorem only performs the record contraction and
risk assembly and makes no claim about a tangent-space limit. -/

theorem CentralL1DensityModel.iid_localPair_quadraticRisk_lower_dpFiniteProfile
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} {n : ℕ}
    (M₀ : CentralL1DensityModel μ U)
    (M : Mechanism X Z n) {ε δ d : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hn : 0 < n) (hd : 0 ≤ d) (hγ : dpGamma ε δ ≠ 0)
    (h : E p) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (g : Z → E p) (hg : Measurable g)
    (hscale : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      (probabilityTV (M₀.localLineLaw h t) M₀.centerLaw).toReal =
        d / dpTau n ε δ) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      ENNReal.ofReal
          (⟪M₀.localLinePoint h t - M₀.center,
            W (M₀.localLinePoint h t - M₀.center)⟫ / 4) *
          (1 - ENNReal.ofReal
            (dpFiniteProfileFactor n ε δ d - 1 +
              dpFiniteProfileDefect n ε δ d)) ≤
        quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (M₀.localLineLaw h t) M₀.centerLaw n n) W
            (M₀.localLinePoint h t) +
          quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (M₀.localLineLaw h t) M₀.centerLaw 0 n) W M₀.center := by
  filter_upwards [hscale] with t ht
  letI := CentralL1DensityModel.localLineLaw_isProbability M₀ h t
  letI := CentralL1DensityModel.centerLaw_isProbability M₀
  exact IsApproxDP.quadraticRisk_mixedIID_pair_lower_dpFiniteProfile
    M hM hε hδ hn (M₀.localLineLaw h t) M₀.centerLaw d hd hγ ht
    (M₀.localLinePoint h t) M₀.center W hW g hg


end FormalDP

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

namespace CentralL1DensityModel

/-! The manuscript window is the half-`L¹` tangent-radius window, with
`q₀(u) = ‖M.scoreHalfTangentCoordinate u‖`.  This is kept inline here to make
the scale and its exact relation to the source geometry visible. -/
theorem localLinePoint_mem_scoreHalfTangentWindow_eventually
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)}
    (M : CentralL1DensityModel μ U) (h : E p)
    (R τ : ℕ → ℝ)
    (hR : Tendsto R atTop atTop)
    (hτ : Tendsto τ atTop atTop) :
    ∀ᶠ n in atTop,
      M.localLinePoint h (τ n)⁻¹ ∈
        {θ | ∃ u : E p,
          ‖M.scoreHalfTangentCoordinate u‖ ≤ R n ∧
            θ = M.center + (τ n)⁻¹ • u} := by
  have hscale : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hτ
  have hline : ∀ᶠ n in atTop,
      M.localLinePoint h (τ n)⁻¹ = M.center + (τ n)⁻¹ • h := by
    exact hscale.eventually (M.parameterLine_eventually_eq h)
  have hbound : ∀ᶠ n in atTop,
      ‖M.scoreHalfTangentCoordinate h‖ ≤ R n :=
    hR.eventually_ge_atTop _
  filter_upwards [hline, hbound] with n hln hRn
  refine ⟨h, hRn, ?_⟩
  rw [hln]

end CentralL1DensityModel

end FormalDP
