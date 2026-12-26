import FormalDP.PrivateStatistics.ProfileRisk
import FormalDP.Privacy.ProfilePullback

/-!
# Removing independent residuals from profile experiments

An input has the form `A u + b • r`, where the residual law is independent
of the parameter. Averaging an arbitrary ambient kernel over that same law
preserves the profile and every measurable nonnegative risk. A contractive
left inverse which kills the residual gives the converse extension, hence an
exact equality of the two full-kernel minimax problems.

The losses and risks may be infinite. No Gaussian, moment, density, or
nondegeneracy assumption is needed for this reduction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {U V Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
  [BorelSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace Z] {κ : ℝ}

namespace ProfileKernel

/-- Average the ambient kernel using one common residual law at every input. -/
def residualAverage (K : ProfileKernel κ V Z) (A : U →L[ℝ] V)
    (hA : ∀ u v, dist (A u) (A v) ≤ dist u v)
    (R : Measure V) [IsProbabilityMeasure R] (b : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) : ProfileKernel κ U Z :=
  ProfileKernel.commonMixture
    (K.kernel.comap (fun p : V × U => A p.2 + b • p.1) (by fun_prop))
    R hκ hκ1 (by
      intro r u v S hS
      simp only [Kernel.comap_apply]
      have hp := K.profile (A u + b • r) (A v + b • r) S hS
      rw [dist_add_right] at hp
      exact hp.trans (add_le_add
        (mul_le_mul_of_nonneg_right (profileFactor_mono_of_le hκ (hA u v)) bot_le)
        (profileDefect_mono_of_le hκ hκ1 dist_nonneg (hA u v))))

theorem residualAverage_apply (K : ProfileKernel κ V Z) (A : U →L[ℝ] V)
    (hA : ∀ u v, dist (A u) (A v) ≤ dist u v)
    (R : Measure V) [IsProbabilityMeasure R] (b : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (u : U) (S : Set Z)
    (hS : MeasurableSet S) :
    (K.residualAverage A hA R b hκ hκ1).kernel u S =
      ∫⁻ r, K.kernel (A u + b • r) S ∂R := by
  rw [residualAverage, commonMixture_apply _ _ _ _ _ _ hS]
  rfl

theorem residualAverage_lintegral (K : ProfileKernel κ V Z) (A : U →L[ℝ] V)
    (hA : ∀ u v, dist (A u) (A v) ≤ dist u v)
    (R : Measure V) [IsProbabilityMeasure R] (b : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (u : U)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    (∫⁻ z, loss z ∂(K.residualAverage A hA R b hκ hκ1).kernel u) =
      ∫⁻ r, ∫⁻ z, loss z ∂K.kernel (A u + b • r) ∂R := by
  change (∫⁻ z, loss z ∂commonMixtureKernel R
    (K.kernel.comap (fun p : V × U => A p.2 + b • p.1) (by fun_prop)) u) = _
  let L := K.kernel.comap (fun p : V × U => A p.2 + b • p.1) (by fun_prop)
  have hm := hloss.lintegral_kernel (κ := L)
  rw [commonMixtureKernel, Kernel.lintegral_comp _ _ _ hloss, Kernel.lintegral_prod _ _ _ hm,
    Kernel.const_apply, Kernel.id_apply]
  apply lintegral_congr
  intro r
  exact lintegral_dirac' u (hm.comp (measurable_prodMk_left (x := r)))

/-- Independent-residual averaging preserves the full extended risk. -/
theorem residualAverage_risk (K : ProfileKernel κ V Z) (A : U →L[ℝ] V)
    (hA : ∀ u v, dist (A u) (A v) ≤ dist u v)
    (R : Measure V) [IsProbabilityMeasure R] (b : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : Measure U) [SFinite P]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    profileRisk (K.residualAverage A hA R b hκ hκ1) P loss =
      profileRisk K ((P.prod R).map (fun p => A p.1 + b • p.2)) loss := by
  unfold profileRisk
  simp_rw [K.residualAverage_lintegral A hA R b hκ hκ1 _ loss hloss]
  rw [lintegral_map (Measurable.lintegral_kernel hloss) (by fun_prop)]
  have hm : Measurable (fun p : U × V => ∫⁻ z, loss z ∂K.kernel (A p.1 + b • p.2)) :=
    (hloss.lintegral_kernel (κ := K.kernel)).comp
      (show Measurable (fun p : U × V => A p.1 + b • p.2) by fun_prop)
  rw [lintegral_prod _ hm.aemeasurable]

/-- Reading out a contractive left inverse gives the reverse risk-preserving
extension whenever the residual is killed almost surely. -/
theorem pullback_residual_risk (L : ProfileKernel κ U Z)
    (A : U →L[ℝ] V) (T : V →L[ℝ] U)
    (hT : ∀ x y, dist (T x) (T y) ≤ dist x y)
    (hTA : ∀ u, T (A u) = u)
    (R : Measure V) [IsProbabilityMeasure R] (b : ℝ)
    (hR : ∀ᵐ r ∂R, T r = 0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : Measure U) [SFinite P] (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    profileRisk (L.pullback T T.measurable hκ hκ1 hT)
      ((P.prod R).map (fun p => A p.1 + b • p.2)) loss =
      profileRisk L P loss := by
  unfold profileRisk
  rw [lintegral_map (Measurable.lintegral_kernel hloss) (by fun_prop)]
  simp only [pullback_kernel_apply]
  have hm : Measurable (fun p : U × V => ∫⁻ z, loss z ∂L.kernel (T (A p.1 + b • p.2))) :=
    (hloss.lintegral_kernel (κ := L.kernel)).comp
      (show Measurable (fun p : U × V => T (A p.1 + b • p.2)) by fun_prop)
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro u
  calc
    (∫⁻ r, ∫⁻ z, loss z ∂L.kernel (T (A u + b • r)) ∂R) =
        ∫⁻ r, ∫⁻ z, loss z ∂L.kernel u ∂R := by
          apply lintegral_congr_ae
          filter_upwards [hR] with r hr
          rw [map_add, map_smul, hTA, hr, smul_zero, add_zero]
    _ = _ := by simp

end ProfileKernel

/-- Exact equivalence of the full ambient and reduced profile minimax values.
Both directions use actual kernels and preserve each parameter's risk. -/
theorem residualProfileMinimaxRisk_eq {Θ : Type*}
    (A : U →L[ℝ] V) (hA : ∀ u v, dist (A u) (A v) ≤ dist u v)
    (T : V →L[ℝ] U) (hT : ∀ x y, dist (T x) (T y) ≤ dist x y)
    (hTA : ∀ u, T (A u) = u)
    (R : Measure V) [IsProbabilityMeasure R] (b : ℝ)
    (hR : ∀ᵐ r ∂R, T r = 0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : Θ → ProbabilityMeasure U) (loss : Θ → Z → ℝ≥0∞)
    (hloss : ∀ θ, Measurable (loss θ)) :
    (⨅ K : ProfileKernel κ V Z, ⨆ θ,
      profileRisk K (((P θ : Measure U).prod R).map
        (fun p => A p.1 + b • p.2)) (loss θ)) =
      ⨅ L : ProfileKernel κ U Z, ⨆ θ, profileRisk L (P θ : Measure U) (loss θ) := by
  apply le_antisymm
  · refine le_iInf fun L => ?_
    refine iInf_le_of_le (L.pullback T T.measurable hκ hκ1 hT) ?_
    apply iSup_le
    intro θ
    rw [L.pullback_residual_risk A T hT hTA R b hR hκ hκ1 _ _ (hloss θ)]
    exact le_iSup (fun θ => profileRisk L (P θ : Measure U) (loss θ)) θ
  · refine le_iInf fun K => ?_
    refine iInf_le_of_le (K.residualAverage A hA R b hκ hκ1) ?_
    apply iSup_le
    intro θ
    rw [K.residualAverage_risk A hA R b hκ hκ1 _ _ (hloss θ)]
    apply le_iSup_of_le θ
    exact le_rfl

end FormalDP
