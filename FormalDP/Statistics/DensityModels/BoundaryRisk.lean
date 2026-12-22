import FormalDP.Statistics.DensityModels.RegularExperiment
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Boundary risks for a dominated experiment

Directional differentiability gives continuity along each ray.
Fatou's lemma then allows unbounded losses and infinite risks.
No domination of the estimator by an integrable function is required.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP
namespace RegularExperiment

variable {p : ℕ} {U : Set (E p)} {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (F : RegularExperiment U X) (K : Kernel X G) [IsSFiniteKernel K]
    (L : E p → G → ℝ) (hm : ∀ θ, Measurable (L θ))

include hm in
private theorem integrate_loss (θ : E p) :
    (∫⁻ g, ENNReal.ofReal (L θ g) ∂(F.law θ).bind K) =
      ∫⁻ z, ENNReal.ofReal ((F.density θ z.1 : ℝ) * L θ z.2) ∂F.ref ⊗ₘ K := by
  have hd : Measurable (F.density θ) :=
    F.measurable_density.comp measurable_prodMk_left
  rw [Measure.lintegral_bind K.aemeasurable (hm θ).ennreal_ofReal.aemeasurable,
    ← F.withDensity θ,
    lintegral_withDensity_eq_lintegral_mul _ hd.coe_nnreal_ennreal
      (hm θ).ennreal_ofReal.lintegral_kernel,
    Measure.lintegral_compProd (f := fun z : X × G =>
      ENNReal.ofReal ((F.density θ z.1 : ℝ) * L θ z.2)) (((hd.coe_nnreal_real.comp measurable_fst).mul
      ((hm θ).comp measurable_snd)).ennreal_ofReal)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal, lintegral_const_mul _ (hm θ).ennreal_ofReal]

include hm in
/-- Lower semicontinuity of the risk along a ray in the parameter space. -/
theorem ray_risk_le_liminf {θ : E p} (hθ : θ ∈ U) (v : E p)
    (hc : ∀ g, ContinuousAt (fun t : ℝ => L (θ + t • v) g) 0) :
    (∫⁻ g, ENNReal.ofReal (L θ g) ∂(F.law θ).bind K) ≤
      liminf (fun t : ℝ => ∫⁻ g, ENNReal.ofReal (L (θ + t • v) g)
        ∂(F.law (θ + t • v)).bind K) (𝓝[>] 0) := by
  let f (ξ : E p) (z : X × G) := ENNReal.ofReal ((F.density ξ z.1 : ℝ) * L ξ z.2)
  have hf (ξ : E p) : Measurable (f ξ) := by
    have hd : Measurable (F.density ξ) := F.measurable_density.comp measurable_prodMk_left
    exact ((hd.coe_nnreal_real.comp measurable_fst).mul
      ((hm ξ).comp measurable_snd)).ennreal_ofReal
  simp_rw [F.integrate_loss K L hm]
  refine le_trans ?_ (lintegral_liminf_le (fun t => hf (θ + t • v)) (u := 𝓝[>] 0))
  apply lintegral_mono
  intro z
  have hd : ContinuousAt (fun t : ℝ => (F.density (θ + t • v) z.1 : ℝ)) 0 :=
    HasDerivAt.continuousAt (F.deriv θ hθ z.1 v)
  have h : ContinuousAt (fun t : ℝ => f (θ + t • v) z) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp (hd.mul (hc z.2))
  have he := (h.continuousWithinAt (s := Set.Ioi 0)).tendsto.liminf_eq
  simpa only [zero_smul,add_zero] using he.symm.le

include hm in
/-- Removing boundary points accessible by inward rays preserves
the worst-case risk of each individual decision rule. -/
theorem sup_risk_eq_of_rays {S : Set (E p)} (hS : S ⊆ U)
    (hr : ∀ θ ∈ U, ∃ v, ∀ᶠ t : ℝ in 𝓝[>] 0, θ + t • v ∈ S)
    (hc : ∀ g, Continuous (fun θ => L θ g)) :
    (⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (L θ g) ∂(F.law θ).bind K) =
      ⨆ θ ∈ S, ∫⁻ g, ENNReal.ofReal (L θ g) ∂(F.law θ).bind K := by
  refine le_antisymm (iSup₂_le fun θ hθ => ?_)
    (iSup₂_le fun θ hθ => le_iSup₂_of_le θ (hS hθ) le_rfl)
  obtain ⟨v,hv⟩ := hr θ hθ
  refine (F.ray_risk_le_liminf K L hm hθ v (fun g =>
    ((hc g).comp (show Continuous (fun t : ℝ => θ + t • v) by fun_prop)).continuousAt)).trans ?_
  refine liminf_le_of_le (h := fun a ha => ?_)
  obtain ⟨t,hat,ht⟩ := (ha.and hv).exists
  exact le_iSup₂_of_le _ ht hat

end RegularExperiment
end FormalDP
end
