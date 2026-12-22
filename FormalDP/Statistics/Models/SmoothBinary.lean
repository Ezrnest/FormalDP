import FormalDP.Statistics.Models.SignExperiment
import FormalDP.Statistics.DensityModels.SmoothExperiment

/-!
# Smooth extensions of binary observations

The sign model is locally affine on a strip containing the full closed
parameter range. Logistic comparisons are smooth on all of Euclidean
space. Both conclusions concern the actual probabilities used by the
experiments.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace FormalDP
variable {p : ℕ} {U : Set (E p)}
namespace BinaryExperiment

theorem smooth (a : E p → unitInterval) (v : E p → E p)
    (ha : Measurable (fun θ => (a θ : ℝ))) (hv : Measurable v)
    (hd : ∀ θ ∈ U, ∀ b, HasLineDerivAt ℝ (fun x => (a x : ℝ))
      ((a θ : ℝ) * (1 - (a θ : ℝ)) * ⟪v θ, b⟫) θ b)
    (hc : ∀ θ ∈ U, ContDiffAt ℝ 1 (fun t => (a t : ℝ)) θ) :
    (experiment a v ha hv hd).Smooth := by
  intro θ hθ y
  change ContDiffAt ℝ 1 (fun t => (mass (a t) y : ℝ)) θ
  cases y <;> simp only [mass, Bool.false_eq_true, ↓reduceIte,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  · exact contDiffAt_const.sub (hc θ hθ)
  · exact hc θ hθ

theorem logistic_smooth (u : E p) (U : Set (E p)) : (logistic u U).Smooth := by
  unfold logistic
  apply smooth
  intro θ _
  change ContDiffAt ℝ 1 (fun t => Real.exp ⟪u,t⟫ / (1 + Real.exp ⟪u,t⟫)) θ
  have he : ContDiffAt ℝ 1 (fun t => Real.exp ⟪u,t⟫) θ :=
    ((innerSL ℝ u).contDiff.contDiffAt).exp
  exact he.div (contDiffAt_const.add he) (by positivity)

end BinaryExperiment
namespace SignExperiment

theorem smooth (u : E p) (hu : ∀ θ ∈ U, |⟪u, θ⟫| ≤ 1/2) :
    (experiment u hu).Smooth := by
  unfold experiment
  apply BinaryExperiment.smooth
  intro θ hθ
  have hc : Continuous (fun t : E p => |⟪u,t⟫|) := by fun_prop
  have hh : ∀ᶠ t in 𝓝 θ, |⟪u,t⟫| < 3/4 :=
    hc.continuousAt.eventually (gt_mem_nhds ((hu θ hθ).trans_lt (by norm_num)))
  have he : (fun t => (success ⟪u,t⟫ : ℝ)) =ᶠ[𝓝 θ]
      fun t => (1 + ⟪u,t⟫) / 2 := by
    filter_upwards [hh] with t ht
    change (1 + clip ⟪u,t⟫) / 2 = _
    rw [clip_eq ht.le]
  have hs : ContDiffAt ℝ 1 (fun t => ⟪u,t⟫) θ := (innerSL ℝ u).contDiff.contDiffAt
  exact ((contDiffAt_const.add hs).div_const 2).congr_of_eventuallyEq he

end SignExperiment
end FormalDP
end
