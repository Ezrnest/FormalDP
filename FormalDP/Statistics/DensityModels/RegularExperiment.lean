import FormalDP.Statistics.DensityModels.IndependentDensities
import FormalDP.Statistics.Scores.Independent

/-!
# Dominated experiments with directional scores

The parameter set specifies where differentiation is required. The laws
and centered scores are defined globally so they can be used as kernels
and measurable fields. In particular, bounded parameter models can use
any regular extension near the support of the prior.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP

/-- A raw experiment with a jointly measurable score and density. -/
structure RegularExperiment {p : ℕ} (U : Set (E p)) (Y : Type*) [MeasurableSpace Y] where
  ref : Measure Y
  [sigma : SigmaFinite ref]
  law : Kernel (E p) Y
  [markov : IsMarkovKernel law]
  score : ∀ θ, Score (law θ) p
  measurable_score : Measurable (fun z : E p × Y => (score z.1).toFun z.2)
  density : E p → Y → ℝ≥0
  measurable_density : Measurable (fun z : E p × Y => density z.1 z.2)
  withDensity : ∀ θ, ref.withDensity (fun y => (density θ y : ℝ≥0∞)) = law θ
  deriv : ∀ θ ∈ U, ∀ y b, HasLineDerivAt ℝ (fun x => (density x y : ℝ))
    ((density θ y : ℝ) * ⟪(score θ).toFun y, b⟫) θ b

attribute [instance] RegularExperiment.sigma RegularExperiment.markov

namespace RegularExperiment
variable {p : ℕ} {U : Set (E p)} {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (F : ∀ i, RegularExperiment U (X i))

/-- The probability kernel of independent experiments with a common parameter. -/
def piLaw : Kernel (E p) (∀ i, X i) :=
  ⟨fun θ => Measure.pi (fun i => (F i).law θ),
    measurable_pi_probability (fun θ i => (F i).law θ) (fun i => (F i).law.measurable)⟩

instance : IsMarkovKernel (piLaw F) :=
  ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => (F i).law θ)))⟩

/-- Finite independent records. Both record spaces and laws may differ. -/
def independent : RegularExperiment U (∀ i, X i) where
  ref := Measure.pi (fun i => (F i).ref)
  law := piLaw F
  score θ := independentScore (fun i => (F i).law θ) (fun i => (F i).score θ)
  measurable_score := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (F i).measurable_score.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  density θ y := ∏ i, (F i).density θ (y i)
  measurable_density := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact (F i).measurable_density.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  withDensity θ := (pi_nnreal_density (fun i => (F i).ref) (fun i => (F i).law θ)
    (fun i => (F i).density θ) (fun i => (F i).measurable_density.comp measurable_prodMk_left)
    (fun i => ((F i).withDensity θ).symm)).symm
  deriv θ hθ y b := by
    simp only [NNReal.coe_prod, independentScore, sum_inner]
    exact product_density_hasLineDeriv (fun i x => ((F i).density x (y i) : ℝ))
      (fun i => ⟪((F i).score θ).toFun (y i), b⟫) θ b
      (fun i => (F i).deriv θ hθ (y i) b)

theorem independent_fisher (θ) :
    fisherInformation ((independent F).score θ) = ∑ i, fisherInformation ((F i).score θ) :=
  independentScore_fisher (fun i => (F i).law θ) (fun i => (F i).score θ)

variable {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    (M : RegularExperiment U Y) (R : Measure W) [IsProbabilityMeasure R]

/-- Append an independent random seed without changing the raw score. -/
def withSeed : RegularExperiment U (Y × W) where
  ref := M.ref.prod R
  law := ⟨fun θ => (M.law θ).prod R, by
    have h : Measurable (fun θ => (M.law ×ₖ Kernel.const (E p) R) θ) :=
      (M.law ×ₖ Kernel.const (E p) R).measurable
    simpa only [Kernel.prod_apply, Kernel.const_apply] using h⟩
  markov := ⟨fun θ => (inferInstance : IsProbabilityMeasure ((M.law θ).prod R))⟩
  score θ := ⟨_, (M.score θ).memLp.comp_measurePreserving
    (measurePreserving_fst (ν := R)), by
      change (∫ z, (M.score θ).toFun z.1 ∂(M.law θ).prod R) = 0
      rw [integral_fun_fst, (M.score θ).centered, smul_zero]⟩
  measurable_score := M.measurable_score.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  density θ y := M.density θ y.1
  measurable_density := M.measurable_density.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  withDensity θ := by
    change _ = (M.law θ).prod R
    have hm : Measurable (M.density θ) := M.measurable_density.comp measurable_prodMk_left
    rw [← M.withDensity θ, prod_withDensity_left hm.coe_nnreal_ennreal]
  deriv θ hθ y b := M.deriv θ hθ y.1 b

theorem withSeed_fisher (θ) :
    fisherInformation ((M.withSeed R).score θ) = fisherInformation (M.score θ) := by
  rw [← secondMoment_score, ← secondMoment_score]
  exact secondMoment_comp_measurePreserving _ (M.score θ).memLp Prod.fst measurePreserving_fst

end RegularExperiment
end FormalDP
end
