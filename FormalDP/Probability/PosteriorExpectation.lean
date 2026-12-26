import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.Posterior
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Conditional expectations on the observed space

Use a regular posterior to move an almost sure assertion about the
output between the joint and marginal laws. The assertion itself
need not be measurable. This permits scores specified only by an
almost sure equality on the joint law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]

theorem posterior_eq_condDistrib : K†μ = condDistrib Prod.fst Prod.snd (μ ⊗ₘ K) := by
  rw [condDistrib, posterior]
  rfl

theorem ae_bind_snd_iff (p : Y → Prop) :
    (∀ᵐ y ∂μ.bind K, p y) ↔ (∀ᵐ z ∂μ ⊗ₘ K, p z.2) := by
  constructor
  · intro h
    exact ae_of_ae_map measurable_snd.aemeasurable
      (show ∀ᵐ y ∂(μ ⊗ₘ K).map Prod.snd, p y from by
        rw [← Measure.snd, Measure.snd_compProd]; exact h)
  intro h
  have hh : ∀ᵐ z ∂(K ∘ₘ μ) ⊗ₘ K†μ, p z.1 := by
    rw [compProd_posterior_eq_map_swap]
    have e : MeasurableEmbedding (Prod.swap : X × Y → Y × X) :=
      MeasurableEquiv.prodComm.measurableEmbedding
    rw [e.ae_map_iff]
    exact h
  filter_upwards [Measure.ae_ae_of_ae_compProd hh] with y hy
  exact hy.exists.choose_spec

theorem ae_posterior_of_ae {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ y ∂μ.bind K, ∀ᵐ x ∂(K†μ) y, p x := by
  apply Measure.ae_ae_of_ae_comp
  rw [posterior_comp_self]
  exact hp

variable {B : Type*} [NormedAddCommGroup B] {u : X → B}

theorem integrable_posterior_ae (hu : Integrable u μ) :
    ∀ᵐ y ∂μ.bind K, Integrable u ((K†μ) y) := by
  apply Measure.ae_integrable_of_integrable_comp
  rw [posterior_comp_self]
  exact hu

private theorem swap_integrable (hu : Integrable u μ) :
    Integrable (fun z : Y × X => u z.2) ((μ ⊗ₘ K).map Prod.swap) := by
  rw [← compProd_posterior_eq_map_swap]
  have hv : Integrable u (K†μ ∘ₘ K ∘ₘ μ) := by rw [posterior_comp_self]; exact hu
  exact (Measure.integrable_compProd_snd_iff hv.aestronglyMeasurable).mpr hv

variable [NormedSpace ℝ B]

theorem integrable_posterior_integral (hu : Integrable u μ) :
    Integrable (fun y => ∫ x, u x ∂(K†μ) y) (μ.bind K) := by
  rw [show μ.bind K = (μ ⊗ₘ K).map Prod.snd from (Measure.snd_compProd μ K).symm]
  rw [posterior_eq_condDistrib]
  exact Integrable.integral_condDistrib_map (X := Prod.snd) (Y := Prod.fst)
    (f := fun z : Y × X => u z.2) measurable_snd.aemeasurable measurable_fst.aemeasurable (swap_integrable μ K hu)

variable [CompleteSpace B]

theorem condExp_eq_posterior (hu : Integrable u μ) :
    (μ ⊗ₘ K)[u ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›] =ᵐ[μ ⊗ₘ K]
      fun z => ∫ x, u x ∂(K†μ) z.2 := by
  rw [posterior_eq_condDistrib]
  exact condExp_prod_ae_eq_integral_condDistrib' (f := fun z : Y × X => u z.2)
    measurable_snd measurable_fst.aemeasurable (swap_integrable μ K hu)

theorem setIntegral_posterior (hu : Integrable u μ) {A : Set Y} (hA : MeasurableSet A) :
    (∫ y in A, ∫ x, u x ∂(K†μ) y ∂μ.bind K) =
      ∫ z in Prod.snd ⁻¹' A, u z.1 ∂μ ⊗ₘ K := by
  have hi := integrable_posterior_integral μ K hu
  rw [show μ.bind K = (μ ⊗ₘ K).map Prod.snd from (Measure.snd_compProd μ K).symm] at hi ⊢
  rw [setIntegral_map hA hi.aestronglyMeasurable measurable_snd.aemeasurable]
  refine (setIntegral_congr_ae (measurable_snd hA) ?_).trans
    (setIntegral_condExp measurable_snd.comap_le (f := u ∘ Prod.fst) ?_ ⟨A,hA,rfl⟩)
  · filter_upwards [condExp_eq_posterior μ K hu] with z hz _ using hz.symm
  · exact (show Integrable u ((μ ⊗ₘ K).map Prod.fst) from by
      rw [← Measure.fst, Measure.fst_compProd]; exact hu).comp_measurable measurable_fst

/-- The joint score identity fixes the estimator on the actual
output marginal, with no measurability premise on the estimator. -/
theorem eq_posterior_iff (hu : Integrable u μ) (t : Y → B) :
    (t =ᵐ[μ.bind K] fun y => ∫ x, u x ∂(K†μ) y) ↔
      t ∘ Prod.snd =ᵐ[μ ⊗ₘ K]
        (μ ⊗ₘ K)[u ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›] := by
  rw [Filter.EventuallyEq, ae_bind_snd_iff μ K]
  exact ⟨fun h => Filter.EventuallyEq.trans h (condExp_eq_posterior μ K hu).symm,
    fun h => h.trans (condExp_eq_posterior μ K hu)⟩

/-- Integrability on the output space follows even if the given
conditional expectation has no prescribed measurable representative. -/
theorem integrable_of_condExp_eq {v : X × Y → B} {t : Y → B}
    (ht : t ∘ Prod.snd =ᵐ[μ ⊗ₘ K]
      (μ ⊗ₘ K)[v | MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›]) :
    Integrable t (μ.bind K) := by
  obtain ⟨g,hg,he⟩ := (stronglyMeasurable_condExp (μ := μ ⊗ₘ K)
    (m := MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›) (f := v)).exists_eq_measurable_comp
  rw [he] at ht
  have ht' : t =ᵐ[μ.bind K] g := (ae_bind_snd_iff μ K (fun y => t y = g y)).mpr ht
  refine Integrable.congr ((Measure.integrable_compProd_snd_iff (κ := K)
    (μ := μ) hg.aestronglyMeasurable).mp ?_) ht'.symm
  change Integrable (g ∘ Prod.snd) (μ ⊗ₘ K)
  rw [← he]
  exact integrable_condExp

end FormalDP
end
