import FormalDP.Analysis.SetIntegralDerivative
import FormalDP.Statistics.Scores.TestDerivative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Log likelihood gradients from bounded test scores

A differentiable density at a single parameter identifies the
previously constructed test score there. Different representations
may use unrelated reference measures. Slice measurability on a
neighbourhood and differentiability almost surely under the central
law suffice, including when the support changes with the parameter.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
namespace HasTestScoreAt
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {p : ℕ} {θ : E p} {P : E p → Measure X} {s : Score (P θ) p}

/-- Local agreement of the laws suffices. -/
theorem density_derivative (hs : HasTestScoreAt P θ s) (ν : Measure X) (f : E p → X → ℝ≥0)
    (hl : ∀ᶠ t in 𝓝 θ, Measurable (f t) ∧ IsProbabilityMeasure (P t) ∧
      ν.withDensity (fun x => (f t x : ℝ≥0∞)) = P t) (a : E p) :
    ∀ᵐ x ∂ν, ∀ b, HasLineDerivAt ℝ (fun t => (f t x : ℝ)) b θ a →
      b = (f θ x : ℝ) * ⟪s.toFun x, a⟫ := by
  obtain ⟨hm,hp,he⟩ := hl.self_of_nhds
  letI := hp
  have hd := (s.memLp.inner_const (𝕜 := ℝ) a).integrable (by norm_num)
  let u := fun x => ⟪s.toFun x, a⟫
  change Integrable u (P θ) at hd
  rw [← he] at hd
  have hg := (integrable_withDensity_iff_integrable_coe_smul₀ hm.aemeasurable).mp hd
  have hu : Tendsto (fun u : ℝ => θ + u • a) (𝓝 0) (𝓝 θ) := by
    simpa using (show Continuous (fun u : ℝ => θ + u • a) by fun_prop).tendsto 0
  refine ae_deriv_of_setIntegral (f := fun u x => (f (θ + u • a) x : ℝ)) ?_ hg ?_
  · filter_upwards [hu.eventually hl] with u hu
    obtain ⟨hm',hp',he'⟩ := hu
    letI := hp'
    have h := integrable_const (μ := P (θ + u • a)) (1 : ℝ)
    rw [← he'] at h
    simpa only [smul_eq_mul, mul_one] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hm'.aemeasurable).mp h
  intro A hA
  have h := hs (A.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hA)
    1 (fun x => by by_cases hx : x ∈ A <;> simp [hx]) a
  have hc : (fun x => A.indicator (fun _ => (1 : ℝ)) x * ⟪s.toFun x, a⟫) =
      A.indicator (fun x => ⟪s.toFun x, a⟫) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hc, integral_indicator hA] at h
  have hd' : (∫ x in A, u x ∂P θ) = ∫ x in A, (f θ x : ℝ) * u x ∂ν := by
    rw [← he, setIntegral_withDensity_eq_setIntegral_smul hm _ hA]
    rfl
  rw [show (∫ x in A, ⟪s.toFun x, a⟫ ∂P θ) = _ from hd'] at h
  change HasLineDerivAt ℝ (fun t => ∫ x in A, (f t x : ℝ) ∂ν)
    (∫ x in A, (f θ x : ℝ) * u x ∂ν) θ a
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hl] with t ht
  rw [integral_indicator hA, ← ht.2.2, setIntegral_withDensity_eq_setIntegral_smul ht.1 _ hA]
  simp only [NNReal.smul_def, smul_eq_mul, mul_one]

/-- At every observation where the density is differentiable and
positive, its logarithmic gradient must equal the test score off a
single null set. -/
theorem hasGradientAt_log (hs : HasTestScoreAt P θ s) (ν : Measure X) (f : E p → X → ℝ≥0)
    (hl : ∀ᶠ t in 𝓝 θ, Measurable (f t) ∧ IsProbabilityMeasure (P t) ∧
      ν.withDensity (fun x => (f t x : ℝ≥0∞)) = P t)
    (hd : ∀ᵐ x ∂P θ, DifferentiableAt ℝ (fun t => (f t x : ℝ)) θ) :
    ∀ᵐ x ∂P θ, HasGradientAt (fun t => Real.log (f t x : ℝ)) (s.toFun x) θ := by
  obtain ⟨hm,_,he⟩ := hl.self_of_nhds
  let u := s.toFun
  change ∀ᵐ x ∂P θ, HasGradientAt (fun t => Real.log (f t x : ℝ)) (u x) θ
  rw [← he, ae_withDensity_iff hm.coe_nnreal_ennreal] at hd ⊢
  filter_upwards [hd, ae_all_iff.mpr (fun j =>
    hs.density_derivative ν f hl (EuclideanSpace.basisFun (Fin p) ℝ j))] with x hx hg hn
  have hfx := (hx hn).hasGradientAt
  have heq : gradient (fun t => (f t x : ℝ)) θ = (f θ x : ℝ) • s.toFun x := by
    refine PiLp.ext fun j => ?_
    have hj := hg j _ (hfx.hasFDerivAt.hasLineDerivAt (EuclideanSpace.basisFun (Fin p) ℝ j))
    simpa only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_basisFun_real,
      PiLp.smul_apply, smul_eq_mul] using hj
  have hz : (f θ x : ℝ) ≠ 0 := by exact_mod_cast hn
  have hh := hfx.hasFDerivAt.log hz
  simp only [heq, map_smulₛₗ, conj_trivial, inv_smul_smul₀ hz] at hh
  exact hh

variable (K : Kernel X Y) [IsMarkovKernel K] [∀ t, IsProbabilityMeasure (P t)]

/-- Identification of the literal gradient in the randomized experiment.
The output density need only represent its law on a neighbourhood. -/
theorem kernel_log_gradient (hs : HasTestScoreAt P θ s) (ν : Measure Y) (q : E p → Y → ℝ≥0)
    (hl : ∀ᶠ t in 𝓝 θ, Measurable (q t) ∧
      ν.withDensity (fun y => (q t y : ℝ≥0∞)) = (P t).bind K)
    (hd : ∀ᵐ y ∂(P θ).bind K, DifferentiableAt ℝ (fun t => (q t y : ℝ)) θ) :
    (fun y => gradient (fun t => Real.log (q t y : ℝ)) θ) =ᵐ[(P θ).bind K]
      (kernelScore s K).toFun :=
  ((hs.kernel K).hasGradientAt_log ν q
    (hl.mono fun _ ht => ⟨ht.1,inferInstance,ht.2⟩) hd).mono fun _ hy => hy.gradient

/-- The first equality in `eq:transcript-score-projection` of
Assumption 1(vii). Only the raw tests are differentiated. -/
theorem kernel_log_projection (hs : HasTestScoreAt P θ s) (ν : Measure Y) (q : E p → Y → ℝ≥0)
    (hl : ∀ᶠ t in 𝓝 θ, Measurable (q t) ∧
      ν.withDensity (fun y => (q t y : ℝ≥0∞)) = (P t).bind K)
    (hd : ∀ᵐ y ∂(P θ).bind K, DifferentiableAt ℝ (fun t => (q t y : ℝ)) θ) :
    (fun z : X × Y => gradient (fun t => Real.log (q t z.2 : ℝ)) θ) =ᵐ[P θ ⊗ₘ K]
      (P θ ⊗ₘ K)[s.toFun ∘ Prod.fst | MeasurableSpace.comap Prod.snd
        ‹MeasurableSpace Y›] := by
  have hp : MeasurePreserving Prod.snd (P θ ⊗ₘ K) ((P θ).bind K) :=
    ⟨measurable_snd, Measure.snd_compProd _ _⟩
  exact (hp.quasiMeasurePreserving.ae_eq (hs.kernel_log_gradient K ν q hl hd)).trans
    (Filter.EventuallyEq.of_eq (kernelScore_comp_snd s K))

end HasTestScoreAt
end FormalDP
end
