import FormalDP.Statistics.Scores.Transport.ConditionalScore
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Identifying a score by bounded measurable tests

At a fixed parameter it is enough to differentiate bounded expectations.
The resulting score is determined by the laws on any neighbourhood and
is projected by every parameter-independent Markov kernel. In particular
two dominated presentations of a randomized observation agree in Fisher
information without a common dominating measure for the presentations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {p : ℕ} {θ : E p}

/-- All bounded measurable test expectations have the directional derivative
given by their score moment. -/
def HasTestScoreAt (μ : E p → Measure X) (θ : E p) (s : Score (μ θ) p) : Prop :=
  ∀ (f : X → ℝ), Measurable f → ∀ C : ℝ, (∀ x, ‖f x‖ ≤ C) → ∀ a : E p,
    HasLineDerivAt ℝ (fun t => ∫ x, f x ∂μ t)
      (∫ x, f x * ⟪s.toFun x, a⟫ ∂μ θ) θ a

namespace HasTestScoreAt
variable {μ ν : E p → Measure X} {s : Score (μ θ) p} {t : Score (ν θ) p}

/-- Agreement of the local laws identifies all bounded test pairings. -/
theorem pairing (hs : HasTestScoreAt μ θ s) (ht : HasTestScoreAt ν θ t)
    (he : μ =ᶠ[𝓝 θ] ν) (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (a : E p) :
    (∫ x, f x * ⟪s.toFun x, a⟫ ∂μ θ) = ∫ x, f x * ⟪t.toFun x, a⟫ ∂ν θ := by
  apply (hs f hf C hC a).unique
  apply (ht f hf C hC a).congr_of_eventuallyEq
  filter_upwards [he] with x hx
  rw [hx]

/-- Indicators of measurable sets and coordinate tests suffice for uniqueness. -/
theorem unique [IsProbabilityMeasure (μ θ)] (hs : HasTestScoreAt μ θ s)
    (ht : HasTestScoreAt ν θ t) (he : μ =ᶠ[𝓝 θ] ν) :
    s.toFun =ᵐ[μ θ] t.toFun := by
  have hθ : μ θ = ν θ := he.eq_of_nhds
  letI : IsProbabilityMeasure (ν θ) := hθ ▸ inferInstanceAs (IsProbabilityMeasure (μ θ))
  have hi (j : Fin p) : (fun x => s.toFun x j) =ᵐ[μ θ] (fun x => t.toFun x j) := by
    have hm := (s.memLp.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ j)).integrable
      (by norm_num)
    have hn := (t.memLp.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ j)).integrable
      (by norm_num)
    simp only [EuclideanSpace.inner_basisFun_real] at hm hn
    have hn' : Integrable (fun x => t.toFun x j) (μ θ) := hθ.symm ▸ hn
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => hm.integrableOn) (fun _ _ _ => hn'.integrableOn)
    intro A hA _
    have h := hs.pairing ht he (A.indicator (fun _ => (1 : ℝ)))
      (measurable_const.indicator hA) 1
      (fun x => by by_cases hx : x ∈ A <;> simp [hx]) (EuclideanSpace.basisFun (Fin p) ℝ j)
    have hind (g : X → ℝ) : (fun x => A.indicator (fun _ => (1 : ℝ)) x * g x) =
        A.indicator g := by
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    simp only [EuclideanSpace.inner_basisFun_real, hind, integral_indicator hA] at h
    exact h.trans (congrArg (fun P : Measure X => ∫ x in A, t.toFun x j ∂P) hθ.symm)
  filter_upwards [eventually_all.mpr hi] with x hx
  exact PiLp.ext fun i => hx i

private theorem score_congr {P Q : Measure X} (s : Score P p) (t : Score Q p)
    (he : P = Q) (h : s.toFun =ᵐ[P] t.toFun) :
    fisherInformation s = fisherInformation t := by
  subst Q
  exact fisherInformation_congr_ae s t h

theorem fisher_eq [IsProbabilityMeasure (μ θ)] (hs : HasTestScoreAt μ θ s)
    (ht : HasTestScoreAt ν θ t) (he : μ =ᶠ[𝓝 θ] ν) :
    fisherInformation s = fisherInformation t :=
  score_congr s t he.eq_of_nhds (hs.unique ht he)

variable (K : Kernel X Y) [IsMarkovKernel K]

/-- Projection of a score through a kernel differentiates the actual
output law, including in the absence of an output density. -/
theorem kernel [∀ x, IsProbabilityMeasure (μ x)] (hs : HasTestScoreAt μ θ s) :
    HasTestScoreAt (fun x => K ∘ₘ μ x) θ (kernelScore s K) := by
  intro f hf C hC a
  let g (x : X) := ∫ y, f y ∂K x
  have hg : Measurable g := hf.stronglyMeasurable.integral_kernel.measurable
  have hb (x : X) : ‖g x‖ ≤ C := by
    simpa [g] using norm_integral_le_of_norm_le_const (μ := K x) (Eventually.of_forall hC)
  have hl (x : E p) : MemLp f 2 (K ∘ₘ μ x) :=
    MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have h₁ (x : E p) : ∫ y, f y ∂(K ∘ₘ μ x) = ∫ u, g u ∂μ x := by
    have h := (hl x).integrable (by norm_num)
    rw [Measure.comp_eq_comp_const_apply] at h ⊢
    exact Kernel.integral_comp h
  have h₂ : (∫ y, f y * ⟪(kernelScore s K).toFun y, a⟫ ∂(K ∘ₘ μ θ)) =
      ∫ x, g x * ⟪s.toFun x, a⟫ ∂μ θ := by
    have htest : MemLp (fun z : X × Y => f z.2) 2 (μ θ ⊗ₘ K) :=
      (hl θ).comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd _ _⟩
    have hin : MemLp (fun z : X × Y => ⟪s.toFun z.1, a⟫) 2 (μ θ ⊗ₘ K) :=
      (jointScore s K).memLp.inner_const a
    simp_rw [mul_comm (f _), mul_comm (g _)]
    rw [kernelScore_pairing s K a (hl θ), Measure.integral_compProd
      (integrable_product_of_memLp_two hin htest)]
    simp only [integral_const_mul, g]
  simp_rw [h₁, h₂]
  exact hs g hg C hb a


/-- Transfer a score through local equality of statistical experiments. -/
theorem exists_congr [IsProbabilityMeasure (μ θ)] [IsProbabilityMeasure (ν θ)]
    (hs : HasTestScoreAt μ θ s) (he : μ =ᶠ[𝓝 θ] ν) :
    ∃ r : Score (ν θ) p, HasTestScoreAt ν θ r ∧ r.toFun = s.toFun ∧
      fisherInformation r = fisherInformation s := by
  let r : Score (ν θ) p := {
    toFun := s.toFun
    memLp := by rw [← he.eq_of_nhds]; exact s.memLp
    centered := by rw [← he.eq_of_nhds]; exact s.centered }
  refine ⟨r, ?_, rfl, score_congr r s he.eq_of_nhds.symm (EventuallyEq.rfl)⟩
  intro f hf C hC a
  change HasLineDerivAt ℝ _ (∫ x, f x * ⟪s.toFun x, a⟫ ∂ν θ) θ a
  rw [← he.eq_of_nhds]
  apply (hs f hf C hC a).congr_of_eventuallyEq
  filter_upwards [he] with x hx
  rw [hx]

variable {Q : E p → Measure Y} {r : Score (Q θ) p} [∀ x, IsProbabilityMeasure (μ x)]

/-- The score-projection identity in Assumption 1(vii). The conditional
expectation is taken on the joint experiment of raw input and output. -/
theorem projection (hs : HasTestScoreAt μ θ s) (hr : HasTestScoreAt Q θ r)
    (he : (fun x => K ∘ₘ μ x) =ᶠ[𝓝 θ] Q) :
    r.toFun ∘ Prod.snd =ᵐ[μ θ ⊗ₘ K]
      (μ θ ⊗ₘ K)[s.toFun ∘ Prod.fst | MeasurableSpace.comap Prod.snd inferInstance] := by
  have hp : MeasurePreserving Prod.snd (μ θ ⊗ₘ K) (K ∘ₘ μ θ) :=
    ⟨measurable_snd, Measure.snd_compProd _ _⟩
  have h := hp.quasiMeasurePreserving.ae_eq ((hs.kernel K).unique hr he)
  exact h.symm.trans (Eventually.of_forall (congrFun (kernelScore_comp_snd s K)))

/-- The Fisher information of an independently described output experiment
is bounded in Loewner order by the raw Fisher operator. -/
theorem fisher_le [IsProbabilityMeasure (Q θ)]
    (hs : HasTestScoreAt μ θ s) (hr : HasTestScoreAt Q θ r)
    (he : (fun x => K ∘ₘ μ x) =ᶠ[𝓝 θ] Q) :
    LoewnerLE (fisherInformation r) (fisherInformation s) := by
  rw [← (hs.kernel K).fisher_eq hr he]
  exact kernelScore_fisher_le s K

end HasTestScoreAt
end FormalDP
end
