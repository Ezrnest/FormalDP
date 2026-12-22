import FormalDP.Statistics.DensityModels.LikelihoodEnvelope
import FormalDP.Statistics.Scores.TestDerivative

/-!
# Smooth experiments after a random observation

A likelihood envelope makes every bounded test differentiable, even at
a boundary point of the chosen parameter set. For experiments defined
on the entire parameter space, observing through a Markov kernel then
produces another regular experiment with its own likelihood envelope.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter
variable {p : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {U : Set (E p)} {M : RegularExperiment U X}

theorem HasC1Envelope.test {ν : Measure X} {g : E p → X → ℝ} (h : HasC1Envelope ν g)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    HasC1Envelope ν (fun t x => f x * g t x) := by
  refine ⟨(hf.comp measurable_snd).mul h.measurable,
    fun x => contDiff_const.mul (h.smooth x), fun n => ?_⟩
  obtain ⟨b,hi,hb⟩ := h.bounded n
  refine ⟨_,hi.const_mul C, fun x t ht => ?_⟩
  rw [norm_mul, fderiv_const_mul ((h.smooth x).differentiable one_ne_zero t),
    norm_smul, ← mul_add]
  exact mul_le_mul (hC x) (hb x t ht) (by positivity) ((norm_nonneg _).trans (hC x))

namespace RegularExperiment

/-- The directional raw derivative suffices for arbitrary bounded
tests on a finite sample space. This includes points on the boundary
and parameter values at which some atoms have zero mass. -/
theorem finite_testScore [Finite X] [MeasurableSingletonClass X] {θ} (hθ : θ ∈ U) :
    HasTestScoreAt M.law θ (M.score θ) := by
  letI := Fintype.ofFinite X
  have hw (t : E p) (x : X) :
      (M.law t).real {x} = (M.density t x : ℝ) * M.ref.real {x} := by
    rw [← M.withDensity t, Measure.real_def, withDensity_apply _ (measurableSet_singleton x),
      lintegral_singleton, ENNReal.toReal_mul, ENNReal.coe_toReal, Measure.real_def]
  intro f _ _ _ a
  simp only [HasLineDerivAt, integral_fintype Integrable.of_finite, hw, smul_eq_mul]
  refine HasDerivAt.fun_sum fun x _ => ?_
  have hd := M.deriv θ hθ x a
  unfold HasLineDerivAt at hd
  convert! (hd.mul_const (M.ref.real {x})).mul_const (f x) using 1
  ring

theorem Enveloped.testScore (h : M.Enveloped) {θ} (hθ : θ ∈ U) :
    HasTestScoreAt M.law θ (M.score θ) := by
  intro f hf C hC a
  let g (t : E p) (x : X) := f x * (M.density t x : ℝ)
  have he : HasC1Envelope M.ref g := HasC1Envelope.test h hf hC
  have hd := (he.integral_gradient θ).hasFDerivAt.hasLineDerivAt a
  have hm (t) : Measurable (M.density t) := M.measurable_density.comp measurable_prodMk_left
  have hi : Integrable (fun x => gradient (fun t => g t x) θ) M.ref := by
    obtain ⟨n,hn⟩ := exists_nat_ge ‖θ‖
    obtain ⟨b,hi,hb⟩ := he.bounded n
    refine hi.mono' (measurable_parameter_gradient g he.measurable (fun _ => θ) id
      measurable_const measurable_id
      (fun x => (he.smooth x).differentiable one_ne_zero θ)).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro x
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hb x θ hn)
  have hg (x) : gradient (fun t => g t x) θ =
      f x • ((M.density θ x : ℝ) • (M.score θ).toFun x) := by
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt, map_smulₛₗ, conj_trivial]
    exact (M.density_gradient hθ x
      ((h.smooth θ hθ x).differentiableAt one_ne_zero)).hasFDerivAt.const_mul (f x)
  have hs : ⟪∫ x, gradient (fun t => g t x) θ ∂M.ref, a⟫ =
      ∫ x, f x * ⟪(M.score θ).toFun x, a⟫ ∂M.law θ := by
    have heq := integral_withDensity_eq_integral_smul (μ := M.ref) (hm θ)
      (fun x => f x * ⟪(M.score θ).toFun x, a⟫)
    rw [M.withDensity] at heq
    rw [real_inner_comm, ← integral_inner hi, heq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hg, real_inner_comm]
    simp only [real_inner_smul_left, NNReal.smul_def, smul_eq_mul]
    ring
  rw [InnerProductSpace.toDual_apply_apply, hs] at hd
  apply hd.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [← M.withDensity t, integral_withDensity_eq_integral_smul (hm t)]
  simp only [g, NNReal.smul_def, smul_eq_mul, mul_comm (f _)]


variable [StandardBorelSpace X]
    (F : RegularExperiment (Set.univ : Set (E p)) X)
    (K : Kernel X Y) [IsMarkovKernel K]

/-- Every random observation gives another experiment. Its raw density
is the observed likelihood, and its score is the projection onto the
output. The output experiment can use any parameter subset. -/
theorem exists_observation (h : F.Enveloped) (V : Set (E p)) :
    ∃ G : RegularExperiment V Y, G.Enveloped ∧
      (∀ θ, G.law θ = (F.law θ).bind K) ∧
      ∀ θ, (G.score θ).toFun =ᵐ[(F.law θ).bind K] (kernelScore (F.score θ) K).toFun := by
  obtain ⟨ν,q,hν,hm,he,hs⟩ := enveloped_density h K
  let u (t : E p) (y : Y) := priorLogScore (fun w => q w y) t
  have hd (t : E p) (y : Y) : DifferentiableAt ℝ (fun w => (q w y : ℝ)) t :=
    (he.smooth y).differentiable one_ne_zero t
  have hu : Measurable (fun z : E p × Y => u z.1 z.2) :=
    hm.coe_nnreal_real.inv.smul (measurable_parameter_gradient
      (fun t y => (q t y : ℝ)) he.measurable Prod.fst Prod.snd
      measurable_fst measurable_snd (fun z => hd z.1 z.2))
  have ha (θ : E p) :
      u θ =ᵐ[(F.law θ).bind K] (kernelScore (F.score θ) K).toFun := by
    have hl := hs θ (Set.mem_univ _)
    have hq : ∀ᵐ y ∂(F.law θ).bind K, (q θ y : ℝ) ≠ 0 := by
      rw [← hl.1,ae_withDensity_iff ((show Measurable (q θ) from
        hm.comp measurable_prodMk_left).coe_nnreal_ennreal)]
      exact Eventually.of_forall fun _ hq => by exact_mod_cast hq
    have hk : (fun y => gradient (fun t => Real.log (q t y : ℝ)) θ) =ᵐ[(F.law θ).bind K]
        (kernelScore (F.score θ) K).toFun := by
      letI : Nonempty X := nonempty_of_isProbabilityMeasure (F.law θ)
      apply (ae_bind_snd_iff (F.law θ) K _).mpr
      filter_upwards [hl.2] with z hz
      exact hz.trans (congrFun (kernelScore_comp_snd (F.score θ) K) z).symm
    filter_upwards [hq,hk] with y hy hy'
    have hgrad : HasGradientAt (fun t => Real.log (q t y : ℝ)) (u θ y) θ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simp only [u,priorLogScore,map_smulₛₗ,conj_trivial]
      exact (hd θ y).hasGradientAt.hasFDerivAt.log hy
    exact hgrad.gradient.symm.trans hy'
  let G : RegularExperiment V Y :=
    { ref := ν
      law := K ∘ₖ F.law
      score := fun θ => ⟨u θ,(kernelScore (F.score θ) K).memLp.ae_eq (ha θ).symm,
        (integral_congr_ae (ha θ)).trans (kernelScore (F.score θ) K).centered⟩
      measurable_score := hu
      density := q
      measurable_density := hm
      withDensity := fun θ => (hs θ (Set.mem_univ _)).1
      deriv := by
        intro θ _ y a
        have hg := (hd θ y).hasGradientAt.hasFDerivAt.hasLineDerivAt a
        rw [InnerProductSpace.toDual_apply_apply,
          ← priorLogScore_mul_density (fun t => q t y) θ, real_inner_smul_left] at hg
        exact hg }
  exact ⟨G,he,fun _ => rfl,ha⟩

/-- Fisher information of an actual marginal experiment agrees with
the second moment of the projected score, including singular cases. -/
theorem observation_fisher (h : F.Enveloped) (V : Set (E p)) :
    ∃ G : RegularExperiment V Y, G.Enveloped ∧
      (∀ θ, G.law θ = (F.law θ).bind K) ∧
      (∀ θ, fisherInformation (G.score θ) = fisherInformation (kernelScore (F.score θ) K)) ∧
      ∀ θ, LoewnerLE (fisherInformation (G.score θ)) (fisherInformation (F.score θ)) := by
  obtain ⟨G,he,hl,hs⟩ := F.exists_observation K h V
  have ha {μ ν : Measure Y} (s : Score μ p) (t : Score ν p)
      (hm : μ = ν) (hst : s.toFun =ᵐ[ν] t.toFun) :
      fisherInformation s = fisherInformation t := by
    subst μ
    exact fisherInformation_congr_ae s t hst
  have hi (θ : E p) : fisherInformation (G.score θ) =
      fisherInformation (kernelScore (F.score θ) K) := ha _ _ (hl θ) (hs θ)
  refine ⟨G,he,hl,hi,fun θ => ?_⟩
  rw [hi]
  exact kernelScore_fisher_le _ _

/-- A deterministic measurable observation of a latent variable may
serve as the raw record for the next experiment. -/
theorem observed_map (h : F.Enveloped) (V : Set (E p))
    {f : X → Y} (hf : Measurable f) :
    ∃ G : RegularExperiment V Y, G.Enveloped ∧
      (∀ θ, G.law θ = (F.law θ).map f) ∧
      ∀ θ, LoewnerLE (fisherInformation (G.score θ)) (fisherInformation (F.score θ)) := by
  obtain ⟨G,he,hl,_,hi⟩ := F.observation_fisher (Kernel.deterministic f hf) h V
  exact ⟨G,he,fun θ => (hl θ).trans (Measure.deterministic_comp_eq_map hf),hi⟩

/-- If a second channel recovers the original experiment at every
parameter, both information inequalities are equalities. Only the laws
have to be recovered. The two channels need not be pointwise inverses. -/
theorem observed_recoverable (h : F.Enveloped) (L : Kernel Y X) [IsMarkovKernel L]
    (hr : ∀ θ, L ∘ₘ (K ∘ₘ F.law θ) = F.law θ) :
    ∃ G : RegularExperiment (Set.univ : Set (E p)) Y, G.Enveloped ∧
      (∀ θ, G.law θ = K ∘ₘ F.law θ) ∧
      ∀ θ, fisherInformation (G.score θ) = fisherInformation (F.score θ) := by
  obtain ⟨G,he,hl,_,hi⟩ := F.observation_fisher K h Set.univ
  refine ⟨G,he,hl,fun θ => ?_⟩
  have hj := (he.testScore (Set.mem_univ θ)).fisher_le L (h.testScore (Set.mem_univ θ))
    (Eventually.of_forall fun x => (congrArg (fun μ => L ∘ₘ μ) (hl x)).trans (hr x))
  refine selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (fisherInformation_selfAdjoint _) ?_
  intro b
  have hu := (hi θ).2 b
  have hv := hj.2 b
  rw [sub_apply,inner_sub_right] at hu hv
  exact le_antisymm (sub_nonneg.mp hu) (sub_nonneg.mp hv)

/-- A measurable observation with a measurable left inverse preserves
the likelihood envelope and the full Fisher matrix. -/
theorem observed_injection (h : F.Enveloped) {f : X → Y} {g : Y → X}
    (hf : Measurable f) (hg : Measurable g) (hi : Function.LeftInverse g f) :
    ∃ G : RegularExperiment (Set.univ : Set (E p)) Y, G.Enveloped ∧
      (∀ θ, G.law θ = (F.law θ).map f) ∧
      ∀ θ, fisherInformation (G.score θ) = fisherInformation (F.score θ) := by
  have hr (θ : E p) : Kernel.deterministic g hg ∘ₘ
      (Kernel.deterministic f hf ∘ₘ F.law θ) = F.law θ := by
    rw [Measure.deterministic_comp_eq_map hg,Measure.deterministic_comp_eq_map hf,
      Measure.map_map hg hf,hi.id,Measure.map_id]
  obtain ⟨G,he,hl,hu⟩ := F.observed_recoverable _ h _ hr
  exact ⟨G,he,fun θ => (hl θ).trans (Measure.deterministic_comp_eq_map hf),hu⟩

end RegularExperiment
end FormalDP
end
