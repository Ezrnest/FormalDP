import FormalDP.Statistics.DensityModels.LocalLikelihood
import FormalDP.Statistics.Scores.TestDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating a local likelihood

An integrable envelope for the density gradient on a neighbourhood gives
differentiation under the integral for all bounded tests. Combined with
the local Fisher energy, this derives the raw and observed score identities
in Assumption 1 for dominated models.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
namespace LocalLikelihood
variable {p : ℕ} {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W] {U : Set (E p)}
    (M : LocalLikelihood U Y)

/-- A sufficient local condition for interchanging derivative and integral.
The envelope may depend on the parameter and on the observation space. -/
def Dominated : Prop :=
  ∀ θ ∈ U, ∃ V ∈ 𝓝 θ, ∃ g : Y → ℝ, Integrable g M.ref ∧
    ∀ᵐ y ∂M.ref, ∀ t ∈ V, ‖M.grad t y‖ ≤ g y

variable {M} (h : M.Dominated) {θ : E p}
include h

theorem Dominated.hasGradient (hθ : θ ∈ U) (f : Y → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    HasGradientAt (fun t => ∫ y, f y * (M.density t y : ℝ) ∂M.ref)
      (∫ y, f y • M.grad θ y ∂M.ref) θ := by
  obtain ⟨V,hV,g,hg,hb⟩ := h θ hθ
  let L : E p ≃L[ℝ] StrongDual ℝ (E p) := (InnerProductSpace.toDual ℝ (E p)).toContinuousLinearEquiv
  let D (t : E p) (y : Y) := L (f y • M.grad t y)
  have hi : Integrable (fun y => f y • M.grad θ y) M.ref :=
    (M.integrable_grad hθ).bdd_smul C hf.aestronglyMeasurable (Eventually.of_forall hC)
  change HasFDerivAt _ (L (∫ y, f y • M.grad θ y ∂M.ref)) θ
  rw [← L.integral_comp_comm (μ := M.ref) (fun y => f y • M.grad θ y)]
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D) (bound := fun y => C * g y)
    (inter_mem hV (M.open_domain.mem_nhds hθ))
  · exact Eventually.of_forall fun x =>
      (hf.mul (M.measurable_at x).coe_nnreal_real).aestronglyMeasurable
  · exact (M.integrable_density hθ).bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hC)
  · exact L.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable
  · filter_upwards [hb] with y hy t ht
    change ‖InnerProductSpace.toDual ℝ (E p) (f y • M.grad t y)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, norm_smul]
    exact mul_le_mul (hC y) (hy t ht.1) (norm_nonneg _) ((norm_nonneg _).trans (hC y))
  · exact hg.const_mul C
  · filter_upwards [M.diff] with y hy t ht
    change HasFDerivAt _ (L (f y • M.grad t y)) t
    rw [map_smul]
    exact (hy t ht.2).hasGradientAt.hasFDerivAt.const_mul (f y)

/-- The hypothesis on the normalizing constant follows by testing with one. -/
theorem Dominated.interchange : M.Interchange := by
  intro θ hθ
  simpa only [one_mul, one_smul] using h.hasGradient hθ (fun _ => 1) measurable_const 1
    (fun _ => by simp)

/-- The conditional-moment identity can now be checked at the level of
the original density and the bounded observation test. -/
theorem Dominated.hasTestScoreAt (hθ : θ ∈ U) :
    HasTestScoreAt M.kernel θ (M.score h.interchange θ) := by
  intro f hf C hC a
  have hd := (h.hasGradient hθ f hf C hC).hasFDerivAt.hasLineDerivAt a
  have hi : Integrable (fun y => f y • M.grad θ y) M.ref :=
    (M.integrable_grad hθ).bdd_smul C hf.aestronglyMeasurable (Eventually.of_forall hC)
  have he : ⟪∫ y, f y • M.grad θ y ∂M.ref, a⟫ =
      ∫ y, f y * ⟪(M.score h.interchange θ).toFun y, a⟫ ∂M.kernel θ := by
    change _ = ∫ y, f y * ⟪M.logScore θ y, a⟫ ∂M.kernel θ
    rw [real_inner_comm, ← integral_inner hi, M.kernel_eq hθ, law,
      integral_withDensity_eq_integral_smul (M.measurable_at θ)]
    apply integral_congr_ae
    filter_upwards [M.weighted_logScore hθ] with y hy
    change (M.density θ y : ℝ) • M.logScore θ y = M.grad θ y at hy
    rw [← hy, real_inner_comm]
    simp only [inner_smul_left, conj_trivial, NNReal.smul_def, smul_eq_mul]
    ring
  rw [InnerProductSpace.toDual_apply_apply, he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [M.open_domain.mem_nhds hθ] with x hx
  rw [M.kernel_eq hx, law, integral_withDensity_eq_integral_smul (M.measurable_at x)]
  simp only [NNReal.smul_def, smul_eq_mul, mul_comm (f _)]


variable {N : LocalLikelihood U W} (k : N.Dominated) (K : Kernel Y W) [IsMarkovKernel K]
    (he : ∀ t ∈ U, K ∘ₘ M.law t = N.law t)
include k he

omit h k [IsMarkovKernel K] in
private theorem kernels_eq (hθ : θ ∈ U) :
    (fun t => K ∘ₘ M.kernel t) =ᶠ[𝓝 θ] N.kernel := by
  filter_upwards [M.open_domain.mem_nhds hθ] with x hx
  rw [M.kernel_eq hx, N.kernel_eq hx, he x hx]

/-- The first identity of `eq:transcript-score-projection` written entirely
in terms of the two supplied densities and their original laws. -/
theorem Dominated.log_projection (hθ : θ ∈ U) :
    (fun z : Y × W => gradient (fun x => Real.log (N.density x z.2 : ℝ)) θ) =ᵐ[M.law θ ⊗ₘ K]
      (M.law θ ⊗ₘ K)[(fun z => gradient (fun x => Real.log (M.density x z.1 : ℝ)) θ) |
        MeasurableSpace.comap Prod.snd inferInstance] := by
  have hp := (h.hasTestScoreAt hθ).projection K (k.hasTestScoreAt hθ)
    (kernels_eq K he hθ)
  change N.logScore θ ∘ Prod.snd =ᵐ[M.kernel θ ⊗ₘ K]
    (M.kernel θ ⊗ₘ K)[M.logScore θ ∘ Prod.fst | MeasurableSpace.comap Prod.snd inferInstance] at hp
  rw [M.kernel_eq hθ] at hp
  letI : IsProbabilityMeasure (M.law θ) := M.probability θ hθ
  have hf : MeasurePreserving Prod.fst (M.law θ ⊗ₘ K) (M.law θ) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hs : MeasurePreserving Prod.snd (M.law θ ⊗ₘ K) (N.law θ) :=
    ⟨measurable_snd, (Measure.snd_compProd _ _).trans (he θ hθ)⟩
  exact (hs.quasiMeasurePreserving.ae_eq (N.experiment_score k.interchange hθ)).symm.trans
    (hp.trans (condExp_congr_ae (hf.quasiMeasurePreserving.ae_eq
      (M.experiment_score h.interchange hθ))))

/-- The entries of the second moment of the projected score agree with
the output Fisher integral, including when either matrix is singular. -/
theorem Dominated.projected_fisher (hθ : θ ∈ U) (i j : Fin p) :
    operatorMatrix p (fisherInformation (kernelScore (M.score h.interchange θ) K)) i j =
      ∫ y, N.grad θ y i * N.grad θ y j / (N.density θ y : ℝ) ∂N.ref := by
  rw [((h.hasTestScoreAt hθ).kernel K).fisher_eq (k.hasTestScoreAt hθ) (kernels_eq K he hθ)]
  exact N.experiment_fisher k.interchange hθ i j

end LocalLikelihood
end FormalDP
end
