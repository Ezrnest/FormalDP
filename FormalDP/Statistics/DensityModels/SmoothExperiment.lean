import FormalDP.Statistics.DensityModels.RegularExperiment
import FormalDP.Statistics.DensityModels.ObservationDensity

/-!
# Smooth extensions of experiments and likelihoods at boundary points

The directional score of a regular experiment determines its full
gradient whenever an ambient derivative exists. Normalizing the raw
reference leaves the extension intact. With finite inputs this gives
an actual output likelihood and score projection at every parameter,
even when the parameter set has empty interior.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace RegularExperiment
variable {p : ℕ} {U : Set (E p)} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : RegularExperiment U X)

/-- The given extension is continuously differentiable in a
neighborhood of each parameter. No condition is imposed away from U. -/
def Smooth : Prop := ∀ θ ∈ U, ∀ x, ContDiffAt ℝ 1 (fun t => (M.density t x : ℝ)) θ

theorem independent_smooth {ι : Type*} [Fintype ι] {D : ι → Type*}
    [∀ i, MeasurableSpace (D i)] (F : ∀ i, RegularExperiment U (D i))
    (hf : ∀ i, (F i).Smooth) : (independent F).Smooth := by
  intro θ hθ x
  simp only [independent, NNReal.coe_prod]
  suffices hh : ∀ I : Finset ι, ContDiffAt ℝ 1
      (fun t => ∏ i ∈ I, ((F i).density t (x i) : ℝ)) θ from hh _
  classical
  intro I
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using
      (contDiffAt_const (c := (1:ℝ)) (x := θ) (𝕜 := ℝ) (n := 1))
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i θ hθ (x i)).mul ih

theorem density_gradient {θ} (hθ : θ ∈ U) (x : X)
    (hd : DifferentiableAt ℝ (fun t => (M.density t x : ℝ)) θ) :
    HasGradientAt (fun t => (M.density t x : ℝ))
      ((M.density θ x : ℝ) • (M.score θ).toFun x) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hd.hasFDerivAt using 1
  ext b
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  exact (M.deriv θ hθ x b).unique (hd.hasFDerivAt.hasLineDerivAt b)

theorem ref_nonzero : M.ref ≠ 0 := by
  intro h
  have he := (inferInstance : IsProbabilityMeasure (M.law 0)).measure_univ
  simp [← M.withDensity, h] at he

def normalized (t : E p) (x : X) := probabilityReferenceWeight M.ref x * M.density t x

theorem normalized_law (θ : E p) :
    M.ref.toFinite.withDensity (fun x => (M.normalized θ x : ℝ≥0∞)) = M.law θ :=
  (probabilityReference_density_law
    (M.measurable_density.comp measurable_prodMk_left).aemeasurable).trans (M.withDensity θ)

variable (h : M.Smooth)
include h

theorem normalized_gradient (θ) (hθ : θ ∈ U) (x : X) :
    HasGradientAt (fun t => (M.normalized t x : ℝ))
      ((M.normalized θ x : ℝ) • (M.score θ).toFun x) θ := by
  simp only [normalized, NNReal.coe_mul, hasGradientAt_iff_hasFDerivAt,
    mul_smul]
  rw [map_smulₛₗ, conj_trivial]
  exact (M.density_gradient hθ x ((h θ hθ x).differentiableAt one_ne_zero)).hasFDerivAt.const_mul _

def samplingDensity : SamplingDensity U M.law (fun t => (M.score t).toFun) where
  ref := M.ref.toFinite
  probability := by
    letI : NeZero M.ref := ⟨M.ref_nonzero⟩
    infer_instance
  density := M.normalized
  measurable := (probabilityReferenceWeight_measurable.comp measurable_snd).mul M.measurable_density
  law θ _ := M.normalized_law θ
  smooth x θ hθ := (contDiffAt_const.mul (h θ hθ x)).contDiffWithinAt
  score θ hθ := M.normalized_gradient h θ (interior_subset hθ)


omit h in
theorem density_integral (θ : E p) : ∫ x, (M.density θ x : ℝ) ∂M.ref = 1 := by
  have hm : Measurable (M.density θ) := M.measurable_density.comp measurable_prodMk_left
  have he := integral_withDensity_eq_integral_smul (μ := M.ref) hm (fun _ => (1:ℝ))
  rw [M.withDensity] at he
  simpa only [integral_const, probReal_univ, one_smul, NNReal.smul_def, smul_eq_mul, mul_one]
    using he.symm

/-- The interchange for the normalization follows from the actual
density gradient and the centered score at the same parameter. -/
theorem density_interchange {θ} (hθ : θ ∈ U) :
    HasGradientAt (fun t => ∫ x, (M.density t x : ℝ) ∂M.ref)
      (∫ x, gradient (fun t => (M.density t x : ℝ)) θ ∂M.ref) θ := by
  have hm : Measurable (M.density θ) := M.measurable_density.comp measurable_prodMk_left
  have he := integral_withDensity_eq_integral_smul (μ := M.ref) hm (M.score θ).toFun
  rw [M.withDensity, (M.score θ).centered] at he
  have hd (x) := (M.density_gradient hθ x ((h θ hθ x).differentiableAt one_ne_zero)).gradient
  simp only [NNReal.smul_def] at he
  simp only [M.density_integral, hd]
  rw [← he]
  exact hasGradientAt_const θ (1 : ℝ)

theorem log_gradient {θ} (hθ : θ ∈ U) :
    (M.score θ).toFun =ᵐ[M.law θ]
      fun x => gradient (fun t => Real.log (M.density t x : ℝ)) θ := by
  have hm : Measurable (M.density θ) := M.measurable_density.comp measurable_prodMk_left
  have ha : ∀ᵐ x ∂M.law θ, (M.density θ x : ℝ) ≠ 0 := by
    rw [← M.withDensity, ae_withDensity_iff hm.coe_nnreal_ennreal]
    exact Filter.Eventually.of_forall fun x hx => by exact_mod_cast hx
  filter_upwards [ha] with x hx
  have hh := (M.density_gradient hθ x ((h θ hθ x).differentiableAt one_ne_zero)).hasFDerivAt.log hx
  simp only [map_smulₛₗ, conj_trivial, inv_smul_smul₀ hx] at hh
  exact (show HasGradientAt _ ((M.score θ).toFun x) θ from hh).gradient.symm

section Site
variable {ι : Type*} {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (F : ∀ i, RegularExperiment U (D i)) (hf : ∀ i, (F i).Smooth)
omit h

/-- Recover the given densities as a heterogeneous dominated site,
without choosing any new versions at the boundary. -/
def site : DominatedSite U D where
  ref i := (F i).ref
  density i := (F i).density
  measurable i _ _ := (F i).measurable_density.comp measurable_prodMk_left
  probability i θ _ := by rw [(F i).withDensity]; infer_instance
  smooth i := Filter.Eventually.of_forall fun x θ hθ => (hf i θ hθ x).contDiffWithinAt
  interchange i _ hθ := (F i).density_interchange (hf i) (interior_subset hθ)

theorem site_recordLaw (θ) : (site F hf).recordLaw θ = fun i => (F i).law θ :=
  funext fun i => (F i).withDensity θ

variable [Fintype ι]

theorem site_law (θ) : (site F hf).law θ = (independent F).law θ :=
  congrArg Measure.pi (site_recordLaw F hf θ)

theorem site_score {θ} (hθ : θ ∈ U) :
    ((independent F).score θ).toFun =ᵐ[(independent F).law θ] (site F hf).gradientSum θ := by
  have he (i) := (measurePreserving_eval (fun j => (F j).law θ) i).quasiMeasurePreserving.ae_eq
    ((F i).log_gradient (hf i) hθ)
  filter_upwards [Filter.eventually_all.mpr he] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

theorem site_information {θ} (hθ : θ ∈ U) :
    (site F hf).information θ = fisherInformation ((independent F).score θ) := by
  rw [DominatedSite.information, site_law]
  exact (fisher_eq_scoreInformation _ (site_score F hf hθ)).symm

theorem site_finite {θ} (hθ : θ ∈ U) :
    FiniteFisher ((site F hf).law θ) ((site F hf).gradientSum θ) := by
  rw [site_law]
  have hs := ((independent F).score θ).memLp.ae_eq (site_score F hf hθ)
  intro j
  simpa only [EuclideanSpace.inner_basisFun_real] using
    (hs.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ j)).integrable_sq

end Site

variable [StandardBorelSpace X] [Finite X] (K : Kernel X Y) [IsMarkovKernel K]

/-- A fixed reference, a jointly measurable actual output density,
and the score projection at every point of the original set. -/
theorem finite_likelihood :
    ∃ (ν : Measure Y) (q : E p → Y → ℝ≥0),
      IsProbabilityMeasure ν ∧ Measurable (fun z : E p × Y => q z.1 z.2) ∧
      (∀ y, ContDiffOn ℝ 1 (fun t => (q t y : ℝ)) U) ∧
      ∀ θ ∈ U, ν.withDensity (fun y => (q θ y : ℝ≥0∞)) = (M.law θ).bind K ∧
        (∀ y, DifferentiableAt ℝ (fun t => (q t y : ℝ)) θ) ∧
        (fun z : X × Y => gradient (fun t => Real.log (q t z.2 : ℝ)) θ)
          =ᵐ[M.law θ ⊗ₘ K] (M.law θ ⊗ₘ K)[(M.score θ).toFun ∘ Prod.fst |
            MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›] := by
  let A := M.samplingDensity h
  letI : Nonempty X := nonempty_of_isProbabilityMeasure A.ref
  refine ⟨A.ref.bind K, A.outputDensity K, inferInstance, A.measurable_outputDensity K,
    A.finite_output_smooth K, fun θ hθ => ⟨A.output_law K hθ, fun y => ?_,
      A.finite_log_projection K hθ (M.normalized_gradient h θ hθ)⟩⟩
  exact (A.finite_output_gradient K
    (fun x => (M.normalized_gradient h θ hθ x).hasFDerivAt.differentiableAt) y).differentiableAt

end RegularExperiment
end FormalDP
end
