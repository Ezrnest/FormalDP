import FormalDP.Statistics.VanTrees.Moments
import FormalDP.Statistics.DensityModels.RegularSubmodel

/-!
# Local likelihoods and regular experiments

A common dominating measure and an almost everywhere differentiable family
suffice on an open parameter neighbourhood. We remove one common null set
of observations and freeze the experiment at an interior point off that
neighbourhood. On the given domain the laws and log scores are unchanged.

The score is derived from the density. A finite gradient energy gives the
second moment and differentiation of the normalizing integral gives its
mean. No positive lower bound on the density is needed.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
open scoped Classical
variable {p : ℕ} {Y : Type*} [MeasurableSpace Y] {U : Set (E p)}

/-- Joint measurability of the parameter gradient at differentiability
points. The observation space needs no topology. -/
theorem measurable_parameter_gradient {A : Type*} [MeasurableSpace A]
    (f : E p → Y → ℝ) (hf : Measurable (fun z : E p × Y => f z.1 z.2))
    (x : A → E p) (y : A → Y) (hx : Measurable x) (hy : Measurable y)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => f t (y a)) (x a)) :
    Measurable (fun a => gradient (fun t => f t (y a)) (x a)) := by
  let g (a : A) := gradient (fun t => f t (y a)) (x a)
  change Measurable (fun a => WithLp.toLp 2 (fun i : Fin p => g a i))
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => ?_)
  let b := EuclideanSpace.basisFun (Fin p) ℝ i
  let h (t : ℝ) (a : A) := t⁻¹ • (f (x a + t • b) (y a) - f (x a) (y a))
  refine measurable_of_tendsto_metrizable' (f := h) (𝓝[≠] (0 : ℝ)) (fun t =>
    measurable_const.fun_smul ((hf.comp ((hx.fun_add measurable_const).prodMk hy)).fun_sub
      (hf.comp (hx.prodMk hy)))) (tendsto_pi_nhds.mpr fun a => ?_)
  have ha : HasDerivAt (fun t : ℝ => f (x a + t • b) (y a)) (g a i) 0 := by
    simpa only [HasLineDerivAt, InnerProductSpace.toDual_apply_apply, b, EuclideanSpace.inner_basisFun_real, g]
      using (hd a).hasGradientAt.hasFDerivAt.hasLineDerivAt b
  simpa only [zero_add, zero_smul, add_zero, h] using ha.tendsto_slope_zero

/-- A raw density on a neighbourhood, with the finite local Fisher energy
of Assumption 1(i)–(iii). Values off the neighbourhood are unrestricted. -/
structure LocalLikelihood (U : Set (E p)) (Y : Type*) [MeasurableSpace Y] where
  ref : Measure Y
  [sigma : SigmaFinite ref]
  open_domain : IsOpen U
  anchor : U
  density : E p → Y → ℝ≥0
  measurable : Measurable (fun z : E p × Y => density z.1 z.2)
  probability : ∀ θ ∈ U, IsProbabilityMeasure (ref.withDensity (fun y => (density θ y : ℝ≥0∞)))
  diff : ∀ᵐ y ∂ref, ∀ θ ∈ U, DifferentiableAt ℝ (fun x => (density x y : ℝ)) θ
  energy : ∀ θ ∈ U, Integrable (fun y =>
    ‖gradient (fun x => (density x y : ℝ)) θ‖^2 / (density θ y : ℝ)) ref

attribute [instance] LocalLikelihood.sigma

namespace LocalLikelihood
variable (M : LocalLikelihood U Y)

def law (θ : E p) := M.ref.withDensity (fun y => (M.density θ y : ℝ≥0∞))

def grad (θ : E p) (y : Y) := gradient (fun x => (M.density x y : ℝ)) θ

/-- Differentiation under the integral for the normalizing constant. -/
def Interchange : Prop := ∀ θ ∈ U,
  HasGradientAt (fun x => ∫ y, (M.density x y : ℝ) ∂M.ref)
    (∫ y, M.grad θ y ∂M.ref) θ

theorem measurable_at (θ : E p) : Measurable (M.density θ) :=
  M.measurable.comp measurable_prodMk_left

theorem integral_density {θ : E p} (hθ : θ ∈ U) :
    ∫ y, (M.density θ y : ℝ) ∂M.ref = 1 := by
  letI := M.probability θ hθ
  have h := integral_withDensity_eq_integral_smul (μ := M.ref)
    (M.measurable_at θ) (fun _ => (1 : ℝ))
  simpa only [integral_const, probReal_univ, one_smul, NNReal.smul_def, smul_eq_mul, mul_one]
    using h.symm

theorem integrable_density {θ : E p} (hθ : θ ∈ U) :
    Integrable (fun y => (M.density θ y : ℝ)) M.ref := by
  letI := M.probability θ hθ
  have h := (integrable_withDensity_iff_integrable_coe_smul₀
    (μ := M.ref) (M.measurable_at θ).aemeasurable).mp (integrable_const (1 : ℝ))
  simpa only [smul_eq_mul, mul_one] using h

theorem integral_grad (hi : M.Interchange) {θ : E p} (hθ : θ ∈ U) :
    ∫ y, M.grad θ y ∂M.ref = 0 := by
  have h : (fun x => ∫ y, (M.density x y : ℝ) ∂M.ref) =ᶠ[𝓝 θ] (fun _ => (1 : ℝ)) :=
    (eventually_mem_set.mpr (M.open_domain.mem_nhds hθ)).mono fun _ hx => M.integral_density hx
  exact (hi θ hθ).unique ((hasGradientAt_const θ (1 : ℝ)).congr_of_eventuallyEq h)


private def bad := toMeasurable M.ref
  {y | ¬ ∀ θ ∈ U, DifferentiableAt ℝ (fun x => (M.density x y : ℝ)) θ}

private theorem bad_null : M.ref M.bad = 0 := by
  rw [bad, measure_toMeasurable]
  exact ae_iff.mp M.diff

/-- A version differentiable at every observation on the domain. -/
def version (θ : E p) (y : Y) := if y ∈ M.bad then 0 else M.density θ y

theorem version_ae : ∀ᵐ y ∂M.ref, (fun θ => M.version θ y) = (fun θ => M.density θ y) := by
  have he : ∀ᵐ y ∂M.ref, y ∉ M.bad := ae_iff.mpr (by simpa using M.bad_null)
  filter_upwards [he] with y hy
  exact funext fun _ => ite_eq_right hy

theorem measurable_version : Measurable (fun z : E p × Y => M.version z.1 z.2) :=
  Measurable.ite (measurable_snd (measurableSet_toMeasurable M.ref _))
    measurable_const M.measurable

theorem version_diff {θ : E p} (hθ : θ ∈ U) (y : Y) :
    DifferentiableAt ℝ (fun x => (M.version x y : ℝ)) θ := by
  by_cases hy : y ∈ M.bad
  · simp only [version, ite_eq_left hy]
    exact differentiableAt_const _
  simp only [version, ite_eq_right hy]
  by_contra hn
  exact hy (subset_toMeasurable M.ref _ fun h => hn (h θ hθ))

/-- A single interior experiment supplies all values away from the domain. -/
def parameter (θ : E p) : E p := if θ ∈ U then θ else M.anchor.val

theorem parameter_mem (θ : E p) : M.parameter θ ∈ U := by
  unfold parameter
  split
  · assumption
  · exact M.anchor.property

theorem parameter_eq {θ : E p} (hθ : θ ∈ U) : M.parameter θ = θ := ite_eq_left hθ

theorem measurable_parameter : Measurable M.parameter :=
  Measurable.ite M.open_domain.measurableSet measurable_id measurable_const

def logScore (θ : E p) (y : Y) : E p :=
  priorLogScore (fun x => M.version x y) (M.parameter θ)

theorem measurable_logScore : Measurable (fun z : E p × Y => M.logScore z.1 z.2) := by
  have hm : Measurable (fun z : E p × Y => M.parameter z.1) :=
    M.measurable_parameter.comp measurable_fst
  exact ((M.measurable_version.comp (hm.prodMk measurable_snd)).coe_nnreal_real.inv).smul
    (measurable_parameter_gradient (fun θ y => (M.version θ y : ℝ))
      M.measurable_version.coe_nnreal_real _ _ hm measurable_snd
      (fun z => M.version_diff (M.parameter_mem z.1) z.2))

theorem logScore_ae {θ : E p} (hθ : θ ∈ U) :
    ∀ᵐ y ∂M.ref, M.logScore θ y = (M.density θ y : ℝ)⁻¹ • M.grad θ y := by
  filter_upwards [M.version_ae] with y hy
  rw [logScore, M.parameter_eq hθ, hy]
  rfl

theorem weighted_logScore {θ : E p} (hθ : θ ∈ U) :
    (fun y => (M.density θ y : ℝ) • M.logScore θ y) =ᵐ[M.ref] M.grad θ := by
  filter_upwards [M.logScore_ae hθ] with y hy
  rw [hy]
  exact priorLogScore_mul_density (fun x => M.density x y) θ

theorem logScore_memLp {θ : E p} (hθ : θ ∈ U) : MemLp (M.logScore θ) 2 (M.law θ) := by
  have hm := M.measurable_logScore.comp (measurable_prodMk_left (x := θ) (β := Y))
  simp only [Function.comp_def] at hm
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  apply (integrable_withDensity_iff_integrable_coe_smul₀ (M.measurable_at θ).aemeasurable).mpr
  apply (M.energy θ hθ).congr
  filter_upwards [M.logScore_ae hθ] with y hy
  simp only [hy, smul_eq_mul]
  exact (priorLogScore_energy (fun x => M.density x y) θ).symm

theorem integrable_grad {θ : E p} (hθ : θ ∈ U) : Integrable (M.grad θ) M.ref := by
  letI : IsProbabilityMeasure (M.law θ) := M.probability θ hθ
  exact ((integrable_withDensity_iff_integrable_coe_smul₀ (M.measurable_at θ).aemeasurable).mp
    ((M.logScore_memLp hθ).integrable (by norm_num))).congr (M.weighted_logScore hθ)

theorem centered (hi : M.Interchange) {θ : E p} (hθ : θ ∈ U) :
    ∫ y, M.logScore θ y ∂M.law θ = 0 := by
  rw [law, integral_withDensity_eq_integral_smul (M.measurable_at θ)]
  exact (integral_congr_ae (M.weighted_logScore hθ)).trans (M.integral_grad hi hθ)


/-- The selected score is the actual gradient of the log likelihood at
almost every observation under the sampling law. -/
theorem hasGradientAt_log {θ : E p} (hθ : θ ∈ U) :
    ∀ᵐ y ∂M.law θ, HasGradientAt (fun x => Real.log (M.density x y : ℝ)) (M.logScore θ y) θ := by
  apply (ae_withDensity_iff (M.measurable_at θ).coe_nnreal_ennreal).mpr
  filter_upwards [M.diff, M.logScore_ae hθ] with y hd he hy
  have hn : (M.density θ y : ℝ) ≠ 0 := by exact_mod_cast hy
  rw [he]
  change HasFDerivAt _ (InnerProductSpace.toDual ℝ (E p)
    ((M.density θ y : ℝ)⁻¹ • M.grad θ y)) θ
  simp only [map_smulₛₗ, conj_trivial]
  exact (hd θ hθ).hasGradientAt.hasFDerivAt.log hn

theorem version_hasGradient {θ : E p} (hθ : θ ∈ U) (y : Y) :
    HasGradientAt (fun x => (M.version (M.parameter x) y : ℝ))
      ((M.version (M.parameter θ) y : ℝ) • M.logScore θ y) θ := by
  rw [logScore, M.parameter_eq hθ, priorLogScore_mul_density (fun x => M.version x y) θ]
  apply (M.version_diff hθ y).hasGradientAt.congr_of_eventuallyEq
  filter_upwards [M.open_domain.mem_nhds hθ] with x hx
  rw [M.parameter_eq hx]

/-- Globally measurable kernel, equal to the original experiment on the domain. -/
def kernel : Kernel (E p) Y :=
  ⟨fun θ => M.law (M.parameter θ),
    (measurable_of_density (ν := M.ref) M.law M.density M.measurable
      (fun _ => rfl)).comp M.measurable_parameter⟩

instance : IsMarkovKernel M.kernel := ⟨fun θ => M.probability _ (M.parameter_mem θ)⟩

theorem kernel_eq {θ : E p} (hθ : θ ∈ U) : M.kernel θ = M.law θ :=
  congrArg M.law (M.parameter_eq hθ)

def score (hi : M.Interchange) (θ : E p) : Score (M.kernel θ) p where
  toFun := M.logScore θ
  memLp := by
    have h := M.logScore_memLp (M.parameter_mem θ)
    have he : M.logScore (M.parameter θ) = M.logScore θ := by
      funext y
      simp only [logScore, M.parameter_eq (M.parameter_mem θ)]
    rw [he] at h
    exact h
  centered := by
    have h := M.centered hi (M.parameter_mem θ)
    simp only [logScore, M.parameter_eq (M.parameter_mem θ)] at h
    exact h

/-- Raw input to van Trees, with no supplied score or global model. -/
def experiment (hi : M.Interchange) : RegularExperiment U Y where
  ref := M.ref
  law := M.kernel
  score := M.score hi
  measurable_score := M.measurable_logScore
  density θ := M.version (M.parameter θ)
  measurable_density := M.measurable_version.comp
    ((M.measurable_parameter.comp measurable_fst).prodMk measurable_snd)
  withDensity θ := by
    apply withDensity_congr_ae
    filter_upwards [M.version_ae] with y hy
    exact congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) (congrFun hy (M.parameter θ))
  deriv θ hθ y b := by
    simpa only [score, InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial]
      using (M.version_hasGradient hθ y).hasFDerivAt.hasLineDerivAt b

theorem experiment_law (hi : M.Interchange) {θ : E p} (hθ : θ ∈ U) :
    (M.experiment hi).law θ = M.ref.withDensity (fun y => (M.density θ y : ℝ≥0∞)) :=
  M.kernel_eq hθ

theorem experiment_score (hi : M.Interchange) {θ : E p} (hθ : θ ∈ U) :
    ((M.experiment hi).score θ).toFun =ᵐ[M.law θ]
      fun y => gradient (fun x => Real.log (M.density x y : ℝ)) θ :=
  (M.hasGradientAt_log hθ).mono fun _ h => h.gradient.symm

/-- The actual raw Fisher entries expressed using only derivatives of
the original density. Zero-density points contribute zero. -/
theorem experiment_fisher (hi : M.Interchange) {θ : E p} (hθ : θ ∈ U) (i j : Fin p) :
    operatorMatrix p (fisherInformation ((M.experiment hi).score θ)) i j =
      ∫ y, M.grad θ y i * M.grad θ y j / (M.density θ y : ℝ) ∂M.ref := by
  rw [← secondMoment_score, secondMoment_matrix_apply]
  change (∫ y, M.logScore θ y i * M.logScore θ y j ∂M.kernel θ) = _
  rw [M.kernel_eq hθ, law, integral_withDensity_eq_integral_smul (M.measurable_at θ)]
  apply integral_congr_ae
  filter_upwards [M.logScore_ae hθ] with y hy
  simp only [hy, NNReal.smul_def, smul_eq_mul, PiLp.smul_apply]
  by_cases hz : (M.density θ y : ℝ) = 0
  · simp [hz]
  · field_simp

end LocalLikelihood
end FormalDP
end
