import FormalDP.LinearAlgebra.Euclidean
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.IdentDistribIndep

/-!
# Uniform sphere directions and independent radial factors

The canonical sphere law is obtained by normalizing a standard Gaussian.
Positive dimension is required for its unit-sphere support statement. Rotation
invariance and independent signed scaling are proved as identities in law.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- Unit direction, with value zero at the origin. -/
def unitDirection (z : E p) : E p := ‖z‖⁻¹ • z

theorem unitDirection_measurable : Measurable (unitDirection (p := p)) :=
  measurable_norm.inv.smul measurable_id

theorem unitDirection_isometry (G : E p ≃ₗᵢ[ℝ] E p) (z : E p) :
    unitDirection (G z) = G (unitDirection z) := by simp [unitDirection]

theorem unitDirection_norm_of_ne_zero {z : E p} (hz : z ≠ 0) :
    ‖unitDirection z‖ = 1 := by
  simp [unitDirection, norm_smul, norm_ne_zero_iff.mpr hz]

theorem unitDirection_norm_le (z : E p) : ‖unitDirection z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, unitDirection]
  · exact (unitDirection_norm_of_ne_zero hz).le

theorem unitDirection_inner (z : E p) : ⟪z, unitDirection z⟫ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, unitDirection]
  rw [unitDirection, inner_smul_right, real_inner_self_eq_norm_sq]
  have hn := norm_ne_zero_iff.mpr hz
  field_simp

/-- Canonical uniform law on the unit sphere in positive dimension. -/
def uniformSphereLaw (p : ℕ) : Measure (E p) := (stdGaussian (E p)).map unitDirection

instance uniformSphereLaw_isProbability (p : ℕ) : IsProbabilityMeasure (uniformSphereLaw p) :=
  Measure.isProbabilityMeasure_map unitDirection_measurable.aemeasurable

theorem stdGaussian_zero_singleton (hp : 0 < p) : (stdGaussian (E p)) {0} = 0 := by
  let v := EuclideanSpace.basisFun (Fin p) ℝ ⟨0, hp⟩
  let L : StrongDual ℝ (E p) := innerSL ℝ v
  have hnorm : ‖L‖ = 1 := by simp [L, v]
  have he : (stdGaussian (E p)).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, hnorm]
    norm_num
  have hz : (stdGaussian (E p)).map L {0} = 0 := by
    rw [he]
    haveI := noAtoms_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (by norm_num)
    exact measure_singleton 0
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hz
  apply measure_mono_null _ hz
  intro z hz
  have hez : z = 0 := Set.mem_singleton_iff.mp hz
  simp [hez]

/-- The normalized Gaussian has unit norm almost surely, including p=1. -/
theorem uniformSphereLaw_norm_one (hp : 0 < p) :
    ∀ᵐ z ∂uniformSphereLaw p, ‖z‖ = 1 := by
  apply (ae_map_iff unitDirection_measurable.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)).mpr
  have hz : ∀ᵐ z ∂stdGaussian (E p), z ≠ 0 := by
    rw [ae_iff]
    simpa using stdGaussian_zero_singleton hp
  filter_upwards [hz] with z hz
  exact unitDirection_norm_of_ne_zero hz

/-- Rotation invariance follows from the actual Gaussian law. -/
theorem uniformSphereLaw_map_isometry (G : E p ≃ₗᵢ[ℝ] E p) :
    (uniformSphereLaw p).map G = uniformSphereLaw p := by
  unfold uniformSphereLaw
  rw [Measure.map_map G.continuous.measurable unitDirection_measurable]
  have he : G ∘ unitDirection = unitDirection ∘ G := by
    funext z
    exact (unitDirection_isometry G z).symm
  rw [he, ← Measure.map_map unitDirection_measurable G.continuous.measurable, stdGaussian_map]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Transfer the canonical rotation law to any sample-space realization. -/
theorem uniformSphere_identDistrib {U : X → E p} (hU : HasLaw U (uniformSphereLaw p) μ)
    (G : E p ≃ₗᵢ[ℝ] E p) : IdentDistrib U (fun x => G (U x)) μ μ := by
  refine ⟨hU.aemeasurable, G.continuous.measurable.comp_aemeasurable hU.aemeasurable, ?_⟩
  change μ.map U = μ.map (G ∘ U)
  rw [← AEMeasurable.map_map_of_aemeasurable G.continuous.measurable.aemeasurable hU.aemeasurable,
    hU.map_eq, uniformSphereLaw_map_isometry]

omit [IsProbabilityMeasure μ] in
theorem uniformSphere_norm_one {U : X → E p} (hU : HasLaw U (uniformSphereLaw p) μ)
    (hp : 0 < p) : ∀ᵐ x ∂μ, ‖U x‖ = 1 := by
  have hh := (HasLaw.id (μ := uniformSphereLaw p)).identDistrib hU
  exact hh.ae_snd (measurableSet_eq_fun measurable_norm measurable_const) (uniformSphereLaw_norm_one hp)

/-- An independent signed radius preserves spherical symmetry. Independence
is used for the joint law, so a radius-dependent sign needs no conditioning
version or a separate sign-independence assumption. -/
theorem independent_smul_uniformSphere_identDistrib {T : X → ℝ} {U : X → E p}
    (hT : AEMeasurable T μ) (hU : HasLaw U (uniformSphereLaw p) μ)
    (hInd : IndepFun T U μ) (G : E p ≃ₗᵢ[ℝ] E p) :
    IdentDistrib (fun x => T x • U x) (fun x => G (T x • U x)) μ μ := by
  have hu := uniformSphere_identDistrib hU G
  have hind : IndepFun T (fun x => G (U x)) μ := by
    simpa only [Function.comp_def, id_eq] using hInd.comp measurable_id G.continuous.measurable
  have hj := (IdentDistrib.refl hT).prodMk hu hInd hind
  have he := hj.comp (measurable_fst.smul measurable_snd : Measurable (fun z : ℝ × E p => z.1 • z.2))
  simpa only [Function.comp_def, map_smul] using he

/-- The manuscript's independent pair (A,R) supplies the required signed
radius T=A*R, without requiring independence between A and R. -/
theorem factorized_uniformSphere_identDistrib {A R : X → ℝ} {U : X → E p}
    (hA : AEMeasurable A μ) (hR : AEMeasurable R μ)
    (hU : HasLaw U (uniformSphereLaw p) μ)
    (hInd : IndepFun (fun x => (A x, R x)) U μ) (G : E p ≃ₗᵢ[ℝ] E p) :
    IdentDistrib (fun x => (A x*R x) • U x) (fun x => G ((A x*R x) • U x)) μ μ := by
  apply independent_smul_uniformSphere_identDistrib (hA.mul hR) hU _ G
  simpa only [Function.comp_def, id_eq] using
    hInd.comp (measurable_fst.mul measurable_snd) measurable_id

omit [IsProbabilityMeasure μ] in
/-- The true radius is |A|R for nonnegative R, also when either factor is zero. -/
theorem factorized_uniformSphere_norm {A R : X → ℝ} {U : X → E p}
    (hU : HasLaw U (uniformSphereLaw p) μ) (hp : 0 < p)
    (hR : ∀ᵐ x ∂μ, 0 ≤ R x) :
    ∀ᵐ x ∂μ, ‖(A x*R x) • U x‖ = |A x| * R x := by
  filter_upwards [uniformSphere_norm_one hU hp, hR] with x hx hr
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hx]

end FormalDP
