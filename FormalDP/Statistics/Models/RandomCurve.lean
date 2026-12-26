import FormalDP.Statistics.Models.CosineLocation
import FormalDP.Statistics.Models.OrthonormalFeatures

/-!
# Random curves and discretely observed records

The mean is pointwise and has an L² representative. A single latent draw
is shared by all coordinates of a record. In the independent design the
locations are part of the private record. In the common design the fixed
grid is a parameter of the observation map.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP

structure RandomCurve {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  path : Ω → RegressionFunction μ
  joint : Measurable (fun z : Ω × X => (path z.1).eval z.2)
  mean : RegressionFunction μ
  integrable : ∀ x, Integrable (fun ω => (path ω).eval x) law
  mean_eq : ∀ x, (∫ ω, (path ω).eval x ∂law) = mean.eval x

attribute [instance] RandomCurve.meas RandomCurve.prob

namespace RandomCurve
open FeatureRegression CosinePrior

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p k : ℕ}

def admissible (S : Set (RegressionFunction μ)) (B : ℝ) : Set (RandomCurve μ) :=
  {P | P.mean ∈ S ∧ ∀ᵐ ω ∂P.law, ‖(P.path ω).toLp - P.mean.toLp‖ ≤ B}

def deterministic (f : RegressionFunction μ) : RandomCurve μ where
  Ω := Unit
  law := Measure.dirac ()
  path := fun _ => f
  joint := f.measurable.comp measurable_snd
  mean := f
  integrable _ := integrable_const _
  mean_eq _ := by simp

theorem deterministic_mem {S : Set (RegressionFunction μ)} {B : ℝ} (hB : 0 ≤ B)
    {f : RegressionFunction μ} (hf : f ∈ S) : deterministic f ∈ admissible S B :=
  ⟨hf,Filter.Eventually.of_forall fun _ => by simpa [deterministic] using hB⟩

variable (P : RandomCurve μ)

def privateRead (k : ℕ) (z : P.Ω × Dataset (X × E 1) k) : Dataset (X × E 1) k :=
  fun i => observe (P.path z.1).eval (z.2 i)

theorem privateRead_measurable (k : ℕ) : Measurable (P.privateRead k) := by
  refine Measurable.of_eval fun i => ?_
  have hi : Measurable (fun z : P.Ω × Dataset (X × E 1) k => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact hi.fst.prodMk ((response_measurable.comp
    (P.joint.comp (measurable_fst.prodMk hi.fst))).add hi.snd)

def independent (Q : Measure X) (k : ℕ) :=
  (P.law.prod (iidLaw (input Q 1) k)).map (P.privateRead k)

instance (Q : Measure X) [IsProbabilityMeasure Q] (k : ℕ) :
    IsProbabilityMeasure (P.independent Q k) :=
  (Measure.isProbabilityMeasure_map_iff (P.privateRead_measurable k).aemeasurable).mpr inferInstance

/-- Zero L² fluctuation gives an almost everywhere identity, separately
for almost every latent path. It gives no identity on a fixed grid. -/
theorem zero_variation {S : Set (RegressionFunction μ)} (h : P ∈ admissible S 0) :
    ∀ᵐ ω ∂P.law, (P.path ω).eval =ᵐ[μ] P.mean.eval := by
  filter_upwards [h.2] with ω hω
  exact ((P.path ω).memLp.toLp_eq_toLp_iff P.mean.memLp).mp
    (sub_eq_zero.mp (norm_le_zero_iff.mp hω))

/-- If the design is absolutely continuous, the random null set has
zero chance of affecting any of the k measurements. All measurement
locations are included in the observed distribution. -/
theorem independent_zero_variation {S : Set (RegressionFunction μ)} (h : P ∈ admissible S 0)
    {Q : Measure X} [IsProbabilityMeasure Q] (hQ : Q ≪ μ) (k : ℕ) :
    P.independent Q k = iidLaw (FeatureRegression.law Q 1 P.mean.eval) k := by
  let R := iidLaw (input Q 1) k
  let T (z : Dataset (X × E 1) k) (j : Fin k) := observe P.mean.eval (z j)
  have ht : Measurable T := Measurable.of_eval fun j =>
    (observe_measurable P.mean.measurable).comp (measurable_pi_apply j)
  have ha (j : Fin k) : ∀ᵐ z ∂P.law.prod R, (P.path z.1).eval (z.2 j).1 =
      P.mean.eval (z.2 j).1 := by
    have hm : Measurable (fun z : P.Ω × Dataset (X × E 1) k => (z.2 j).1) :=
      ((measurable_pi_apply j).comp measurable_snd).fst
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (P.joint.comp (measurable_fst.prodMk hm)) (P.mean.measurable.comp hm))).mpr ?_
    filter_upwards [P.zero_variation h] with ω hω
    have hp : MeasurePreserving (fun z : Dataset (X × E 1) k => (z j).1) R Q :=
      measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin k => input Q 1) j)
    exact hp.quasiMeasurePreserving.ae (hQ.ae_le hω)
  have he : P.privateRead k =ᵐ[P.law.prod R] (T ∘ Prod.snd) := by
    filter_upwards [ae_all_iff.mpr ha] with z hz
    funext j
    simp [privateRead,T,observe,hz j]
  have hs : MeasurePreserving Prod.snd (P.law.prod R) R := measurePreserving_snd
  refine (Measure.map_congr he).trans ?_
  rw [← Measure.map_map ht measurable_snd,hs.map_eq]
  exact iidLaw_map (input Q 1) k _ (observe_measurable P.mean.measurable)

def noise (k : ℕ) := iidLaw (gaussianLocationLaw (0 : E 1) 1) k

instance (k : ℕ) : IsProbabilityMeasure (noise k) := by unfold noise; infer_instance

def gridRead (t : Fin k → X) (z : P.Ω × Dataset (E 1) k) : Dataset (E 1) k :=
  fun i => response ((P.path z.1).eval (t i)) + z.2 i

theorem gridRead_measurable (t : Fin k → X) : Measurable (P.gridRead t) := by
  refine Measurable.of_eval fun i => ?_
  exact (response_measurable.comp (P.joint.comp (measurable_fst.prodMk measurable_const))).add
    ((measurable_pi_apply i).comp measurable_snd)

def common (t : Fin k → X) := (P.law.prod (noise k)).map (P.gridRead t)

instance (t : Fin k → X) : IsProbabilityMeasure (P.common t) :=
  (Measure.isProbabilityMeasure_map_iff (P.gridRead_measurable t).aemeasurable).mpr inferInstance

theorem common_eq {f g : RegressionFunction μ} {t : Fin k → X}
    (h : ∀ i, f.eval (t i) = g.eval (t i)) :
    (deterministic f).common t = (deterministic g).common t := by
  have he : (deterministic f).gridRead t = (deterministic g).gridRead t := by
    funext z i
    exact congrArg (fun y => response y + z.2 i) (h i)
  unfold common
  rw [he]
  rfl

variable (V : OrthonormalFeatures μ p) {a B : ℝ} (ha : 0 < a)

/-- A bounded additive perturbation in a finite orthonormal system. -/
def perturbed (ha : 0 < a) (θ : E p) : RandomCurve μ :=
  letI := probability p ha
  have hi₀ : Integrable (fun η => η) (prior p a) :=
    (CosineLocation.memLp p ha).integrable (by norm_num)
  have hi : Integrable (fun η => θ + η) (prior p a) := (integrable_const θ).add hi₀
  { Ω := E p
    law := prior p a
    path := fun η => V.regression (θ + η)
    joint := (continuous_fst.inner continuous_snd).measurable.comp
      ((V.measurable.comp measurable_snd).prodMk (measurable_const.add measurable_fst))
    mean := V.regression θ
    integrable := fun x => hi.const_inner (V.v x)
    mean_eq := fun x => by
      change (∫ η, ⟪V.v x, θ + η⟫ ∂prior p a) = ⟪V.v x, θ⟫
      rw [integral_inner hi, integral_add (integrable_const θ) hi₀]
      simp [CosineLocation.centered p ha] }

theorem perturbed_mean (θ : E p) : (perturbed V ha θ).mean = V.regression θ := rfl

theorem perturbed_mem {S : Set (RegressionFunction μ)} (hB : 0 ≤ B) (hb : p * a^2 ≤ B^2)
    {θ : E p} (hθ : V.regression θ ∈ S) : perturbed V ha θ ∈ admissible S B := by
  refine ⟨hθ,?_⟩
  change ∀ᵐ η ∂prior p a, ‖(V.regression (θ + η)).toLp - (V.regression θ).toLp‖ ≤ B
  filter_upwards [CosineLocation.ae_cube p ha] with η hη
  rw [V.toLp_regression, V.toLp_regression, map_add, add_sub_cancel_left, V.norm_synthesis]
  exact (sq_le_sq₀ (norm_nonneg _) hB).mp ((norm_sq_le p a hη).trans hb)

end RandomCurve
end FormalDP
end
