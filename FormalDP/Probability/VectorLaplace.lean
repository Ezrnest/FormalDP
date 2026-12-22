import FormalDP.Probability.ProfileNoise
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Independent centered Laplace vectors

Actual finite product noise for `lem:finite-dimensional-profile-noise`.
Scales may vanish: those coordinates are deterministic, and dimension zero
is the unique empty vector. Privacy is proved separately.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP

/-- A centered scalar Laplace variable is square integrable for every scale,
including the zero-scale Dirac law. -/
theorem laplaceLocationLaw_zero_memLp_two (b : ℝ) :
    MemLp (fun x : ℝ => x) 2 (laplaceLocationLaw 0 b) := by
  rw [laplaceLocationLaw]
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  have hs : MemLp (fun x : ℝ => x) 2 standardLaplaceLaw :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr standardLaplaceLaw_integrable_sq
  simpa [Function.comp_def] using hs.const_mul b

/-- The product of the coordinate Laplace laws, represented in Euclidean space. -/
def vectorLaplaceLaw {m : ℕ} (b : Fin m → ℝ) : Measure (E m) :=
  (Measure.pi (fun i => laplaceLocationLaw 0 (b i))).map (WithLp.toLp 2)

instance vectorLaplaceLaw_probability {m : ℕ} (b : Fin m → ℝ) :
    IsProbabilityMeasure (vectorLaplaceLaw b) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem vectorLaplaceLaw_memLp_two {m : ℕ} (b : Fin m → ℝ) :
    MemLp (fun z : E m => z) 2 (vectorLaplaceLaw b) := by
  rw [vectorLaplaceLaw]
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  apply memLp_piLp_iff.mpr
  intro i
  exact (laplaceLocationLaw_zero_memLp_two (b i)).comp_measurePreserving
    (measurePreserving_eval (fun j => laplaceLocationLaw 0 (b j)) i)

/-- Every finite Laplace product has finite fourth moment, including zero
scales and dimension zero. This supplies the noise moment for private pilots. -/
theorem vectorLaplaceLaw_memLp_four {m : ℕ} (b : Fin m → ℝ) :
    MemLp (fun z : E m => z) 4 (vectorLaplaceLaw b) := by
  rw [vectorLaplaceLaw]
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  apply memLp_piLp_iff.mpr
  intro i
  have hs : MemLp (fun x : ℝ => x) 4 (laplaceLocationLaw 0 (b i)) := by
    apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).mp
    simpa [Real.rpow_natCast, Real.norm_eq_abs, sub_zero, ← abs_pow] using
      (laplaceLocationLaw_integrable_centered_fourth 0 (b i)).norm
  exact hs.comp_measurePreserving
    (measurePreserving_eval (fun j => laplaceLocationLaw 0 (b j)) i)

theorem vectorLaplaceLaw_centered {m : ℕ} (b : Fin m → ℝ) :
    (∫ z : E m, z ∂vectorLaplaceLaw b) = 0 := by
  ext i
  rw [eval_integral_piLp (fun j => (vectorLaplaceLaw_memLp_two b).eval_piLp j |>.integrable (by norm_num))]
  rw [vectorLaplaceLaw, integral_map (by fun_prop) (by fun_prop)]
  change (∫ z : Fin m → ℝ, z i ∂Measure.pi (fun j => laplaceLocationLaw 0 (b j))) = 0
  calc
    _ = ∫ x : ℝ, x ∂(Measure.pi (fun j => laplaceLocationLaw 0 (b j))).map (fun z => z i) :=
      (integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)).symm
    _ = ∫ x : ℝ, x ∂laplaceLocationLaw 0 (b i) := by
      rw [(measurePreserving_eval (fun j => laplaceLocationLaw 0 (b j)) i).map_eq]
    _ = 0 := by simpa using laplaceLocationLaw_centered_integral 0 (b i)

/-- Independent coordinates packaged with their actual centering and L² proof. -/
def vectorLaplaceNoise {m : ℕ} (b : Fin m → ℝ) : FiniteDimensionalCenteredNoise m where
  law := vectorLaplaceLaw b
  probability := inferInstance
  memLp_two := vectorLaplaceLaw_memLp_two b
  centered := vectorLaplaceLaw_centered b

theorem vectorLaplaceNoise_fourthMoment_ne_top {m : ℕ} (b : Fin m → ℝ) :
    (vectorLaplaceNoise b).fourthMoment ≠ ⊤ := by
  have h := (vectorLaplaceLaw_memLp_four b).integrable_norm_pow'
  change (∫⁻ z : E m, ENNReal.ofReal (‖z‖ ^ 4) ∂vectorLaplaceLaw b) ≠ ⊤
  rw [← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall (by intro z; positivity))]
  exact ENNReal.ofReal_ne_top

/-- Translation of the same centered vector is exactly the product of the
coordinate location laws; no positive-scale assumption is needed. -/
theorem vectorLaplaceNoise_translatedLaw {m : ℕ} (b : Fin m → ℝ) (a : E m) :
    (vectorLaplaceNoise b).translatedLaw a =
      (Measure.pi (fun i => laplaceLocationLaw (a i) (b i))).map (WithLp.toLp 2) := by
  rw [FiniteDimensionalCenteredNoise.translatedLaw]
  change ((Measure.pi (fun i => laplaceLocationLaw 0 (b i))).map (WithLp.toLp 2)).map
    (fun z => a + z) = _
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hcoord (i : Fin m) :
      (laplaceLocationLaw 0 (b i)).map (fun z => a i + z) = laplaceLocationLaw (a i) (b i) := by
    rw [laplaceLocationLaw, laplaceLocationLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    simp
  rw [← show (Measure.pi (fun i => laplaceLocationLaw 0 (b i))).map
      (fun z i => a i + z i) = Measure.pi (fun i => laplaceLocationLaw (a i) (b i)) by
    rw [Measure.pi_map_pi (fun i => by fun_prop)]
    simp only [hcoord]]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- Actual coordinate energy, including deterministic zero-scale coordinates. -/
theorem vectorLaplaceLaw_coordinate_secondMoment {m : ℕ} (b : Fin m → ℝ) (i : Fin m) :
    (∫ z : E m, (z i) ^ 2 ∂vectorLaplaceLaw b) = 2 * b i ^ 2 := by
  rw [vectorLaplaceLaw, integral_map (by fun_prop) (by fun_prop)]
  change (∫ z : Fin m → ℝ, (z i) ^ 2 ∂Measure.pi (fun j => laplaceLocationLaw 0 (b j))) = _
  calc
    _ = ∫ x : ℝ, x ^ 2 ∂(Measure.pi (fun j => laplaceLocationLaw 0 (b j))).map
        (fun z => z i) := (integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)).symm
    _ = ∫ x : ℝ, x ^ 2 ∂laplaceLocationLaw 0 (b i) := by
      rw [(measurePreserving_eval (fun j => laplaceLocationLaw 0 (b j)) i).map_eq]
    _ = _ := by simpa only [sub_zero] using laplaceLocationLaw_centered_secondMoment 0 (b i)

/-- The same product noise has its exact finite second moment. -/
theorem vectorLaplaceNoise_secondMoment {m : ℕ} (b : Fin m → ℝ) :
    (vectorLaplaceNoise b).secondMoment = ∑ i : Fin m, 2 * b i ^ 2 := by
  rw [FiniteDimensionalCenteredNoise.secondMoment_eq_sum_directional]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [FiniteDimensionalCenteredNoise.directionalSecondMoment,
    EuclideanSpace.inner_basisFun_real, vectorLaplaceNoise] using
    vectorLaplaceLaw_coordinate_secondMoment b i

/-- A single fixed product of standard Laplace variables realizes all location
and scale parameters, including vanishing and negative scales. -/
theorem vectorLaplaceNoise_translatedLaw_eq_standard_map {m : ℕ}
    (b : Fin m → ℝ) (a : E m) :
    (vectorLaplaceNoise b).translatedLaw a =
      (Measure.pi (fun _ : Fin m => standardLaplaceLaw)).map
        (fun z => a + WithLp.toLp 2 (fun i => b i * z i)) := by
  rw [vectorLaplaceNoise_translatedLaw]
  have he : Measure.pi (fun i => laplaceLocationLaw (a i) (b i)) =
      (Measure.pi (fun _ : Fin m => standardLaplaceLaw)).map
        (fun z i => a i + b i * z i) := by
    symm
    exact Measure.pi_map_pi (μ := fun _ : Fin m => standardLaplaceLaw)
      (f := fun i x => a i + b i * x) (fun i => by fun_prop)
  rw [he, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- A jointly measurable family of actual Laplace releases. The parameter may
be a private pilot's output; no kernel-selection certificate is required. -/
def vectorLaplaceLocationKernel {T : Type*} [MeasurableSpace T] {m : ℕ}
    (a : T → E m) (b : T → Fin m → ℝ) (_ha : Measurable a) (_hb : Measurable b) :
    Kernel T (E m) :=
  (Kernel.id ×ₖ Kernel.const T (Measure.pi (fun _ : Fin m => standardLaplaceLaw))).map
    (fun tz : T × (Fin m → ℝ) => a tz.1 + WithLp.toLp 2 (fun i => b tz.1 i * tz.2 i))

instance vectorLaplaceLocationKernel_isMarkov {T : Type*} [MeasurableSpace T] {m : ℕ}
    (a : T → E m) (b : T → Fin m → ℝ) (ha : Measurable a) (hb : Measurable b) :
    IsMarkovKernel (vectorLaplaceLocationKernel a b ha hb) := by
  unfold vectorLaplaceLocationKernel
  apply Kernel.IsMarkovKernel.map
  exact (ha.comp measurable_fst).add
    ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
      (measurable_pi_lambda _ (fun i =>
        ((measurable_pi_apply i).comp (hb.comp measurable_fst)).mul
          ((measurable_pi_apply i).comp measurable_snd))))

theorem vectorLaplaceLocationKernel_apply {T : Type*} [MeasurableSpace T] {m : ℕ}
    (a : T → E m) (b : T → Fin m → ℝ) (ha : Measurable a) (hb : Measurable b) (t : T) :
    vectorLaplaceLocationKernel a b ha hb t = (vectorLaplaceNoise (b t)).translatedLaw (a t) := by
  have hm : Measurable (fun tz : T × (Fin m → ℝ) =>
      a tz.1 + WithLp.toLp 2 (fun i => b tz.1 i * tz.2 i)) :=
    (ha.comp measurable_fst).add
      ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
        (measurable_pi_lambda _ (fun i =>
          ((measurable_pi_apply i).comp (hb.comp measurable_fst)).mul
            ((measurable_pi_apply i).comp measurable_snd))))
  rw [vectorLaplaceLocationKernel, Kernel.map_apply _ hm, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [Measure.map_map hm (by fun_prop), vectorLaplaceNoise_translatedLaw_eq_standard_map]
  rfl

end FormalDP
