import FormalDP.LinearAlgebra.WeightedL1
import FormalDP.Probability.HilbertAdditiveMoments
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Independent real coordinates in finite L¹ space

The product law, its actual marginals, its finite second moment, and its
mean are kept in the probability layer, without privacy assumptions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

/-- The actual independent product of scalar laws, represented in L¹ coordinates. -/
def coordinateL1ProductLaw {m : ℕ} (P : Fin m → ProbabilityMeasure ℝ) :
    ProbabilityMeasure (CoordinateL1 m) :=
  ⟨(Measure.pi (fun i => (P i : Measure ℝ))).map (WithLp.toLp 1),
    Measure.isProbabilityMeasure_map (by fun_prop)⟩

@[simp] theorem coordinateL1ProductLaw_coe {m : ℕ} (P : Fin m → ProbabilityMeasure ℝ) :
    (coordinateL1ProductLaw P : Measure (CoordinateL1 m)) =
      (Measure.pi (fun i => (P i : Measure ℝ))).map (WithLp.toLp 1) := rfl

/-- Each coordinate has precisely its supplied scalar law. -/
theorem coordinateL1ProductLaw_map_eval {m : ℕ}
    (P : Fin m → ProbabilityMeasure ℝ) (i : Fin m) :
    (coordinateL1ProductLaw P : Measure (CoordinateL1 m)).map (fun z => z i) = P i := by
  rw [coordinateL1ProductLaw_coe, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval (fun j => (P j : Measure ℝ)) i).map_eq

theorem coordinateL1ProductLaw_memLp_two {m : ℕ}
    (P : Fin m → ProbabilityMeasure ℝ)
    (hP : ∀ i, MemLp (fun x : ℝ => x) 2 (P i : Measure ℝ)) :
    MemLp (fun z : CoordinateL1 m => z) 2 (coordinateL1ProductLaw P : Measure (CoordinateL1 m)) := by
  rw [coordinateL1ProductLaw_coe]
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  apply memLp_piLp_iff.mpr
  intro i
  exact (hP i).comp_measurePreserving (measurePreserving_eval (fun j => (P j : Measure ℝ)) i)

theorem coordinateL1ProductLaw_finiteMoment {m : ℕ}
    (P : Fin m → ProbabilityMeasure ℝ)
    (hP : ∀ i, MemLp (fun x : ℝ => x) 2 (P i : Measure ℝ)) :
    probabilityMeasureNormSecondMoment (coordinateL1ProductLaw P) ≠ ∞ := by
  apply (normSecondMoment_ne_top_iff_integrable _).mpr
  exact (coordinateL1ProductLaw_memLp_two P hP).integrable_norm_pow'

/-- Centered scalar coordinates give a centered vector, including dimension zero. -/
theorem coordinateL1ProductLaw_centered {m : ℕ}
    (P : Fin m → ProbabilityMeasure ℝ)
    (hP : ∀ i, MemLp (fun x : ℝ => x) 2 (P i : Measure ℝ))
    (hmean : ∀ i, (∫ x : ℝ, x ∂(P i : Measure ℝ)) = 0) :
    (∫ z : CoordinateL1 m, z ∂(coordinateL1ProductLaw P : Measure (CoordinateL1 m))) = 0 := by
  apply PiLp.ext
  intro i
  rw [eval_integral_piLp (fun j =>
    (coordinateL1ProductLaw_memLp_two P hP).eval_piLp j |>.integrable (by norm_num))]
  have he := integral_map (μ := (coordinateL1ProductLaw P : Measure (CoordinateL1 m)))
    (φ := fun z : CoordinateL1 m => z i) (f := fun z : ℝ => z) (by fun_prop) (by fun_prop)
  rw [coordinateL1ProductLaw_map_eval] at he
  simpa only [PiLp.zero_apply, hmean] using he.symm

end FormalDP
