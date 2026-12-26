import FormalDP.Analysis.VectorSobolev
import FormalDP.Statistics.Models.SobolevDifferences
import FormalDP.Statistics.Models.SobolevWeak

/-!
# Regression classes defined by in-domain differences in all directions

Use the smallest integer order strictly greater than the smoothness.
The coefficient ball obtained here has a constant independent of d.
For smoothness strictly between zero and one it is the very same
function class as the intrinsic Sobolev–Slobodeckij ball.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace Sobolev
open TrigonometricSystem

variable {d m p : ℕ} {α R : ℝ}

def planeVectors (j : Fin p ↪ (Fin d → ℕ)) (x : Box d) : E p :=
  WithLp.toLp 2 fun r => planeWave (j r) 0 x

theorem planeVectors_continuous (j : Fin p ↪ (Fin d → ℕ)) : Continuous (planeVectors j) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r => planeWave_continuous (j r) 0)

def planeFeatures (hd : 0 < d) (j : Fin p ↪ (Fin d → ℕ)) : OrthonormalFeatures (uniform d) p where
  v := planeVectors j
  measurable := (planeVectors_continuous j).measurable
  memLp := (planeVectors_continuous j).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  orthonormal r t := by
    change (∫ x, planeWave (j r) 0 x * planeWave (j t) 0 x ∂uniform d) = _
    simp only [planeWave_orthogonal hd, j.injective.eq_iff]

theorem eval_planeFeatures (hd : 0 < d) (j : Fin p ↪ (Fin d → ℕ)) (θ : E p) :
    ((planeFeatures hd j).regression θ).eval = planeSeries j 0 θ := by
  funext x
  change ⟪planeVectors j x, θ⟫ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rfl

def vectorBall (d : ℕ) (α R : ℝ) : Set (RegressionFunction (uniform d)) :=
  {f | (d / (2 : ℝ) < α → Continuous f.eval) ∧
    vectorNormSq (order α) α f.eval ≤ ENNReal.ofReal (R^2)}

theorem vectorBall_eq_weakBall (d : ℕ) (hα : 0 < α) (hα' : α < 1) (R : ℝ) :
    vectorBall d α R = weakBall d α R := by
  ext f
  simp only [vectorBall, weakBall, Set.mem_setOf, order, remainder, Nat.floor_eq_zero.mpr hα',
    Nat.cast_zero,sub_zero,Nat.zero_add,vectorNormSq,vectorSeminorm_one α f.measurable]
  have he (D : List (Fin d) → Box d → ℝ) :
      weakNormSq 0 α D = (∫⁻ x, ENNReal.ofReal ((D [] x)^2) ∂uniform d) + gagliardo α (D []) := by
    simp [weakNormSq, multiIndices_zero, derivativeEnergy, Finset.sum_const,hα.ne']
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨fun _ => f.eval, ⟨rfl,fun _ _ => f.memLp,
      fun _ hw => (Nat.not_lt_zero _ hw).elim⟩,?_⟩
    rwa [he]
  · rintro ⟨D,hD,h⟩
    rwa [he,hD.1] at h

def vectorBound (α : ℝ) := vectorConstant (order α) α

theorem vectorBound_pos (hα : 0 < α) : 0 < vectorBound α :=
  vectorConstant_pos hα (lt_order α)

theorem vector_blocks (hd : 0 < d) (hα : 0 < α) (R : ℝ) :
    HasSpectralBlocks (vectorBall d α R) (2 * α / d) (R^2 / vectorBound α) := by
  intro p hp
  obtain ⟨j,hj⟩ := frequencies hd hp
  refine ⟨planeFeatures hd j, fun θ hθ => ?_⟩
  rw [vectorBall, Set.mem_setOf, eval_planeFeatures]
  refine ⟨fun _ => planeSeries_continuous _ _ _,
    (vectorNormSq_le hd hp hα (lt_order α) j hj 0 θ).trans ?_⟩
  have hc := vectorBound_pos hα
  have hs : ∑ r, (θ r)^2 = ‖θ‖^2 := by simp [EuclideanSpace.norm_sq_eq]
  rw [hs, ← mul_assoc, mul_comm _ (‖θ‖^2)]
  rw [div_div] at hθ
  have hpα : 0 < vectorBound α * (p : ℝ) ^ (2*α/d) := mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hp) _)
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hpα).mp hθ)

end Sobolev
end FormalDP
end
