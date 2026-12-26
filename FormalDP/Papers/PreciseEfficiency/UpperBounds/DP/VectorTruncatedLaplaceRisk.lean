import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.VectorTruncatedLaplace
import FormalDP.Statistics.Models.Categorical.HistogramMoments
import FormalDP.PrivateStatistics.Risk.ApproximateDPTruncatedLaplace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / VectorTruncatedLaplaceRisk

Finite-sample squared-risk interfaces for the independent vector release.
The first lemma identifies the recursive finite-product kernel with the
canonical finite product measure; later statements can then use finite-product
integral identities without unfolding the mechanism recursion repeatedly.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

variable {D Z : Type*} [MeasurableSpace D] [MeasurableSpace Z]

namespace Kernel

theorem finiteProd_eq_pi
    (k : ℕ) (K : Fin k → Kernel D Z)
    (hK : ∀ i, IsMarkovKernel (K i)) (x : D) :
    Kernel.finiteProd k K x = Measure.pi (fun i => K i x) :=
  Kernel.finiteProd_apply_eq_pi k K hK x

end Kernel

/-! ## The concrete vector release as a product law -/

theorem categoricalCountVectorTruncatedLaplaceRelease_kernel_eq_pi_map
    {d n : ℕ} (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j)
    (hδ : ∀ j, 0 < δ j) (S : Dataset (Option (Fin d)) n) :
    (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        ε δ hε hδ).kernel S =
      (Measure.pi (fun j : Fin d =>
        truncatedLaplaceLocationDensityLaw (ε j)
          (dpTruncatedLaplaceRadius (ε j) (δ j))
          (categoricalCountCoordinate j S))).map
        (fun z : Fin d → ℝ => WithLp.toLp 2 z) := by
  rw [categoricalCountVectorTruncatedLaplaceRelease_apply,
    Mechanism.finiteProd_kernel_eq]
  have hmarkov : ∀ j : Fin d,
      IsMarkovKernel
        ((categoricalCountTruncatedLaplaceRelease (n := n) j (ε j) (δ j)
          (hε j) (hδ j)).kernel) := fun j =>
    (categoricalCountTruncatedLaplaceRelease (n := n) j (ε j) (δ j)
      (hε j) (hδ j)).markov
  rw [Kernel.finiteProd_eq_pi d _ hmarkov S]
  apply congrArg (Measure.map (fun z : Fin d → ℝ => WithLp.toLp 2 z))
  apply congrArg Measure.pi
  funext j
  rw [categoricalCountTruncatedLaplaceRelease_apply]

theorem categoricalCountVectorTruncatedLaplaceRelease_conditionalRisk
    {d n : ℕ} (q : CategoricalParameter d) (ε δ : Fin d → ℝ)
    (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (S : Dataset (Option (Fin d)) n) :
    (∫⁻ z : E d,
      ENNReal.ofReal (‖z - (n : ℝ) • q.val‖ ^ 2) ∂
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).kernel S) =
      (∑ j : Fin d, ENNReal.ofReal
          ((categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2)) +
        ∑ j : Fin d, ENNReal.ofReal
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε j)
            (dpTruncatedLaplaceRadius (ε j) (δ j))) := by
  letI : ∀ j : Fin d, IsProbabilityMeasure
      (truncatedLaplaceLocationDensityLaw (ε j)
        (dpTruncatedLaplaceRadius (ε j) (δ j))
        (categoricalCountCoordinate j S)) := fun j =>
    truncatedLaplaceLocationDensityLaw_isProbability _ _ _ (hε j)
      (dpTruncatedLaplaceRadius_pos (hε j) (hδ j))
  rw [categoricalCountVectorTruncatedLaplaceRelease_kernel_eq_pi_map]
  rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [categoricalVector_ofReal_norm_sq_sub]
  have hsum := lintegral_pi_sum_eval
    (μ := fun j : Fin d =>
      truncatedLaplaceLocationDensityLaw (ε j)
        (dpTruncatedLaplaceRadius (ε j) (δ j))
        (categoricalCountCoordinate j S))
    (f := fun j x => ENNReal.ofReal ((x - (n : ℝ) * q.val j) ^ 2))
    (fun j => by fun_prop)
  rw [hsum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [truncatedLaplaceLocationLaw_squaredError
    (categoricalCountCoordinate j S) ((n : ℝ) * q.val j)
    (ε j) (dpTruncatedLaplaceRadius (ε j) (δ j)) (hε j)
    (dpTruncatedLaplaceRadius_pos (hε j) (hδ j))]
  rw [ENNReal.ofReal_add]
  · positivity
  · exact integral_nonneg (fun x => sq_nonneg x)

/-! Integrating the conditional identity under the actual iid categorical law
gives the finite-sample joint vector risk.  The sampling term is kept in its
exact covariance-trace form; no CLT or asymptotic interchange is used. -/
theorem categoricalCountVectorTruncatedLaplaceRelease_iidRisk
    {d n : ℕ} (q : CategoricalParameter d) (ε δ : Fin d → ℝ)
    (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j) :
    mechanismRisk
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ)
        (iidLaw (categoricalLaw q) n)
        (fun z : E d => ENNReal.ofReal (‖z - (n : ℝ) • q.val‖ ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)) +
        ∑ j : Fin d, ENNReal.ofReal
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε j)
            (dpTruncatedLaplaceRadius (ε j) (δ j))) := by
  unfold mechanismRisk
  simp_rw [categoricalCountVectorTruncatedLaplaceRelease_conditionalRisk]
  have hpoint : ∀ S : Dataset (Option (Fin d)) n,
      (∑ j : Fin d, ENNReal.ofReal
          ((categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2)) =
        ENNReal.ofReal (‖categoricalCountVector S - (n : ℝ) • q.val‖ ^ 2) := by
    intro S
    symm
    change ENNReal.ofReal
        (‖WithLp.toLp 2 (fun i => (datasetCounts S (some i) : ℝ)) -
            (n : ℝ) • q.val‖ ^ 2) = _
    simpa [categoricalCountCoordinate, categoricalCountVector] using
      (categoricalVector_ofReal_norm_sq_sub q
        (fun i => (datasetCounts S (some i) : ℝ)))
  have hvec : MemLp
      (fun S : Dataset (Option (Fin d)) n =>
        categoricalCountVector S - (n : ℝ) • q.val) 2
      (iidLaw (categoricalLaw q) n) := categoricalCountVector_memLp q n
  have hsampling :
      (∫⁻ S : Dataset (Option (Fin d)) n,
        ∑ j : Fin d, ENNReal.ofReal
          ((categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2)
        ∂iidLaw (categoricalLaw q) n) =
        ENNReal.ofReal ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)) := by
    simp_rw [hpoint]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hvec.norm.integrable_sq)
      (Filter.Eventually.of_forall (fun S => sq_nonneg _))]
    rw [categoricalCountVector_centered_secondMoment_trace]
  have hnoise :
      (∫⁻ _S : Dataset (Option (Fin d)) n,
        ∑ j : Fin d, ENNReal.ofReal
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε j)
            (dpTruncatedLaplaceRadius (ε j) (δ j)))
        ∂iidLaw (categoricalLaw q) n) =
        ∑ j : Fin d, ENNReal.ofReal
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε j)
            (dpTruncatedLaplaceRadius (ε j) (δ j))) := by
    rw [lintegral_finsetSum]
    · simp [measure_univ]
    · intro j hj
      fun_prop
  rw [lintegral_add_left]
  · rw [hsampling, hnoise]
  · fun_prop

/-! A moving-budget bridge for the joint risk.  It is deliberately stated
with the sampling trace and the total coordinate noise energy as separate
scalar hypotheses, so later endpoint arguments can instantiate exactly the
terms they control. -/
theorem categoricalCountVectorTruncatedLaplaceRelease_iidRisk_tendsto
    {d : ℕ} (q : CategoricalParameter d)
    (ε δ : ℕ → Fin d → ℝ) (a : ℕ → ℝ) (C : ℝ)
    (hε : ∀ n j, 0 < ε n j) (hδ : ∀ n j, 0 < δ n j)
    (hquery : Tendsto
      (fun n => a n * ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)))
      atTop (𝓝 0))
    (hnoise : Tendsto
      (fun n => a n * ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
        (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))
      atTop (𝓝 C)) :
    Tendsto
      (fun n => a n *
        (mechanismRisk
          (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
            (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (categoricalLaw q) n)
          (fun z : E d => ENNReal.ofReal
            (‖z - (n : ℝ) • q.val‖ ^ 2))).toReal)
      atTop (𝓝 C) := by
  have htrace : 0 ≤ Matrix.trace (categoricalCovariance q.val) := by
    exact (categoricalCovariance_posDef q.val q.property.1 q.property.2).posSemidef.trace_nonneg
  have heq (n : ℕ) :
      (mechanismRisk
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          (ε n) (δ n) (hε n) (hδ n))
        (iidLaw (categoricalLaw q) n)
        (fun z : E d => ENNReal.ofReal
          (‖z - (n : ℝ) • q.val‖ ^ 2))).toReal =
        (n : ℝ) * Matrix.trace (categoricalCovariance q.val) +
          ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
            (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)) := by
    rw [categoricalCountVectorTruncatedLaplaceRelease_iidRisk]
    have hnoise_sum :
        (∑ j : Fin d, ENNReal.ofReal
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
            (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) =
          ENNReal.ofReal (∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
            (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro j hj
      exact integral_nonneg (fun x => sq_nonneg x)
    rw [hnoise_sum]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) htrace)]
    rw [ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg (fun j hj => integral_nonneg (fun x => sq_nonneg x))
  have hsum := hquery.add hnoise
  have hsum' : Tendsto
      (fun n => a n * ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)) +
        a n * ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))
      atTop (𝓝 C) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [] with n
  rw [heq]
  ring


end FormalDP
end
