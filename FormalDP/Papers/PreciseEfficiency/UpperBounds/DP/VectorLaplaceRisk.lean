import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.VectorLaplace
import FormalDP.Statistics.Models.Categorical.HistogramMoments
import FormalDP.PrivateStatistics.Risk.ApproximateDPLaplace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / VectorLaplaceRisk

Exact joint risk identities for the pure-DP vector Laplace histogram release.
The vector mechanism is the same finite product as in `DPVectorLaplace`; this
file only supplies its product-law and squared-risk interfaces.  The sampling
and noise contributions stay separate, including at the pure-DP endpoint.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

variable {D Z : Type*} [MeasurableSpace D] [MeasurableSpace Z]

namespace Kernel

/-! Compatibility name for the shared independent-product law. -/
theorem finiteProd_eq_pi_laplace
    (k : ℕ) (K : Fin k → Kernel D Z)
    (hK : ∀ i, IsMarkovKernel (K i)) (x : D) :
    Kernel.finiteProd k K x = Measure.pi (fun i => K i x) :=
  Kernel.finiteProd_apply_eq_pi k K hK x

end Kernel

theorem lintegral_pi_sum_eval_laplace
    {d : ℕ} (μ : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (f : Fin d → ℝ → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) :
    (∫⁻ z : Fin d → ℝ, ∑ j : Fin d, f j (z j) ∂Measure.pi μ) =
      ∑ j : Fin d, ∫⁻ x : ℝ, f j x ∂μ j :=
  lintegral_pi_sum_eval μ f hf

/-! ## Product law and joint risk -/

theorem categoricalCountVectorLaplaceRelease_kernel_eq_pi_map
    {d n : ℕ} (ε : ℝ) (S : Dataset (Option (Fin d)) n) :
    (categoricalCountVectorLaplaceRelease (d := d) (n := n) ε).kernel S =
      (Measure.pi (fun j : Fin d =>
        laplaceLocationLaw (categoricalCountCoordinate j S) (ε / (d : ℝ))⁻¹)).map
        (fun z : Fin d → ℝ => WithLp.toLp 2 z) := by
  rw [categoricalCountVectorLaplaceRelease, Mechanism.postprocess_apply,
    Mechanism.finiteProd_kernel_eq]
  have hmarkov : ∀ j : Fin d,
      IsMarkovKernel
        ((laplaceRelease
          (categoricalCountCoordinate (n := n) j)
          (categoricalCountCoordinate_measurable (n := n) j)
          (ε / (d : ℝ))⁻¹).kernel) := fun j =>
    (laplaceRelease
      (categoricalCountCoordinate (n := n) j)
      (categoricalCountCoordinate_measurable (n := n) j)
      (ε / (d : ℝ))⁻¹).markov
  rw [Kernel.finiteProd_eq_pi_laplace d _ hmarkov S]
  apply congrArg (Measure.map (fun z : Fin d → ℝ => WithLp.toLp 2 z))
  apply congrArg Measure.pi
  funext j
  rw [laplaceRelease_apply]

theorem categoricalVector_norm_sq_sub_laplace
    {d n : ℕ} (q : CategoricalParameter d) (z : Fin d → ℝ) :
    ‖WithLp.toLp 2 z - (n : ℝ) • q.val‖ ^ 2 =
      ∑ j : Fin d, (z j - (n : ℝ) * q.val j) ^ 2 :=
  categoricalVector_norm_sq_sub (n := n) q z

theorem categoricalVector_ofReal_norm_sq_sub_laplace
    {d n : ℕ} (q : CategoricalParameter d) (z : Fin d → ℝ) :
    ENNReal.ofReal (‖WithLp.toLp 2 z - (n : ℝ) • q.val‖ ^ 2) =
      ∑ j : Fin d, ENNReal.ofReal ((z j - (n : ℝ) * q.val j) ^ 2) :=
  categoricalVector_ofReal_norm_sq_sub (n := n) q z

theorem categoricalCountVectorLaplaceRelease_conditionalRisk
    {d n : ℕ} (q : CategoricalParameter d) (ε : ℝ)
    (hε : 0 < ε) (hd : 0 < d) (S : Dataset (Option (Fin d)) n) :
    (∫⁻ z : E d,
      ENNReal.ofReal (‖z - (n : ℝ) • q.val‖ ^ 2) ∂
        (categoricalCountVectorLaplaceRelease (d := d) (n := n) ε).kernel S) =
      (∑ j : Fin d, ENNReal.ofReal
          ((categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2)) +
        ∑ j : Fin d, ENNReal.ofReal (2 * (ε / (d : ℝ))⁻¹ ^ 2) := by
  letI : ∀ j : Fin d, IsProbabilityMeasure
      (laplaceLocationLaw (categoricalCountCoordinate j S) (ε / (d : ℝ))⁻¹) :=
    fun j => laplaceLocationLaw_probability _ _
  rw [categoricalCountVectorLaplaceRelease_kernel_eq_pi_map]
  rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [categoricalVector_ofReal_norm_sq_sub_laplace]
  have hsum := lintegral_pi_sum_eval_laplace
    (μ := fun j : Fin d =>
      laplaceLocationLaw (categoricalCountCoordinate j S) (ε / (d : ℝ))⁻¹)
    (f := fun j x => ENNReal.ofReal ((x - (n : ℝ) * q.val j) ^ 2))
    (fun j => by fun_prop)
  rw [hsum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [laplaceLocationLaw_squaredError
    (categoricalCountCoordinate j S) ((n : ℝ) * q.val j)
    (ε / (d : ℝ))⁻¹]
  rw [ENNReal.ofReal_add] <;> positivity

theorem categoricalCountVectorLaplaceRelease_iidRisk
    {d n : ℕ} (q : CategoricalParameter d) (ε : ℝ)
    (hε : 0 < ε) (hd : 0 < d) :
    mechanismRisk
        (categoricalCountVectorLaplaceRelease (d := d) (n := n) ε)
        (iidLaw (categoricalLaw q) n)
        (fun z : E d => ENNReal.ofReal (‖z - (n : ℝ) • q.val‖ ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)) +
        ∑ j : Fin d, ENNReal.ofReal (2 * (ε / (d : ℝ))⁻¹ ^ 2) := by
  unfold mechanismRisk
  simp_rw [categoricalCountVectorLaplaceRelease_conditionalRisk q ε hε hd]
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
      (categoricalVector_ofReal_norm_sq_sub_laplace q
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
        ∑ j : Fin d, ENNReal.ofReal (2 * (ε / (d : ℝ))⁻¹ ^ 2)
        ∂iidLaw (categoricalLaw q) n) =
        ∑ j : Fin d, ENNReal.ofReal (2 * (ε / (d : ℝ))⁻¹ ^ 2) := by
    rw [lintegral_finsetSum]
    · simp [measure_univ]
    · intro j hj
      fun_prop
  rw [lintegral_add_left]
  · rw [hsampling, hnoise]
  · fun_prop

/-! ## Pure-DP endpoint -/

theorem categoricalCountVectorLaplaceRelease_iidRisk_tendsto_of_query_term
    {d : ℕ} (q : CategoricalParameter d) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hd : 0 < d)
    (hquery : Tendsto
      (fun n => (ε n) ^ 2 *
        ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)))
      atTop (𝓝 0)) :
    Tendsto
      (fun n => (ε n) ^ 2 *
        (mechanismRisk
          (categoricalCountVectorLaplaceRelease (d := d) (n := n) (ε n))
          (iidLaw (categoricalLaw q) n)
          (fun z : E d => ENNReal.ofReal (‖z - (n : ℝ) • q.val‖ ^ 2))).toReal)
      atTop (𝓝 (2 * (d : ℝ) ^ 3)) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnoise : Tendsto
      (fun n => (ε n) ^ 2 *
        ∑ j : Fin d, 2 * (ε n / (d : ℝ))⁻¹ ^ 2)
      atTop (𝓝 (2 * (d : ℝ) ^ 3)) := by
    apply (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => 2 * (d : ℝ) ^ 3) atTop
        (𝓝 (2 * (d : ℝ) ^ 3))).congr'
    filter_upwards [] with n
    have hεne : ε n ≠ 0 := (hε n).ne'
    have hdn : (d : ℝ) ≠ 0 := hd'.ne'
    rw [Finset.sum_const, Finset.card_fin]
    simp only [nsmul_eq_mul]
    field_simp [hεne, hdn]
  have hsum := hquery.add hnoise
  have hsum' : Tendsto
      (fun n => (ε n) ^ 2 *
          ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)) +
        (ε n) ^ 2 * ∑ j : Fin d, 2 * (ε n / (d : ℝ))⁻¹ ^ 2)
      atTop (𝓝 (2 * (d : ℝ) ^ 3)) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [] with n
  have hRisk := categoricalCountVectorLaplaceRelease_iidRisk
    (n := n) q (ε n) (hε n) hd
  rw [hRisk]
  have htrace : 0 ≤ (n : ℝ) * Matrix.trace (categoricalCovariance q.val) := by
    exact mul_nonneg (by positivity)
      (categoricalCovariance_posDef q.val q.property.1 q.property.2).posSemidef.trace_nonneg
  have hnoise_toReal :
      (∑ j : Fin d, ENNReal.ofReal (2 * (ε n / (d : ℝ))⁻¹ ^ 2)).toReal =
        ∑ j : Fin d, 2 * (ε n / (d : ℝ))⁻¹ ^ 2 := by
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      exact ENNReal.toReal_ofReal (by positivity)
    · intro j hj
      exact ENNReal.ofReal_ne_top
  have hsum_ne_top :
      (∑ j : Fin d, ENNReal.ofReal (2 * (ε n / (d : ℝ))⁻¹ ^ 2)) ≠ ⊤ := by
    exact ENNReal.sum_ne_top.mpr (fun j hj => ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hsum_ne_top,
    ENNReal.toReal_ofReal htrace, hnoise_toReal]
  ring

end FormalDP
