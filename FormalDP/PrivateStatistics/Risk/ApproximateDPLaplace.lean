import FormalDP.Privacy.ApproximateDPLaplace
import FormalDP.Statistics.Decision.QuadraticRisk

/-!
# PrivateStatistics / Risk / ApproximateDPLaplace

Exact squared-error identities for the additive Laplace release.  The
identities are stated at the risk layer so that the pure-DP mechanism and its
paper-level normalizations can share one interface.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-! ### Conditional and mechanism risk identities -/

/-- A shifted Laplace location law contributes the deterministic location
error and the centred noise second moment `2 b²`. -/
theorem laplaceLocationLaw_squaredError
    (μ θ b : ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((z - θ) ^ 2)
      ∂laplaceLocationLaw μ b) =
      ENNReal.ofReal ((μ - θ) ^ 2 + 2 * b ^ 2) := by
  have hbase_id : Integrable (fun x : ℝ => x) standardLaplaceLaw :=
    standardLaplaceLaw_integrable_id
  have hbase_sq : Integrable (fun x : ℝ => x ^ 2) standardLaplaceLaw :=
    standardLaplaceLaw_integrable_sq
  have hcomp : Integrable
      (fun z : ℝ => (μ + b * z - θ) ^ 2) standardLaplaceLaw := by
    have hpoly : (fun z : ℝ => (μ + b * z - θ) ^ 2) =
        (fun z : ℝ => (μ - θ) ^ 2 + 2 * (μ - θ) * b * z + b ^ 2 * z ^ 2) := by
      funext z
      ring
    rw [hpoly]
    have hlin : Integrable (fun z : ℝ => 2 * (μ - θ) * b * z)
        standardLaplaceLaw := by
      simpa [mul_assoc] using hbase_id.const_mul (2 * (μ - θ) * b)
    have hsq : Integrable (fun z : ℝ => b ^ 2 * z ^ 2)
        standardLaplaceLaw := by
      simpa using hbase_sq.const_mul (b ^ 2)
    exact ((integrable_const _).add hlin).add hsq
  have hi : Integrable (fun z : ℝ => (z - θ) ^ 2)
      (laplaceLocationLaw μ b) := by
    rw [laplaceLocationLaw]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hcomp
  have hInt :
      (∫ z : ℝ, (z - θ) ^ 2 ∂laplaceLocationLaw μ b) =
        (μ - θ) ^ 2 + 2 * b ^ 2 := by
    rw [laplaceLocationLaw, integral_map (by fun_prop) (by fun_prop)]
    have hpoly : (fun z : ℝ => (μ + b * z - θ) ^ 2) =
        (fun z : ℝ => (μ - θ) ^ 2 + 2 * (μ - θ) * b * z + b ^ 2 * z ^ 2) := by
      funext z
      ring
    rw [hpoly]
    have hlin : Integrable (fun z : ℝ => 2 * (μ - θ) * b * z)
        standardLaplaceLaw := by
      simpa [mul_assoc] using hbase_id.const_mul (2 * (μ - θ) * b)
    have hsq : Integrable (fun z : ℝ => b ^ 2 * z ^ 2)
        standardLaplaceLaw := by
      simpa using hbase_sq.const_mul (b ^ 2)
    have hfirst : Integrable
        (fun z : ℝ => (μ - θ) ^ 2 + 2 * (μ - θ) * b * z)
        standardLaplaceLaw := by
      exact (integrable_const _).add hlin
    calc
      _ = (∫ z : ℝ, (μ - θ) ^ 2 + 2 * (μ - θ) * b * z
            ∂standardLaplaceLaw) +
          ∫ z : ℝ, b ^ 2 * z ^ 2 ∂standardLaplaceLaw :=
        integral_add hfirst hsq
      _ = ((∫ _ : ℝ, (μ - θ) ^ 2 ∂standardLaplaceLaw) +
          ∫ z : ℝ, 2 * (μ - θ) * b * z ∂standardLaplaceLaw) +
          ∫ z : ℝ, b ^ 2 * z ^ 2 ∂standardLaplaceLaw := by
        congr 1
        rw [integral_add (integrable_const _) hlin]
      _ = (μ - θ) ^ 2 + 2 * b ^ 2 := by
        rw [integral_const, integral_const_mul, standardLaplaceLaw_integral_id,
          integral_const_mul, standardLaplaceLaw_integral_sq]
        simp
        ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun z => sq_nonneg (z - θ)))]
  rw [hInt]

/-- Exact risk assembly for a general scalar query followed by independent
Laplace noise.  The identity is extended-valued and therefore remains valid
without a finite query moment assumption. -/
theorem mechanismRisk_laplaceRelease_additive
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (q : Dataset X m → ℝ) (hq : Measurable q) (θ b : ℝ) :
    mechanismRisk (laplaceRelease q hq b) P
        (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) =
      (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) +
        ENNReal.ofReal (2 * b ^ 2) := by
  have hqerr : Measurable
      (fun S : Dataset X m => ENNReal.ofReal ((q S - θ) ^ 2)) := by
    fun_prop
  unfold mechanismRisk
  simp_rw [laplaceRelease_apply q hq b, laplaceLocationLaw_squaredError]
  have hsplit : ∀ S : Dataset X m,
      ENNReal.ofReal ((q S - θ) ^ 2 + 2 * b ^ 2) =
        ENNReal.ofReal ((q S - θ) ^ 2) + ENNReal.ofReal (2 * b ^ 2) := by
    intro S
    rw [ENNReal.ofReal_add]
    · positivity
    · positivity
  simp_rw [hsplit]
  rw [lintegral_add_left hqerr]
  simp

/-- A constant query removes the location term from the Laplace risk. -/
theorem mechanismRisk_laplaceRelease_constant
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ b : ℝ) :
    mechanismRisk
      (laplaceRelease (fun _ : Dataset X m => θ) measurable_const b) P
      (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) =
      ENNReal.ofReal (2 * b ^ 2) := by
  unfold mechanismRisk
  simp_rw [laplaceRelease_apply, laplaceLocationLaw_squaredError]
  simp

/-! ### Real-valued and moving-sequence bridges -/

/-- The additive identity in real-valued form whenever the query contribution
is finite. -/
theorem mechanismRisk_laplaceRelease_toReal_eq_additive
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (q : Dataset X m → ℝ) (hq : Measurable q) (θ b : ℝ)
    (hquery : (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) ≠ ⊤) :
    (mechanismRisk (laplaceRelease q hq b) P
      (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal =
      (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P).toReal + 2 * b ^ 2 := by
  rw [mechanismRisk_laplaceRelease_additive]
  have hnoise : ENNReal.ofReal (2 * b ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add hquery hnoise]
  rw [ENNReal.toReal_ofReal]
  positivity

/-- A normalized risk limit follows from the exact Laplace additive identity.
The query term may vary with the sample law, target, and scale; its finite
value and normalized negligibility are explicit hypotheses. -/
theorem mechanismRisk_laplaceRelease_scaledRisk_tendsto_of_query_term
    (P : ℕ → Measure (Dataset X m)) [∀ n, IsProbabilityMeasure (P n)]
    (q : ℕ → Dataset X m → ℝ) (hq : ∀ n, Measurable (q n))
    (θ b a : ℕ → ℝ) (C : ℝ)
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => a n *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0))
    (hnoise : Tendsto (fun n => a n * (2 * b n ^ 2)) atTop (𝓝 C)) :
    Tendsto
      (fun n => a n *
        (mechanismRisk (laplaceRelease (q n) (hq n) (b n)) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 C) := by
  have hsum := hquery_term.add hnoise
  have hsum' : Tendsto
      (fun n => a n *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal +
          a n * (2 * b n ^ 2)) atTop (𝓝 C) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [] with n
  rw [mechanismRisk_laplaceRelease_toReal_eq_additive
    (P n) (q n) (hq n) (θ n) (b n) (hquery n)]
  ring

/- Dependent-sample-size counterpart for asymptotic constructions whose data
   space is `Dataset X n` at index `n`. -/
theorem mechanismRisk_laplaceRelease_dep_scaledRisk_tendsto_of_query_term
    {X : Type*} [MeasurableSpace X]
    (P : ∀ n : ℕ, Measure (Dataset X n))
    [hP : ∀ n, IsProbabilityMeasure (P n)]
    (q : ∀ n : ℕ, Dataset X n → ℝ)
    (hq : ∀ n, Measurable (q n))
    (θ b a : ℕ → ℝ) (C : ℝ)
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => a n *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0))
    (hnoise : Tendsto (fun n => a n * (2 * b n ^ 2)) atTop (𝓝 C)) :
    Tendsto
      (fun n => a n *
        (mechanismRisk (laplaceRelease (q n) (hq n) (b n)) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 C) := by
  have hsum := hquery_term.add hnoise
  have hsum' : Tendsto
      (fun n => a n *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal +
          a n * (2 * b n ^ 2)) atTop (𝓝 C) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [] with n
  rw [mechanismRisk_laplaceRelease_toReal_eq_additive
    (P n) (q n) (hq n) (θ n) (b n) (hquery n)]
  ring

end FormalDP
