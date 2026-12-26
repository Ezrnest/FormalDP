import FormalDP.Privacy.ApproximateDPTruncatedLaplace
import FormalDP.Statistics.Decision.QuadraticRisk

/-!
# PrivateStatistics / Risk / ApproximateDPTruncatedLaplace

Exact squared-error identities for the centred truncated-Laplace release.
The noise moment is kept as the probability-layer integral so that the
paper-level endpoint modules can substitute their asymptotic formulas.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- A shifted truncated-Laplace law contributes its deterministic location
error and its centred second moment. -/
theorem truncatedLaplaceLocationLaw_squaredError
    (μ θ κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((z - θ) ^ 2)
      ∂truncatedLaplaceLocationDensityLaw κ L μ) =
      ENNReal.ofReal
        ((μ - θ) ^ 2 +
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L)) := by
  let _ : IsProbabilityMeasure (truncatedLaplaceLaw κ L) :=
    truncatedLaplaceLaw_isProbability κ L hκ hL
  let τ : ℝ → ℝ := fun z => μ + z
  have hτ : Measurable τ := by fun_prop
  have hbase_id : Integrable (fun x : ℝ => x) (truncatedLaplaceLaw κ L) := by
    exact truncatedLaplaceLaw_integrable_id κ L hκ hL
  have hbase_sq : Integrable (fun x : ℝ => x ^ 2) (truncatedLaplaceLaw κ L) := by
    exact truncatedLaplaceLaw_integrable_sq κ L hκ hL
  have hcomp : Integrable (fun z : ℝ => (τ z - θ) ^ 2) (truncatedLaplaceLaw κ L) := by
    have hpoly : (fun z : ℝ => (τ z - θ) ^ 2) =
        (fun z : ℝ => (μ - θ) ^ 2 +
          2 * (μ - θ) * z + z ^ 2) := by
      funext z
      dsimp [τ]
      ring
    rw [hpoly]
    have hlin : Integrable (fun z : ℝ => 2 * (μ - θ) * z)
        (truncatedLaplaceLaw κ L) := by
      simpa [mul_assoc] using hbase_id.const_mul (2 * (μ - θ))
    exact ((integrable_const _).add hlin).add hbase_sq
  have hi : Integrable (fun z : ℝ => (z - θ) ^ 2)
      (truncatedLaplaceLocationDensityLaw κ L μ) := by
    rw [truncatedLaplaceLocationLaw_eq_map κ L μ hκ hL]
    exact (integrable_map_measure (by fun_prop) hτ.aemeasurable).mpr hcomp
  have hInt :
      (∫ z : ℝ, (z - θ) ^ 2
        ∂truncatedLaplaceLocationDensityLaw κ L μ) =
        (μ - θ) ^ 2 + (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L) := by
    rw [truncatedLaplaceLocationLaw_eq_map κ L μ hκ hL]
    rw [integral_map (by fun_prop) (by fun_prop)]
    have hpoly : (fun z : ℝ => (μ + z - θ) ^ 2) =
        (fun z : ℝ => (μ - θ) ^ 2 +
          2 * (μ - θ) * z + z ^ 2) := by
      funext z
      ring
    rw [hpoly]
    have hfirst : Integrable
        (fun z : ℝ => (μ - θ) ^ 2 + 2 * (μ - θ) * z) (truncatedLaplaceLaw κ L) := by
      exact (integrable_const _).add (hbase_id.const_mul (2 * (μ - θ)))
    calc
      _ = (∫ z : ℝ, (μ - θ) ^ 2 + 2 * (μ - θ) * z ∂truncatedLaplaceLaw κ L) +
          ∫ z : ℝ, z ^ 2 ∂truncatedLaplaceLaw κ L := integral_add hfirst hbase_sq
      _ = ((∫ _ : ℝ, (μ - θ) ^ 2 ∂truncatedLaplaceLaw κ L) +
          ∫ z : ℝ, 2 * (μ - θ) * z ∂truncatedLaplaceLaw κ L) +
          ∫ z : ℝ, z ^ 2 ∂truncatedLaplaceLaw κ L := by
        congr 1
        rw [integral_add (integrable_const _) (hbase_id.const_mul _)]
      _ = (μ - θ) ^ 2 + ∫ z : ℝ, z ^ 2 ∂truncatedLaplaceLaw κ L := by
        rw [integral_const, integral_const_mul,
          truncatedLaplaceLaw_integral_id κ L hκ hL]
        simp
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun z => sq_nonneg (z - θ)))]
  rw [hInt]

/-- Constant queries remove the location term from the truncated-Laplace
 squared-error identity. -/
theorem mechanismRisk_truncatedLaplaceRelease_constant
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    mechanismRisk
      (truncatedLaplaceRelease (fun _ : Dataset X m => θ)
        measurable_const κ L hκ hL) P
      (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) =
      ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L) := by
  unfold mechanismRisk
  simp_rw [truncatedLaplaceRelease_apply
    (fun _ : Dataset X m => θ) measurable_const κ L hκ hL]
  rw [truncatedLaplaceLocationLaw_squaredError θ θ κ L hκ hL]
  simp

/-- For a general scalar query, the truncated-Laplace release risk splits into
the query error and the independent centred-noise second moment. -/
theorem mechanismRisk_truncatedLaplaceRelease_additive
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (q : Dataset X m → ℝ) (hq : Measurable q)
    (θ κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    mechanismRisk (truncatedLaplaceRelease q hq κ L hκ hL) P
        (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) =
      (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) +
        ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L) := by
  let I : ℝ := ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg (fun x => sq_nonneg x)
  have hqerr : Measurable
      (fun S : Dataset X m => ENNReal.ofReal ((q S - θ) ^ 2)) := by
    fun_prop
  unfold mechanismRisk
  simp_rw [truncatedLaplaceRelease_apply q hq κ L hκ hL]
  have hinner (S : Dataset X m) :
      (∫⁻ z : ℝ, ENNReal.ofReal ((z - θ) ^ 2)
        ∂truncatedLaplaceLocationDensityLaw κ L (q S)) =
        ENNReal.ofReal ((q S - θ) ^ 2 + I) :=
    truncatedLaplaceLocationLaw_squaredError (q S) θ κ L hκ hL
  have hsplit : ∀ S : Dataset X m,
      ENNReal.ofReal ((q S - θ) ^ 2 + I) =
        ENNReal.ofReal ((q S - θ) ^ 2) + ENNReal.ofReal I := by
    intro S
    rw [ENNReal.ofReal_add]
    · positivity
    · exact hI
  simp_rw [hinner, hsplit]
  rw [lintegral_add_left hqerr]
  simp [I]

/- The extended-valued identity has a real-valued form whenever the query
   contribution is finite. Keeping this bridge next to the additive identity
   lets paper-level sequence arguments vary the law, query, target, and noise
   parameters without repeating the `ENNReal.toReal` bookkeeping. -/
theorem mechanismRisk_truncatedLaplaceRelease_toReal_eq_additive
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (q : Dataset X m → ℝ) (hq : Measurable q)
    (θ κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hquery : (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) ≠ ⊤) :
    (mechanismRisk (truncatedLaplaceRelease q hq κ L hκ hL) P
      (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal =
      (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P).toReal +
        ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L := by
  rw [mechanismRisk_truncatedLaplaceRelease_additive]
  have hnoise : ENNReal.ofReal
      (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L) ≠ ⊤ := by
    simp
  rw [ENNReal.toReal_add hquery hnoise]
  rw [ENNReal.toReal_ofReal]
  exact integral_nonneg (fun x => sq_nonneg x)

/-! ### Moving-sequence risk transfer -/

/-- A moving truncated-Laplace release inherits any normalized noise limit
from its exact additive risk identity. Both the sample law and the query may
vary with the index, as may the target and the positive decay/radius. The
query term is required to be finite at each index and negligible only after
the caller's explicit normalization. -/
theorem mechanismRisk_truncatedLaplaceRelease_scaledRisk_tendsto_of_query_term
    (P : ℕ → Measure (Dataset X m)) [∀ n, IsProbabilityMeasure (P n)]
    (q : ℕ → Dataset X m → ℝ) (hq : ∀ n, Measurable (q n))
    (θ κ L a : ℕ → ℝ) (C : ℝ)
    (hκ : ∀ n, 0 < κ n) (hL : ∀ n, 0 < L n)
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => a n *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0))
    (hnoise : Tendsto
      (fun n => a n *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (κ n) (L n)))
      atTop (𝓝 C)) :
    Tendsto
      (fun n => a n *
        (mechanismRisk
          (truncatedLaplaceRelease (q n) (hq n) (κ n) (L n)
            (hκ n) (hL n)) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 C) := by
  have hsum := hquery_term.add hnoise
  have hsum' : Tendsto
      (fun n => a n *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal +
          a n * (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (κ n) (L n)))
      atTop (𝓝 C) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [] with n
  rw [mechanismRisk_truncatedLaplaceRelease_toReal_eq_additive
    (P n) (q n) (hq n) (θ n) (κ n) (L n) (hκ n) (hL n) (hquery n)]
  ring

/-- The preceding moving-sequence transfer also exposes the corresponding
limsup equality whenever the normalized noise has a limit. This is useful at
the paper layer, where the final statement is often recorded as a limsup
upper bound. -/
theorem mechanismRisk_truncatedLaplaceRelease_scaledRisk_limsup_eq_of_query_term
    (P : ℕ → Measure (Dataset X m)) [∀ n, IsProbabilityMeasure (P n)]
    (q : ℕ → Dataset X m → ℝ) (hq : ∀ n, Measurable (q n))
    (θ κ L a : ℕ → ℝ) (C : ℝ)
    (hκ : ∀ n, 0 < κ n) (hL : ∀ n, 0 < L n)
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => a n *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0))
    (hnoise : Tendsto
      (fun n => a n *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (κ n) (L n)))
      atTop (𝓝 C)) :
    limsup (fun n => a n *
      (mechanismRisk
        (truncatedLaplaceRelease (q n) (hq n) (κ n) (L n)
          (hκ n) (hL n)) (P n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop = C := by
  exact (mechanismRisk_truncatedLaplaceRelease_scaledRisk_tendsto_of_query_term
    P q hq θ κ L a C hκ hL hquery hquery_term hnoise).limsup_eq

/- The same moving-sequence risk transfer is useful when the sample size is
   the sequence index itself.  The dependent dataset type is kept explicit;
   no coercion to a fixed sample size is hidden in this interface. -/
theorem mechanismRisk_truncatedLaplaceRelease_dep_scaledRisk_tendsto_of_query_term
    {X : Type*} [MeasurableSpace X]
    (P : ∀ n : ℕ, Measure (Dataset X n))
    [hP : ∀ n, IsProbabilityMeasure (P n)]
    (q : ∀ n : ℕ, Dataset X n → ℝ)
    (hq : ∀ n, Measurable (q n))
    (θ κ L a : ℕ → ℝ) (C : ℝ)
    (hκ : ∀ n, 0 < κ n) (hL : ∀ n, 0 < L n)
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => a n *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0))
    (hnoise : Tendsto
      (fun n => a n *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (κ n) (L n)))
      atTop (𝓝 C)) :
    Tendsto
      (fun n => a n *
        (mechanismRisk
          (truncatedLaplaceRelease (q n) (hq n) (κ n) (L n)
            (hκ n) (hL n)) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 C) := by
  have hsum := hquery_term.add hnoise
  have hsum' : Tendsto
      (fun n => a n *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal +
          a n * (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (κ n) (L n)))
      atTop (𝓝 C) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [] with n
  rw [mechanismRisk_truncatedLaplaceRelease_toReal_eq_additive
    (P n) (q n) (hq n) (θ n) (κ n) (L n) (hκ n) (hL n) (hquery n)]
  ring

theorem mechanismRisk_truncatedLaplaceRelease_dep_scaledRisk_limsup_eq_of_query_term
    {X : Type*} [MeasurableSpace X]
    (P : ∀ n : ℕ, Measure (Dataset X n))
    [hP : ∀ n, IsProbabilityMeasure (P n)]
    (q : ∀ n : ℕ, Dataset X n → ℝ)
    (hq : ∀ n, Measurable (q n))
    (θ κ L a : ℕ → ℝ) (C : ℝ)
    (hκ : ∀ n, 0 < κ n) (hL : ∀ n, 0 < L n)
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => a n *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0))
    (hnoise : Tendsto
      (fun n => a n *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (κ n) (L n)))
      atTop (𝓝 C)) :
    limsup
      (fun n => a n *
        (mechanismRisk
          (truncatedLaplaceRelease (q n) (hq n) (κ n) (L n)
            (hκ n) (hL n)) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop = C := by
  exact (mechanismRisk_truncatedLaplaceRelease_dep_scaledRisk_tendsto_of_query_term
    P q hq θ κ L a C hκ hL hquery hquery_term hnoise).limsup_eq

/- A uniform bound on the query error turns the exact additive identity into a
   finite risk upper bound.  This is the risk-side interface needed when a
   profile-calibrated query is supplied by a separate construction. -/
theorem mechanismRisk_truncatedLaplaceRelease_le_of_query_error
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (q : Dataset X m → ℝ) (hq : Measurable q)
    (θ κ L R : ℝ) (hκ : 0 < κ) (hL : 0 < L) (hR : 0 ≤ R)
    (hbound : ∀ S : Dataset X m, |q S - θ| ≤ R) :
    mechanismRisk (truncatedLaplaceRelease q hq κ L hκ hL) P
        (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) ≤
      ENNReal.ofReal
        (R ^ 2 + (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L)) := by
  rw [mechanismRisk_truncatedLaplaceRelease_additive]
  have hquery :
      (∫⁻ S : Dataset X m, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) ≤
        ENNReal.ofReal (R ^ 2) := by
    calc
      (∫⁻ S : Dataset X m, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) ≤
          ∫⁻ _ : Dataset X m, ENNReal.ofReal (R ^ 2) ∂P := by
        apply lintegral_mono
        intro S
        apply ENNReal.ofReal_le_ofReal
        have hs := hbound S
        have hsquares : |q S - θ| ^ 2 ≤ R ^ 2 :=
          (sq_le_sq₀ (abs_nonneg (q S - θ)) hR).mpr hs
        simpa [sq_abs] using hsquares
      _ = ENNReal.ofReal (R ^ 2) := by
        simp
  calc
    (∫⁻ S : Dataset X m, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) +
        ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L) ≤
        ENNReal.ofReal (R ^ 2) +
          ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L) :=
      add_le_add_left hquery _
    _ = ENNReal.ofReal
        (R ^ 2 + (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L)) :=
      (ENNReal.ofReal_add (sq_nonneg R)
        (integral_nonneg (fun x => sq_nonneg x))).symm

end FormalDP
