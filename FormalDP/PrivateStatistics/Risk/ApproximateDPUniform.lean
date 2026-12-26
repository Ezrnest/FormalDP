import FormalDP.Privacy.ApproximateDPUniform
import FormalDP.Statistics.Decision.QuadraticRisk

/-!
# PrivateStatistics / Risk / ApproximateDPUniform

Exact risk and scale identities for the centred uniform endpoint of the
approximate-DP release.  The results here keep the risk as the existing
extended nonnegative mechanism risk; no asymptotic approximation is hidden in
the conditional moment calculation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- The conditional squared error of a uniform location law.  The first term
is the deterministic location error and the second is the centred-noise
variance. -/
theorem uniformLocationLaw_squaredError (μ θ b : ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((z - θ) ^ 2) ∂uniformLocationLaw μ b) =
      ENNReal.ofReal ((μ - θ) ^ 2 + b ^ 2 / 12) := by
  have hcomp : Integrable
      ((fun z : ℝ => (z - θ) ^ 2) ∘ (fun z : ℝ => μ + b * z)) uniformHalfLaw := by
    rw [uniformHalfLaw]
    change Integrable (fun z : ℝ => (μ + b * z - θ) ^ 2)
      (volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)))
    apply (show ContinuousOn (fun z : ℝ => (μ + b * z - θ) ^ 2)
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) by fun_prop).integrableOn_Icc.integrable
  have hi : Integrable (fun z : ℝ => (z - θ) ^ 2)
      (uniformLocationLaw μ b) := by
    rw [uniformLocationLaw]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hcomp
  have hbase : Integrable (fun _ : ℝ => (μ - θ) ^ 2) uniformHalfLaw :=
    integrable_const _
  have hlin : Integrable (fun z : ℝ => 2 * (μ - θ) * (b * z)) uniformHalfLaw := by
    simpa [mul_assoc] using
      (uniformHalfLaw_integrable_id.const_mul (2 * (μ - θ) * b))
  have hsq : Integrable (fun z : ℝ => b ^ 2 * z ^ 2) uniformHalfLaw := by
    simpa using uniformHalfLaw_integrable_sq.const_mul (b ^ 2)
  have hInt :
      (∫ z : ℝ, (z - θ) ^ 2 ∂uniformLocationLaw μ b) =
        (μ - θ) ^ 2 + b ^ 2 / 12 := by
    rw [uniformLocationLaw, integral_map (by fun_prop) (by fun_prop)]
    have hfun : (fun z : ℝ => (μ + b * z - θ) ^ 2) =
        (fun z : ℝ => (μ - θ) ^ 2 + 2 * (μ - θ) * (b * z) + b ^ 2 * z ^ 2) := by
      funext z
      ring
    have hsplit :
        (fun z : ℝ => (μ - θ) ^ 2 + 2 * (μ - θ) * (b * z) + b ^ 2 * z ^ 2) =
          (fun z : ℝ => (μ - θ) ^ 2 + 2 * (μ - θ) * (b * z)) +
            (fun z : ℝ => b ^ 2 * z ^ 2) := by
      funext z
      rfl
    have hsplit' :
        (fun z : ℝ => (μ - θ) ^ 2 + 2 * (μ - θ) * (b * z)) =
          (fun z : ℝ => (μ - θ) ^ 2) +
            (fun z : ℝ => 2 * (μ - θ) * (b * z)) := by
      funext z
      rfl
    rw [hfun, hsplit]
    have hfirst : Integrable
        (fun z : ℝ => (μ - θ) ^ 2 + 2 * (μ - θ) * (b * z)) uniformHalfLaw := by
      simpa [hsplit'] using hbase.add hlin
    have hfirst_integral :
        (∫ z : ℝ, (fun z : ℝ => (μ - θ) ^ 2 +
          2 * (μ - θ) * (b * z)) z ∂uniformHalfLaw) =
          (∫ z : ℝ, (fun z : ℝ => (μ - θ) ^ 2) z ∂uniformHalfLaw) +
            ∫ z : ℝ, (fun z : ℝ => 2 * (μ - θ) * (b * z)) z ∂uniformHalfLaw := by
      rw [hsplit']
      change (∫ z : ℝ, (μ - θ) ^ 2 + 2 * (μ - θ) * (b * z)
        ∂uniformHalfLaw) =
        (∫ z : ℝ, (μ - θ) ^ 2 ∂uniformHalfLaw) +
          ∫ z : ℝ, 2 * (μ - θ) * (b * z) ∂uniformHalfLaw
      exact integral_add hbase hlin
    calc
      _ = (∫ z : ℝ, (fun z : ℝ => (μ - θ) ^ 2 +
          2 * (μ - θ) * (b * z)) z ∂uniformHalfLaw) +
          ∫ z : ℝ, (fun z : ℝ => b ^ 2 * z ^ 2) z ∂uniformHalfLaw :=
        integral_add hfirst hsq
      _ = ((∫ z : ℝ, (fun _ : ℝ => (μ - θ) ^ 2) z ∂uniformHalfLaw) +
          ∫ z : ℝ, (fun z : ℝ => 2 * (μ - θ) * (b * z)) z ∂uniformHalfLaw) +
          ∫ z : ℝ, (fun z : ℝ => b ^ 2 * z ^ 2) z ∂uniformHalfLaw := by
        exact congrArg (fun x => x + ∫ z : ℝ, (fun z : ℝ => b ^ 2 * z ^ 2)
          z ∂uniformHalfLaw) hfirst_integral
      _ = (μ - θ) ^ 2 + b ^ 2 / 12 := by
        have hlinint : (∫ z : ℝ, b * z ∂uniformHalfLaw) = 0 := by
          rw [integral_const_mul, uniformHalfLaw_integral_id, mul_zero]
        have hlinint' : (∫ z : ℝ, (fun z : ℝ => 2 * (μ - θ) * (b * z)) z
            ∂uniformHalfLaw) = 0 := by
          change (∫ z : ℝ, 2 * (μ - θ) * (b * z) ∂uniformHalfLaw) = 0
          rw [integral_const_mul, hlinint, mul_zero]
        have hsqint : (∫ z : ℝ, (fun z : ℝ => b ^ 2 * z ^ 2) z
            ∂uniformHalfLaw) =
            b ^ 2 * (1 / 12) := by
          change (∫ z : ℝ, b ^ 2 * z ^ 2 ∂uniformHalfLaw) = _
          rw [integral_const_mul, uniformHalfLaw_integral_sq]
        rw [integral_const, hlinint', hsqint]
        simp
        ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun z => sq_nonneg (z - θ)))]
  rw [hInt]

/-- The centred case of `uniformLocationLaw_squaredError`. -/
theorem uniformLocationLaw_squaredLoss (θ b : ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((z - θ) ^ 2) ∂uniformLocationLaw θ b) =
      ENNReal.ofReal (b ^ 2 / 12) := by
  simpa using uniformLocationLaw_squaredError θ θ b

/-- Exact risk assembly for a general scalar query.  The sample error and the
independent centred-uniform noise contribute additively, with no moment or
privacy assumption on the query. -/
theorem mechanismRisk_uniformRelease_additive (P : Measure (Dataset X m))
    [IsProbabilityMeasure P] (q : Dataset X m → ℝ) (hq : Measurable q)
    (θ b : ℝ) :
    mechanismRisk (uniformRelease q hq b) P
        (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) =
      (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) +
        ENNReal.ofReal (b ^ 2 / 12) := by
  unfold mechanismRisk
  simp_rw [uniformRelease_apply, uniformLocationLaw_squaredError]
  have hqerr : Measurable
      (fun S : Dataset X m => ENNReal.ofReal ((q S - θ) ^ 2)) := by
    fun_prop
  calc
    (∫⁻ (S : Dataset X m),
        ENNReal.ofReal ((q S - θ) ^ 2 + b ^ 2 / 12) ∂P) =
        ∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) +
          ENNReal.ofReal (b ^ 2 / 12) ∂P := by
      apply lintegral_congr
      intro S
      rw [ENNReal.ofReal_add]
      · positivity
      · positivity
    _ = (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) +
        ENNReal.ofReal (b ^ 2 / 12) := by
      rw [lintegral_add_left hqerr]
      simp

/-- A constant query followed by uniform noise has exactly the uniform noise
risk.  This is an actual mechanism-risk identity for every probability sample
law, including arbitrary sample size and arbitrary data space. -/
theorem mechanismRisk_uniformRelease_constant (P : Measure (Dataset X m))
    [IsProbabilityMeasure P] (θ b : ℝ) :
    mechanismRisk
        (uniformRelease (fun _ : Dataset X m => θ) measurable_const b) P
        (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) =
      ENNReal.ofReal (b ^ 2 / 12) := by
  unfold mechanismRisk
  simp_rw [uniformRelease_apply, uniformLocationLaw_squaredLoss]
  simp

/-- The centred uniform endpoint is `(0, δ)`-DP for a constant query at every
positive additive budget.  The scale is written as `1 / δ`, matching the
finite-budget endpoint in the DP manuscript. -/
theorem isApproxDP_uniformRelease_constant
    (θ δ : ℝ) (hδ : 0 < δ) :
    IsApproxDP
      (uniformRelease (fun _ : Dataset X m => θ) measurable_const (1 / δ)) 0 δ := by
  apply isApproxDP_uniformRelease_of_sensitivity
    (fun _ : Dataset X m => θ) measurable_const (by positivity) hδ.le
  intro S T hST
  simpa using hδ.le

end FormalDP
