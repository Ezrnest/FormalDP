import FormalDP.Privacy.Renyi
import Mathlib.Probability.Distributions.Gaussian.Real
import FormalDP.Privacy.ZCDP
import FormalDP.Probability.Gaussian
import FormalDP.Probability.BoundedStatistics
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Privacy / Gaussian

Exact Gaussian Rényi moments determine the noise variance required for zCDP.
-/

section

/-! Equal positive-variance scalar Gaussian likelihood ratios for `lem:gauss-composition`.
The variance parameter is v, not the standard deviation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP

theorem gaussianReal_ac_gaussianReal (μ ν : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    gaussianReal μ v ≪ gaussianReal ν v :=
  (gaussianReal_absolutelyContinuous μ hv).trans (gaussianReal_absolutelyContinuous' ν hv)

theorem gaussianPDFReal_ratio (μ ν x : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    gaussianPDFReal μ v x / gaussianPDFReal ν v x =
      Real.exp ((μ - ν) / v * x + (ν ^ 2 - μ ^ 2) / (2 * v)) := by
  have hvreal : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hc : (Real.sqrt (2 * Real.pi * v))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    positivity
  rw [gaussianPDFReal, gaussianPDFReal, mul_div_mul_left _ _ hc, ← Real.exp_sub]
  congr 1
  field_simp
  ring

theorem rnDeriv_gaussianReal_ratio (μ ν : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal μ v).rnDeriv (gaussianReal ν v) =ᵐ[gaussianReal ν v]
      fun x => ENNReal.ofReal (Real.exp ((μ - ν) / v * x + (ν ^ 2 - μ ^ 2) / (2 * v))) := by
  have hν := gaussianReal_absolutelyContinuous ν hv
  filter_upwards [Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous μ hv) hν,
    hν (rnDeriv_gaussianReal μ v), hν (rnDeriv_gaussianReal ν v)] with x hx hμx hνx
  rw [hx, hμx, hνx]
  change ENNReal.ofReal (gaussianPDFReal μ v x) / ENNReal.ofReal (gaussianPDFReal ν v x) = _
  rw [← ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos ν v x hv), gaussianPDFReal_ratio μ ν x v hv]
end FormalDP
end

end

section

/-! Exact scalar Gaussian Rényi moments at equal positive variance.
These are the scalar building blocks for `lem:gauss-composition`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP

theorem gaussian_lintegral_exp_affine (ν t c : ℝ) (v : ℝ≥0) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * x + c)) ∂gaussianReal ν v) =
      ENNReal.ofReal (Real.exp (ν * t + v * t ^ 2 / 2 + c)) := by
  have hi : Integrable (fun x => Real.exp (t * x + c)) (gaussianReal ν v) := by
    simpa only [Real.exp_add] using (integrable_exp_mul_gaussianReal t).mul_const (Real.exp c)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  congr 1
  simp_rw [Real.exp_add]
  rw [integral_mul_const]
  have hmgf : (∫ x, Real.exp (t * x) ∂gaussianReal ν v) = Real.exp (ν * t + v * t ^ 2 / 2) :=
    congrFun mgf_id_gaussianReal t
  rw [hmgf, Real.exp_add]

theorem renyiMoment_gaussianReal (a : RenyiOrder) (μ ν : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    renyiMoment a (gaussianReal μ v) (gaussianReal ν v) =
      ENNReal.ofReal (Real.exp ((a : ℝ) * ((a : ℝ) - 1) * (μ - ν) ^ 2 / (2 * v))) := by
  rw [renyiMoment_of_ac a _ _ (gaussianReal_ac_gaussianReal μ ν v hv)]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp
        (((a : ℝ) * (μ - ν) / v) * x + (a : ℝ) * (ν ^ 2 - μ ^ 2) / (2 * v)))
        ∂gaussianReal ν v := by
      apply lintegral_congr_ae
      filter_upwards [rnDeriv_gaussianReal_ratio μ ν v hv] with x hx
      rw [hx, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (zero_le_one.trans a.property.le),
        ← Real.exp_mul]
      congr 2
      ring
    _ = _ := by
      rw [gaussian_lintegral_exp_affine]
      congr 2
      have hvreal : (v : ℝ) ≠ 0 := by exact_mod_cast hv
      field_simp
      ring

theorem renyiDivergence_gaussianReal (a : RenyiOrder) (μ ν : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    renyiDivergence a (gaussianReal μ v) (gaussianReal ν v) =
      ((a : ℝ) * (μ - ν) ^ 2 / (2 * v) : ℝ) := by
  rw [renyiDivergence, renyiMoment_gaussianReal a μ ν v hv,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul]
  congr 1
  have ha : (a : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr a.property)
  field_simp
/-- Distinct deterministic outputs have infinite divergence: zero variance is not a
positive-variance formula with division by zero. -/
theorem renyiDivergence_gaussianReal_zero_of_ne (a : RenyiOrder) (μ ν : ℝ) (hμν : μ ≠ ν) :
    renyiDivergence a (gaussianReal μ 0) (gaussianReal ν 0) = ⊤ := by
  apply renyiDivergence_of_not_ac
  simp only [gaussianReal_zero_var]
  intro h
  have hz : (Measure.dirac ν : Measure ℝ) {μ} = 0 := by simp [hμν.symm]
  have hh := h hz
  simp at hh

theorem renyiDivergence_gaussianReal_zero (a : RenyiOrder) (μ ν : ℝ) :
    renyiDivergence a (gaussianReal μ 0) (gaussianReal ν 0) =
      if μ = ν then 0 else ⊤ := by
  split_ifs with h
  · subst ν
    exact renyiDivergence_self a _
  · exact renyiDivergence_gaussianReal_zero_of_ne a μ ν h
end FormalDP
end

end

section

/-! Finite-product Rényi moments and exact independent-coordinate Gaussian constants. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X]

/-- Full finite products, including the empty product and infinite component moments. -/
theorem renyiMoment_pi (a : RenyiOrder) (n : ℕ) (P Q : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    renyiMoment a (Measure.pi P) (Measure.pi Q) = ∏ i, renyiMoment a (P i) (Q i) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty P, Measure.pi_of_empty Q]
    simp [renyiMoment_self]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    rw [← renyiMoment_measurableEquiv a (Measure.pi P) (Measure.pi Q) e,
      (measurePreserving_piFinSuccAbove P 0).map_eq,
      (measurePreserving_piFinSuccAbove Q 0).map_eq,
      renyiMoment_prod, ih, Fin.prod_univ_succ]
    rfl

/-- Independent coordinates with common positive variance have additive squared-mean costs. -/
theorem renyiMoment_gaussian_pi (a : RenyiOrder) (n : ℕ) (μ ν : Fin n → ℝ)
    (v : ℝ≥0) (hv : v ≠ 0) :
    renyiMoment a (Measure.pi (fun i => gaussianReal (μ i) v))
      (Measure.pi (fun i => gaussianReal (ν i) v)) =
      ENNReal.ofReal (Real.exp ((a : ℝ) * ((a : ℝ) - 1) *
        (∑ i, (μ i - ν i) ^ 2) / (2 * v))) := by
  rw [renyiMoment_pi]
  simp_rw [renyiMoment_gaussianReal a _ _ v hv]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  simp only [Finset.mul_sum, Finset.sum_div]

theorem renyiDivergence_gaussian_pi (a : RenyiOrder) (n : ℕ) (μ ν : Fin n → ℝ)
    (v : ℝ≥0) (hv : v ≠ 0) :
    renyiDivergence a (Measure.pi (fun i => gaussianReal (μ i) v))
      (Measure.pi (fun i => gaussianReal (ν i) v)) =
      ((a : ℝ) * (∑ i, (μ i - ν i) ^ 2) / (2 * v) : ℝ) := by
  rw [renyiDivergence, renyiMoment_gaussian_pi a n μ ν v hv,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul]
  congr 1
  have ha : (a : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr a.property)
  field_simp
end FormalDP
end

end

section

/-! The scalar Gaussian mechanism, with the exact variance calibration from
`lem:gauss-composition`. The multivariate case and adaptive composition remain separate. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- Release a measurable scalar query with Gaussian noise of variance v. -/
def scalarGaussianMechanism (f : Dataset X n → ℝ) (hf : Measurable f) (v : ℝ≥0) :
    Mechanism X ℝ n where
  kernel := { toFun := fun S => gaussianReal (f S) v
              measurable' := measurable_gaussianReal.comp (hf.prodMk measurable_const) }
  markov := ⟨fun S => by
    change IsProbabilityMeasure (gaussianReal (f S) v)
    infer_instance⟩

theorem scalarGaussianMechanism_apply (f : Dataset X n → ℝ) (hf : Measurable f)
    (v : ℝ≥0) (S : Dataset X n) :
    (scalarGaussianMechanism f hf v).kernel S = gaussianReal (f S) v := rfl

theorem isZCDP_scalarGaussian_of_sq_bound (f : Dataset X n → ℝ) (hf : Measurable f)
    (v : ℝ≥0) (hv : v ≠ 0) (ρ : ℝ)
    (hsens : ∀ S T, Adjacent S T → (f S - f T) ^ 2 ≤ 2 * (v : ℝ) * ρ) :
    IsZCDP (scalarGaussianMechanism f hf v) ρ := by
  intro S T hST a
  rw [scalarGaussianMechanism_apply, scalarGaussianMechanism_apply,
    renyiDivergence_gaussianReal a _ _ v hv]
  apply EReal.coe_le_coe
  have hvpos : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  apply (div_le_iff₀ (by positivity : 0 < 2 * (v : ℝ))).mpr
  have h := mul_le_mul_of_nonneg_left (hsens S T hST) (zero_le_one.trans a.property.le)
  nlinarith

/-- Positive sensitivity bound Δ and positive budget ρ give variance Δ²/(2ρ). -/
theorem isZCDP_scalarGaussian_calibrated_of_pos (f : Dataset X n → ℝ) (hf : Measurable f)
    (Δ ρ : ℝ) (hΔ : 0 < Δ) (hρ : 0 < ρ)
    (hsens : ∀ S T, Adjacent S T → |f S - f T| ≤ Δ) :
    IsZCDP (scalarGaussianMechanism f hf (Real.toNNReal (Δ ^ 2 / (2 * ρ)))) ρ := by
  have hvpos : 0 < Δ ^ 2 / (2 * ρ) := by positivity
  apply isZCDP_scalarGaussian_of_sq_bound
  · exact ne_of_gt (Real.toNNReal_pos.mpr hvpos)
  · intro S T hST
    rw [Real.coe_toNNReal _ hvpos.le]
    have hsq : (f S - f T) ^ 2 ≤ Δ ^ 2 := (sq_le_sq).mpr (by simpa [abs_of_pos hΔ] using hsens S T hST)
    have heq : 2 * (Δ ^ 2 / (2 * ρ)) * ρ = Δ ^ 2 := by field_simp
    rwa [heq]
/-- Zero-noise privacy holds precisely when no adjacent pair changes the query. -/
theorem isZCDP_scalarGaussian_zero_iff (f : Dataset X n → ℝ) (hf : Measurable f)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsZCDP (scalarGaussianMechanism f hf 0) ρ ↔ ∀ S T, Adjacent S T → f S = f T := by
  constructor
  · intro h S T hST
    by_contra hne
    have hb := h S T hST ⟨2, by norm_num⟩
    rw [scalarGaussianMechanism_apply, scalarGaussianMechanism_apply,
      renyiDivergence_gaussianReal_zero_of_ne _ _ _ hne] at hb
    exact EReal.coe_ne_top _ (top_le_iff.mp hb)
  · intro h S T hST a
    rw [scalarGaussianMechanism_apply, scalarGaussianMechanism_apply, h S T hST,
      renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (zero_le_one.trans a.property.le) hρ)

/-- Exact scalar calibration, including the zero-sensitivity endpoint. -/
theorem isZCDP_scalarGaussian_calibrated (f : Dataset X n → ℝ) (hf : Measurable f)
    (Δ ρ : ℝ) (hΔ : 0 ≤ Δ) (hρ : 0 < ρ)
    (hsens : ∀ S T, Adjacent S T → |f S - f T| ≤ Δ) :
    IsZCDP (scalarGaussianMechanism f hf (Real.toNNReal (Δ ^ 2 / (2 * ρ)))) ρ := by
  rcases hΔ.eq_or_lt with hzero | hpos
  · have hΔzero : Δ = 0 := hzero.symm
    subst Δ
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, Real.toNNReal_zero]
    apply (isZCDP_scalarGaussian_zero_iff f hf ρ hρ.le).mpr
    intro S T hST
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (hsens S T hST))
  · exact isZCDP_scalarGaussian_calibrated_of_pos f hf Δ ρ hpos hρ hsens
end FormalDP
end

end

section

/-! Equal-variance independent Gaussian coordinates in the Euclidean output space. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP
variable {d : ℕ}

/-- Passing to Euclidean coordinates introduces no dimension or normalization factor. -/
theorem renyiMoment_coordinateGaussian (a : RenyiOrder) (μ ν : E d)
    (v : ℝ≥0) (hv : v ≠ 0) :
    renyiMoment a (coordinateGaussian μ v) (coordinateGaussian ν v) =
      ENNReal.ofReal (Real.exp ((a : ℝ) * ((a : ℝ) - 1) * ‖μ - ν‖ ^ 2 / (2 * v))) := by
  rw [coordinateGaussian, coordinateGaussian, renyiMoment_measurableEquiv,
    renyiMoment_gaussian_pi a d _ _ v hv]
  congr 3
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem renyiDivergence_coordinateGaussian (a : RenyiOrder) (μ ν : E d)
    (v : ℝ≥0) (hv : v ≠ 0) :
    renyiDivergence a (coordinateGaussian μ v) (coordinateGaussian ν v) =
      ((a : ℝ) * ‖μ - ν‖ ^ 2 / (2 * v) : ℝ) := by
  rw [renyiDivergence, renyiMoment_coordinateGaussian a μ ν v hv,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul]
  congr 1
  have ha : (a : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr a.property)
  field_simp

end FormalDP
end

end

section

/-! Finite-dimensional Gaussian query release from `lem:gauss-composition`.
Independent centered noise is added to the whole Euclidean query. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {n d : ℕ}

/-- A measurable query and independent centered Gaussian noise, followed by vector addition. -/
def gaussianMechanism (f : Dataset X n → E d) (hf : Measurable f) (v : ℝ≥0) :
    Mechanism X (E d) n where
  kernel := ((Kernel.deterministic f hf) ×ₖ
    (Kernel.const (Dataset X n) (coordinateGaussian (0 : E d) v))).map (fun z => z.1 + z.2)
  markov := Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem gaussianMechanism_apply (f : Dataset X n → E d) (hf : Measurable f)
    (v : ℝ≥0) (S : Dataset X n) :
    (gaussianMechanism f hf v).kernel S = coordinateGaussian (f S) v := by
  unfold gaussianMechanism
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (coordinateGaussian_eq_add_noise (f S) v).symm

theorem isZCDP_gaussian_of_sq_bound (f : Dataset X n → E d) (hf : Measurable f)
    (v : ℝ≥0) (hv : v ≠ 0) (ρ : ℝ)
    (hsens : ∀ S T, Adjacent S T → ‖f S - f T‖ ^ 2 ≤ 2 * (v : ℝ) * ρ) :
    IsZCDP (gaussianMechanism f hf v) ρ := by
  intro S T hST a
  rw [gaussianMechanism_apply, gaussianMechanism_apply, renyiDivergence_coordinateGaussian a _ _ v hv]
  apply EReal.coe_le_coe
  have hvpos : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  apply (div_le_iff₀ (by positivity : 0 < 2 * (v : ℝ))).mpr
  have h := mul_le_mul_of_nonneg_left (hsens S T hST) (zero_le_one.trans a.property.le)
  nlinarith

/-- Positive-sensitivity Euclidean calibration, with no dimension-dependent budget factor. -/
theorem isZCDP_gaussian_calibrated_of_pos (f : Dataset X n → E d) (hf : Measurable f)
    (Δ ρ : ℝ) (hΔ : 0 < Δ) (hρ : 0 < ρ)
    (hsens : ∀ S T, Adjacent S T → ‖f S - f T‖ ≤ Δ) :
    IsZCDP (gaussianMechanism f hf (Real.toNNReal (Δ ^ 2 / (2 * ρ)))) ρ := by
  have hvpos : 0 < Δ ^ 2 / (2 * ρ) := by positivity
  apply isZCDP_gaussian_of_sq_bound
  · exact ne_of_gt (Real.toNNReal_pos.mpr hvpos)
  · intro S T hST
    rw [Real.coe_toNNReal _ hvpos.le]
    have hsq : ‖f S - f T‖ ^ 2 ≤ Δ ^ 2 := by
      nlinarith [hsens S T hST, norm_nonneg (f S - f T)]
    have heq : 2 * (Δ ^ 2 / (2 * ρ)) * ρ = Δ ^ 2 := by field_simp
    rwa [heq]

/-- Zero sensitivity is covered by the actual degenerate Gaussian law. -/
theorem isZCDP_gaussian_calibrated (f : Dataset X n → E d) (hf : Measurable f)
    (Δ ρ : ℝ) (hΔ : 0 ≤ Δ) (hρ : 0 < ρ)
    (hsens : ∀ S T, Adjacent S T → ‖f S - f T‖ ≤ Δ) :
    IsZCDP (gaussianMechanism f hf (Real.toNNReal (Δ ^ 2 / (2 * ρ)))) ρ := by
  rcases hΔ.eq_or_lt with hzero | hpos
  · have hΔzero : Δ = 0 := hzero.symm
    subst Δ
    intro S T hST a
    have heq : f S = f T := sub_eq_zero.mp (norm_le_zero_iff.mp (hsens S T hST))
    rw [gaussianMechanism_apply, gaussianMechanism_apply, heq, renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (zero_le_one.trans a.property.le) hρ.le)
  · exact isZCDP_gaussian_calibrated_of_pos f hf Δ ρ hpos hρ hsens
end FormalDP
end

end
