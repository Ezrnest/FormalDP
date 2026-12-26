import FormalDP.Privacy.Gaussian
import FormalDP.Privacy.ParallelZCDP

/-!
# Independent Gaussian releases with a bound on the number of changed coordinates

The sensitivities may differ across coordinates. Zero sensitivity gives a
deterministic release at that coordinate and incurs no privacy cost.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FormalDP.SparseGaussian

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Coordinate variance when at most r coordinates change. -/
def sparseVariance (r : ℕ) (ρ δ : ℝ) : ℝ≥0 :=
  (r * δ^2 / (2 * ρ)).toNNReal

variable {r : ℕ} {ρ : ℝ}

theorem sparseVariance_val (r : ℕ) (hρ : 0 < ρ) (δ : ℝ) :
    (sparseVariance r ρ δ : ℝ) = r * δ^2 / (2 * ρ) :=
  Real.coe_toNNReal _ (by positivity)

theorem sparseVariance_cost (a : RenyiOrder) (hr : 0 < r) (hρ : 0 < ρ)
    {x y δ : ℝ} (h : |x - y| ≤ δ) :
    renyiDivergence a (gaussianReal x (sparseVariance r ρ δ))
      (gaussianReal y (sparseVariance r ρ δ)) ≤ ((a : ℝ) * ρ / r : ℝ) := by
  have ha : 0 < (a : ℝ) := zero_lt_one.trans a.property
  by_cases hd : δ = 0
  · rw [hd] at h
    rw [sub_eq_zero.mp (abs_nonpos_iff.mp h), renyiDivergence_self, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    positivity
  have hv : 0 < (sparseVariance r ρ δ : ℝ) := by
    rw [sparseVariance_val r hρ]
    positivity
  rw [renyiDivergence_gaussianReal _ _ _ _ (by exact_mod_cast hv.ne'), EReal.coe_le_coe_iff]
  calc
    _ ≤ (a : ℝ) * δ^2 / (2 * (sparseVariance r ρ δ : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (h.trans (le_abs_self _))) ha.le) (by positivity)
    _ = _ := by rw [sparseVariance_val r hρ]; field_simp

/-- Tensorization with a support that can depend on the ordered pair of inputs. -/
theorem sparseGaussian_bound (a : RenyiOrder) (hr : 0 < r) (hρ : 0 < ρ)
    {u v δ : ι → ℝ} (h : ∀ i, |u i - v i| ≤ δ i)
    (hs : ∃ S : Finset ι, S.card ≤ r ∧ ∀ i ∉ S, u i = v i) :
    renyiDivergence a (Measure.pi fun i => gaussianReal (u i) (sparseVariance r ρ (δ i)))
      (Measure.pi fun i => gaussianReal (v i) (sparseVariance r ρ (δ i))) ≤
        ((a : ℝ) * ρ : ℝ) := by
  classical
  obtain ⟨S, hS, hEq⟩ := hs
  let c := fun i => if i ∈ S then (a : ℝ) * ρ / r else 0
  refine (renyiDivergence_fintype_le a _ _ c ?_).trans (EReal.coe_le_coe_iff.mpr ?_)
  · intro i
    by_cases hi : i ∈ S
    · simpa only [c, hi, ite_true] using sparseVariance_cost a hr hρ (h i)
    · simp [c, hi, hEq i hi, renyiDivergence_self]
  · have ha : 0 < (a : ℝ) := zero_lt_one.trans a.property
    simp only [c, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (r : ℝ) * ((a : ℝ) * ρ / r) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity)
      _ = _ := by field_simp

/-- Independent standard normals can be generated before seeing the means or variances. -/
theorem gaussianProduct_map (u : ι → ℝ) (v : ι → ℝ≥0) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map
      (fun z i => u i + Real.sqrt (v i) * z i) =
      Measure.pi (fun i => gaussianReal (u i) (v i)) := by
  rw [Measure.pi_map_pi (f := fun i t => u i + Real.sqrt (v i) * t)
    (fun _ => by fun_prop)]
  congr 1
  funext i
  have h : NNReal.mk (Real.sqrt (v i) ^ 2) (sq_nonneg _) = v i :=
    NNReal.eq (Real.sq_sqrt (v i).val_nonneg)
  change ((gaussianReal 0 1).map
    ((fun x => u i + x) ∘ (fun x => Real.sqrt (v i) * x))) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one, h]

theorem gaussianProduct_measurable {X : Type*} [MeasurableSpace X]
    {u : X → ι → ℝ} {v : X → ι → ℝ≥0} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => Measure.pi fun i => gaussianReal (u x i) (v x i)) :=
  measurable_pi_probability (fun x i => gaussianReal (u x i) (v x i))
    (fun i => measurable_gaussianReal.comp (((measurable_pi_apply i).comp hu).prodMk
      ((measurable_pi_apply i).comp hv)))

variable {X : Type*} [MeasurableSpace X] {R : X → X → Prop}

/-- The variances are fixed across the compared inputs. -/
def release (u : X → ι → ℝ) (hu : Measurable u) (δ : ι → ℝ) (r : ℕ) (ρ : ℝ) :
    Kernel X (ι → ℝ) where
  toFun x := Measure.pi fun i => gaussianReal (u x i) (sparseVariance r ρ (δ i))
  measurable' := gaussianProduct_measurable hu (measurable_const (a := fun i =>
    sparseVariance r ρ (δ i)))

theorem release_apply (u : X → ι → ℝ) (hu : Measurable u) (δ : ι → ℝ) (r : ℕ) (ρ : ℝ) (x : X) :
    release u hu δ r ρ x = Measure.pi fun i => gaussianReal (u x i) (sparseVariance r ρ (δ i)) := rfl

instance (u : X → ι → ℝ) (hu : Measurable u) (δ : ι → ℝ) (r : ℕ) (ρ : ℝ) :
    IsMarkovKernel (release u hu δ r ρ) where
  isProbabilityMeasure x := by rw [release_apply]; infer_instance

/-- A zero support bound forces identical means and permits deterministic release. -/
theorem private_release {u : X → ι → ℝ} (hu : Measurable u) {δ : ι → ℝ} (hρ : 0 < ρ)
    (h : ∀ x y, R x y → ∀ i, |u x i - u y i| ≤ δ i)
    (hs : ∀ x y, R x y → ∃ S : Finset ι, S.card ≤ r ∧ ∀ i ∉ S, u x i = u y i) :
    IsZCDPKernel (release u hu δ r ρ) R ρ := by
  intro x y hxy a
  rw [release_apply, release_apply]
  rcases Nat.eq_zero_or_pos r with hr | hr
  · obtain ⟨S, hc, he⟩ := hs x y hxy
    have hempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hr ▸ hc))
    have hu' : u x = u y := funext fun i => he i (by simp [hempty])
    rw [hu', renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (zero_le_one.trans a.property.le) hρ.le)
  · exact sparseGaussian_bound a hr hρ (h x y hxy) (hs x y hxy)

end
end FormalDP.SparseGaussian
