import FormalDP.Probability.IID
import Mathlib.Probability.Moments.Variance

/-!
# Means and variance bounds for independent releases

The bound is an upper bound on the centered variance. No independence
between different coordinates of a single release is needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

structure MeanVariance {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (m v : ℝ) : Prop where
  memLp : MemLp f 2 μ
  mean : ∫ x, f x ∂μ = m
  var_le : Var[f; μ] ≤ v

namespace MeanVariance
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → ℝ} {g : Y → ℝ} {m v b w : ℝ}

theorem mono (h : MeanVariance μ f m v) (hw : v ≤ w) :
    MeanVariance μ f m w := ⟨h.memLp, h.mean, h.var_le.trans hw⟩

theorem sq_error (h : MeanVariance μ f m v) :
    (∫ x, (f x - m)^2 ∂μ) ≤ v := by
  have hh := h.var_le
  rwa [variance_eq_integral h.memLp.aemeasurable, h.mean] at hh

theorem scale (h : MeanVariance μ f m v) (c : ℝ) :
    MeanVariance μ (fun x => c * f x) (c * m) (c^2 * v) :=
  ⟨h.memLp.const_mul c, by rw [integral_const_mul, h.mean],
    by rw [variance_const_mul]; exact mul_le_mul_of_nonneg_left h.var_le (sq_nonneg _)⟩

theorem comp {T : Y → X} (h : MeanVariance μ f m v) (hT : MeasurePreserving T ν μ) :
    MeanVariance ν (fun y => f (T y)) m v := by
  refine ⟨h.memLp.comp_measurePreserving hT, ?_, ?_⟩
  · have hm := integral_map (f := f) hT.measurable.aemeasurable
      (by rw [hT.map_eq]; exact h.memLp.aestronglyMeasurable)
    rw [hT.map_eq, h.mean] at hm
    exact hm.symm
  · rw [hT.variance_fun_comp h.memLp.aemeasurable]
    exact h.var_le

theorem map {T : X → Y} (h : MeanVariance μ (g ∘ T) m v)
    (hT : Measurable T) (hg : Measurable g) :
    MeanVariance (μ.map T) g m v := by
  have hp : MeasurePreserving T μ (μ.map T) := ⟨hT, rfl⟩
  refine ⟨(memLp_map_measure_iff hg.aestronglyMeasurable hT.aemeasurable).mpr h.memLp, ?_, ?_⟩
  · rw [integral_map hT.aemeasurable hg.aestronglyMeasurable]
    exact h.mean
  · rw [← hp.variance_fun_comp hg.aemeasurable]
    exact h.var_le

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem constant (μ : Measure X) [IsProbabilityMeasure μ] (a : ℝ) :
    MeanVariance μ (fun _ => a) a 0 :=
  ⟨memLp_const _, by simp, by rw [variance_eq_integral measurable_const.aemeasurable]; simp⟩

theorem add_prod (h : MeanVariance μ f m v) (h' : MeanVariance ν g b w) :
    MeanVariance (μ.prod ν) (fun z => f z.1 + g z.2) (m + b) (v + w) := by
  have hl := h.memLp.comp_fst ν
  have hr := h'.memLp.comp_snd μ
  refine ⟨hl.add hr, ?_, (variance_add_prod h.memLp h'.memLp).trans_le
    (add_le_add h.var_le h'.var_le)⟩
  rw [integral_add (hl.integrable (by norm_num)) (hr.integrable (by norm_num)),
    integral_fun_fst, integral_fun_snd, h.mean, h'.mean]
  simp

section
variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {F : (i : ι) → Ω i → ℝ} {a s : ι → ℝ}

theorem sum_pi (h : ∀ i, MeanVariance (P i) (F i) (a i) (s i)) :
    MeanVariance (Measure.pi P) (fun z => ∑ i, F i (z i)) (∑ i, a i) (∑ i, s i) := by
  have he (i : ι) := (h i).comp (measurePreserving_eval P i)
  refine ⟨memLp_finsetSum _ (fun i _ => (he i).memLp), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => (he i).memLp.integrable (by norm_num))]
    exact Finset.sum_congr rfl fun i _ => (he i).mean
  · have hv := variance_sum_pi (μ := P) (X := F) (fun i => (h i).memLp)
    rw [show (fun z : ∀ i, Ω i => ∑ i, F i (z i)) =
      (∑ i, fun z => F i (z i)) by ext; simp, hv]
    exact Finset.sum_le_sum fun i _ => (h i).var_le

theorem weighted_pi (h : ∀ i, MeanVariance (P i) (F i) (a i) (s i)) (c : ι → ℝ) :
    MeanVariance (Measure.pi P) (fun z => ∑ i, c i * F i (z i))
      (∑ i, c i * a i) (∑ i, c i^2 * s i) :=
  sum_pi (fun i => (h i).scale (c i))

end

theorem average (h : MeanVariance μ f m v) {n : ℕ} (hn : 0 < n) :
    MeanVariance (Measure.pi (fun _ : Fin n => μ))
      (fun z => (n : ℝ)⁻¹ * ∑ i, f (z i)) m (v / n) := by
  have h' := (sum_pi (P := fun _ : Fin n => μ) (F := fun _ => f)
    (a := fun _ => m) (s := fun _ => v) (fun _ => h)).scale (n : ℝ)⁻¹
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  convert! h' using 1 <;> field_simp

/-- Squared risk about a target that may differ from the mean. -/
theorem biased_sq_error (h : MeanVariance μ f m v) (a : ℝ) :
    (∫ x, (f x - a)^2 ∂μ) ≤ v + (m - a)^2 := by
  have ha : MemLp (fun x => f x - a) 2 μ := h.memLp.sub (memLp_const _)
  have he := variance_eq_sub ha
  rw [variance_sub_const h.memLp.aestronglyMeasurable, integral_sub
    (h.memLp.integrable (by norm_num)) (integrable_const _),
    integral_const, probReal_univ, one_smul, h.mean] at he
  exact sub_le_iff_le_add.mp (he.symm.trans_le h.var_le)

/-- The squared bias is charged separately. The coordinates of the
observation may be arbitrarily dependent. -/
theorem vector_biased_risk {p : ℕ} {T : X → E p} {m : Fin p → ℝ} {e : Fin p → ℝ}
    (h : ∀ i, MeanVariance μ (fun x => T x i) (m i) (e i)) (θ : E p) :
    (∫⁻ x, ENNReal.ofReal (‖T x - θ‖^2) ∂μ) ≤
      ENNReal.ofReal (∑ i, (e i + (m i - θ i)^2)) := by
  have hi (i) : Integrable (fun x => (T x i - θ i)^2) μ :=
    ((h i).memLp.sub (memLp_const _)).integrable_sq
  have he : (fun x => ‖T x - θ‖^2) = fun x => ∑ i, (T x i - θ i)^2 := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hi' : Integrable (fun x => ‖T x - θ‖^2) μ := by
    rw [he]
    exact integrable_finsetSum _ fun i _ => hi i
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (Filter.Eventually.of_forall fun x => sq_nonneg _), he,
    integral_finsetSum _ (fun i _ => hi i)]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => (h i).biased_sq_error _)

theorem vector_risk {p : ℕ} {T : X → E p} {θ : E p} {e : Fin p → ℝ}
    (h : ∀ i, MeanVariance μ (fun x => T x i) (θ i) (e i)) :
    (∫⁻ x, ENNReal.ofReal (‖T x - θ‖^2) ∂μ) ≤ ENNReal.ofReal (∑ i, e i) := by
  simpa using vector_biased_risk (T := T) (m := θ.ofLp) h θ

end MeanVariance
end FormalDP
end
