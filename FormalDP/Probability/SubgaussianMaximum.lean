import FormalDP.Probability.Gaussian
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic

/-!
# Second moment of the largest of finitely many sub-Gaussian coordinates

The bound needs no independence between coordinates. The final application
averages independent Gaussian vectors across sites, allowing arbitrary
other variables on each site's probability space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace SubgaussianMaximum

def factor (p : ℕ) := 1 + Real.log ((p:ℝ) + 1)

theorem one_le_factor (p : ℕ) : 1 ≤ factor p :=
  le_add_of_nonneg_right (Real.log_nonneg (by simp))

theorem factor_pos (p : ℕ) : 0 < factor p := zero_lt_one.trans_le (one_le_factor p)

private theorem exponential (x L : ℝ) :
    x^2 ≤ 8*L^2 + 8*Real.exp (-2*L)*(Real.exp x + Real.exp (-x)) := by
  have ht : |x| ≤ 2*L + 2*Real.exp (|x|/2-L) := by
    linarith [Real.add_one_le_exp (|x|/2-L)]
  have he : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hq : Real.exp (|x|/2-L)^2 ≤ Real.exp (-2*L)*(Real.exp x + Real.exp (-x)) := by
    rw [sq,← Real.exp_add,show |x|/2-L+(|x|/2-L) = -2*L+|x| by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  nlinarith [sq_nonneg (L - Real.exp (|x|/2-L))]

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {v : ℝ≥0}

private theorem finite_bound (x : E p) (L t : ℝ) :
    t^2 * ‖x.ofLp‖^2 ≤ 8*L^2 + 8*Real.exp (-2*L) *
      ∑ i, (Real.exp (t*x i) + Real.exp (-t*x i)) := by
  let a := 8*L^2 + 8*Real.exp (-2*L) * ∑ i, (Real.exp (t*x i) + Real.exp (-t*x i))
  have ha : 0 ≤ a := by unfold a; positivity
  have he : ‖t • x.ofLp‖ ≤ Real.sqrt a := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt ha]
    refine le_trans (exponential _ L) ?_
    rw [← neg_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => Real.exp (t*x i) + Real.exp (-t*x i))
        (fun _ _ => by positivity) (Finset.mem_univ _)) (by positivity))
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [Real.sq_sqrt ha,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hh
  exact hh

private theorem scale (p : ℕ) (L : ℝ) (h : L = factor p) :
    8*L^2 + 8*Real.exp (-2*L) * (p * (2*Real.exp (L/2))) ≤ 24*L^2 := by
  have hl : 1 ≤ L := h ▸ one_le_factor p
  have he : p * Real.exp (-2*L) * Real.exp (L/2) ≤ 1 := by
    rw [mul_assoc,← Real.exp_add]
    have hu : (p:ℝ) ≤ Real.exp L := by
      have hh := Real.exp_le_exp.mpr (show Real.log (p+1:ℝ) ≤ L by rw [h,factor]; linarith)
      rw [Real.exp_log (by positivity)] at hh
      linarith
    refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith
  nlinarith

/-- Uniform in the coordinate dependence and including dimension zero. -/
theorem second_moment {Z : Ω → E p} (hm : Measurable Z) (hv : 0 < v)
    (h : ∀ i, HasSubgaussianMGF (fun z => Z z i) v μ) :
    Integrable (fun z => ‖(Z z).ofLp‖^2) μ ∧
    (∫ z, ‖(Z z).ofLp‖^2 ∂μ) ≤ 24 * factor p * v := by
  let L := factor p
  have hl := factor_pos p
  have hv' : 0 < (v:ℝ) := hv
  let t := Real.sqrt (L/v)
  have ht : t^2 = L/v := Real.sq_sqrt (div_nonneg hl.le hv'.le)
  have ht' : 0 < t^2 := ht.symm ▸ div_pos hl hv'
  let H (i : Fin p) (z : Ω) := Real.exp (t*Z z i) + Real.exp (-t*Z z i)
  have hi (i) : Integrable (H i) μ := ((h i).integrable_exp_mul t).add
    ((h i).integrable_exp_mul (-t))
  have he (i) : (∫ z, H i z ∂μ) ≤ 2 * Real.exp (L/2) := by
    unfold H
    rw [integral_add ((h i).integrable_exp_mul t) ((h i).integrable_exp_mul (-t)),two_mul]
    have hx : (v:ℝ)*t^2 = L := by rw [ht]; field_simp
    exact add_le_add (by simpa only [mgf,hx] using (h i).mgf_le t)
      (by simpa only [mgf,neg_sq,hx] using (h i).mgf_le (-t))
  let B (z : Ω) := 8*L^2 + 8*Real.exp (-2*L) * ∑ i, H i z
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hb : Integrable B μ := (integrable_const _).add (hsum.const_mul _)
  have hu : (∫ z, B z ∂μ) ≤ 24*L^2 := by
    unfold B
    rw [integral_add (integrable_const _) (hsum.const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul,
      integral_finsetSum _ (fun i _ => hi i)]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => he i)) (by positivity))) ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact scale p L rfl
  have hh (z) : ‖(Z z).ofLp‖^2 ≤ B z / t^2 := by
    rw [le_div_iff₀ ht',mul_comm]
    exact finite_bound _ L t
  have hZ : Integrable (fun z => ‖(Z z).ofLp‖^2) μ := by
    apply (hb.div_const (t^2)).mono'
      (((PiLp.continuous_ofLp 2 _).measurable.comp hm).norm.pow_const _).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh z
  refine ⟨hZ,(integral_mono hZ (hb.div_const _) hh).trans ?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hu ht'.le).trans_eq ?_
  rw [ht,div_div_eq_mul_div]
  have hL : 0 < L := hl
  change _ = 24 * L * v
  field_simp

theorem gaussian_coordinate {Z : Ω → E p}
    (hZ : MeasurePreserving Z μ (coordinateGaussian 0 v)) (i : Fin p) :
    HasSubgaussianMGF (fun z => Z z i) v μ := by
  have hm : Measurable (fun x : E p => x i) := by fun_prop
  have he : μ.map (fun z => Z z i) = gaussianReal 0 v := by
    rw [← Function.comp_def (fun x : E p => x i) Z,← Measure.map_map hm hZ.measurable,
      hZ.map_eq,coordinateGaussian,Measure.map_map hm (euclideanCoordinateEquiv p).measurable]
    exact (measurePreserving_eval (fun _ : Fin p => gaussianReal 0 v) i).map_eq
  have he : HasLaw (fun z => Z z i) (gaussianReal 0 v) μ := ⟨(hm.comp hZ.measurable).aemeasurable, he⟩
  exact ⟨fun t => mgf_pos_iff.mp (by rw [mgf_gaussianReal he]; positivity),
    fun t => by rw [mgf_gaussianReal he,zero_mul,zero_add]⟩

variable (ι : Type*) [Fintype ι] [Nonempty ι]

def mean (Z : Ω → E p) (x : ι → Ω) := (Fintype.card ι : ℝ)⁻¹ • ∑ i, Z (x i)

omit [IsProbabilityMeasure μ] [Nonempty ι] in
theorem measurable_mean {Z : Ω → E p} (hz : Measurable Z) : Measurable (mean ι Z) := by
  unfold mean
  fun_prop

theorem mean_subgaussian {Z : Ω → E p} (hm : Measurable Z)
    (h : ∀ i, HasSubgaussianMGF (fun z => Z z i) v μ) (j : Fin p) :
    HasSubgaussianMGF (fun x => mean ι Z x j) (v / Fintype.card ι)
      (Measure.pi fun _ : ι => μ) := by
  let f (z : Ω) := Z z j
  have hf : Measurable f := by unfold f; fun_prop
  have hi : iIndepFun (fun i (x : ι → Ω) => f (x i)) (Measure.pi fun _ => μ) :=
    iIndepFun_pi (X := fun _ => f) (fun _ => hf.aemeasurable)
  have he (i : ι) : HasSubgaussianMGF (fun x => f (x i)) v (Measure.pi fun _ : ι => μ) := by
    have hp := measurePreserving_eval (fun _ : ι => μ) i
    exact HasSubgaussianMGF.of_map (X := f) hp.measurable.aemeasurable (by
      rw [hp.map_eq]; exact h j)
  have ht := (HasSubgaussianMGF.sum_of_iIndepFun hi (c := fun _ => v)
    (s := Finset.univ) (fun i _ => he i)).const_mul (Fintype.card ι : ℝ)⁻¹
  have hd : (⟨((Fintype.card ι : ℝ)⁻¹)^2,sq_nonneg _⟩ * (∑ _ : ι, v) : ℝ≥0) =
      v / Fintype.card ι := by
    ext
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,NNReal.coe_mul,
      NNReal.coe_div,NNReal.coe_natCast]
    change ((Fintype.card ι : ℝ)⁻¹)^2 * (Fintype.card ι * (v:ℝ)) = _
    field_simp
  rw [hd] at ht
  simp only [mean,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply]
  exact ht

theorem mean_gaussian {Z : Ω → E p}
    (hZ : MeasurePreserving Z μ (coordinateGaussian 0 v)) (hv : 0 < v) :
    let P := Measure.pi fun _ : ι => μ
    Integrable (fun x => ‖(mean ι Z x).ofLp‖^2) P ∧
      (∫ x, ‖(mean ι Z x).ofLp‖^2 ∂P) ≤ 24 * factor p * (v / (Fintype.card ι : ℝ)) := by
  simpa only [NNReal.coe_div,NNReal.coe_natCast] using second_moment
    (measurable_mean ι hZ.measurable) (v := v / Fintype.card ι)
    (by positivity) (mean_subgaussian ι hZ.measurable (gaussian_coordinate hZ))

end SubgaussianMaximum
end FormalDP
end
