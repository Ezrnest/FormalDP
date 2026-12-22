import FormalDP.Probability.MeanVariance
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Recovering a bounded location from a clipped moment

The additive noise law is known. A second moment bound suffices to
keep the slope of the first clipped moment uniformly away from zero
on the entire parameter interval. A Lipschitz extension of its inverse
can be used even when a noisy observation falls outside the range.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace ClippedLocation
variable {a b σ x y : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def clip (b t : ℝ) : ℝ := max (-b) (min b t)

@[fun_prop]
theorem continuous_clip (b : ℝ) : Continuous (clip b) := by
  unfold clip
  fun_prop

theorem clip_le (hb : 0 ≤ b) (t : ℝ) : |clip b t| ≤ b := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq (ht : |x| ≤ b) : clip b x = x := by
  rw [clip,min_eq_right (abs_le.mp ht).2,max_eq_right (abs_le.mp ht).1]

theorem monotone (b : ℝ) : Monotone (clip b) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem clip_error (hx : |x| ≤ b) (z : ℝ) : |clip b (x+z) - x| ≤ |z| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [le_sub_iff_add_le,clip]
    exact le_trans (le_min (by linarith [abs_nonneg z]) (by linarith [neg_abs_le z]))
      (le_max_right _ _)
  · rw [sub_le_iff_le_add,clip]
    exact max_le (by linarith [abs_nonneg z]) ((min_le_right _ _).trans (by linarith [le_abs_self z]))

def moment (μ : Measure ℝ) (b x : ℝ) := ∫ z, clip b (x+z) ∂μ

theorem memLp (μ : Measure ℝ) [IsProbabilityMeasure μ] (hb : 0 ≤ b) (x : ℝ) :
    MemLp (fun z => clip b (x+z)) 2 μ := by
  apply MemLp.of_bound (by fun_prop) b
  exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact clip_le hb _

/-- A truncated second moment controls both the variance and the
inverse slope. It is finite even when the additive noise has no mean. -/
def truncated (μ : Measure ℝ) (b : ℝ) := ∫ z, min (z^2) ((2*b)^2) ∂μ

theorem integrable_truncated (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    Integrable (fun z => min (z^2) ((2*b)^2)) μ := by
  apply (integrable_const ((2*b)^2)).mono' (by fun_prop)
  filter_upwards [] with z
  rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
  exact min_le_right _ _

theorem truncated_le (hz : MemLp id 2 μ) (b : ℝ) :
    truncated μ b ≤ ∫ z, z^2 ∂μ :=
  integral_mono (integrable_truncated μ b) hz.integrable_sq (fun _ => min_le_left _ _)

theorem truncated_nonneg (μ : Measure ℝ) (b : ℝ) : 0 ≤ truncated μ b :=
  integral_nonneg fun _ => le_min (sq_nonneg _) (sq_nonneg _)

theorem truncated_variance (μ : Measure ℝ) [IsProbabilityMeasure μ] (hx : |x| ≤ b) :
    MeanVariance μ (fun z => clip b (x+z)) (moment μ b x) (truncated μ b) := by
  have hb := (abs_nonneg x).trans hx
  have h := memLp μ hb x
  have ht : MemLp (fun z => clip b (x+z) - x) 2 μ := h.sub (memLp_const _)
  refine ⟨h,rfl,?_⟩
  rw [← variance_sub_const h.aestronglyMeasurable x,variance_eq_sub ht]
  apply le_trans (sub_le_self _ (sq_nonneg _))
  apply integral_mono ht.integrable_sq (integrable_truncated μ b)
  intro z
  refine le_min (sq_le_sq.mpr (clip_error hx z)) (sq_le_sq.mpr ?_)
  rw [abs_of_nonneg (show 0 ≤ 2*b by positivity)]
  exact (abs_sub _ _).trans ((add_le_add (clip_le hb _) hx).trans_eq (two_mul _).symm)

theorem mean_variance (hz : MemLp id 2 μ) (hv : (∫ z, z^2 ∂μ) ≤ σ^2) (hx : |x| ≤ b) :
    MeanVariance μ (fun z => clip b (x+z)) (moment μ b x) (σ^2) := by
  exact (truncated_variance μ hx).mono ((truncated_le hz _).trans hv)

/-- A quadratic minorant allows direct integration without singling
out a tail event or imposing symmetry of the noise. -/
theorem minorant (hσ : 0 < σ) (hx : |x| ≤ a) (hy : |y| ≤ a) (h : y ≤ x) (z : ℝ) :
    (x - y) * (1 - z^2 / (4*σ^2)) ≤ clip (a+2*σ) (x+z) - clip (a+2*σ) (y+z) := by
  by_cases hz : |z| ≤ 2*σ
  · rw [clip_eq ((abs_add_le x z).trans (add_le_add hx hz)),
      clip_eq ((abs_add_le y z).trans (add_le_add hy hz)),add_sub_add_right_eq_sub]
    exact mul_le_of_le_one_right (sub_nonneg.mpr h) (sub_le_self _ (by positivity))
  · have hh : 1 ≤ z^2 / (4*σ^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_abs z,lt_of_not_ge hz]
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr hh)).trans
      (sub_nonneg.mpr (monotone _ (add_le_add_left h z)))

theorem truncated_slope (hσ : 0 < σ) (hv : truncated μ (a+2*σ) ≤ σ^2)
    (hx : |x| ≤ a) (hy : |y| ≤ a) (h : y ≤ x) :
    (3/4) * (x-y) ≤ moment μ (a+2*σ) x - moment μ (a+2*σ) y := by
  have ha := (abs_nonneg x).trans hx
  have hb : 0 ≤ a+2*σ := by positivity
  have hi : Integrable (fun z => min (z^2) ((2*(a+2*σ))^2) / (4*σ^2)) μ :=
    (integrable_truncated μ _).div_const _
  have hm (z : ℝ) : (x-y) * (1-min (z^2) ((2*(a+2*σ))^2) / (4*σ^2)) ≤
      clip (a+2*σ) (x+z) - clip (a+2*σ) (y+z) := by
    rcases le_total (z^2) ((2*(a+2*σ))^2) with hz|hz
    · rw [min_eq_left hz]
      exact minorant hσ hx hy h z
    rw [min_eq_right hz]
    have hm : 1 ≤ (2*(a+2*σ))^2 / (4*σ^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr hm)).trans
      (sub_nonneg.mpr (monotone _ (add_le_add_left h z)))
  have hh := integral_mono (((integrable_const (1:ℝ)).sub hi).const_mul (x-y))
    (((memLp μ hb x).integrable (by norm_num)).sub ((memLp μ hb y).integrable (by norm_num)))
    hm
  simp only [Pi.sub_apply,integral_const_mul,integral_sub (integrable_const (1:ℝ)) hi,integral_const,
    probReal_univ,one_smul,integral_div,
    integral_sub ((memLp μ hb x).integrable (by norm_num))
      ((memLp μ hb y).integrable (by norm_num))] at hh
  refine le_trans ?_ hh
  rw [mul_comm (3/4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  unfold truncated at hv
  linarith

theorem truncated_separation (hσ : 0 < σ) (hv : truncated μ (a+2*σ) ≤ σ^2)
    (hx : |x| ≤ a) (hy : |y| ≤ a) :
    |x-y| ≤ (4/3) * |moment μ (a+2*σ) x - moment μ (a+2*σ) y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [(truncated_slope hσ hv hx hy h).trans (le_abs_self _)]
  · rw [abs_sub_comm,abs_sub_comm (moment _ _ _),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [(truncated_slope hσ hv hy hx h).trans (le_abs_self _)]

theorem truncated_inverse (hσ : 0 < σ) (hv : truncated μ (a+2*σ) ≤ σ^2) :
    ∃ T : ℝ → ℝ, LipschitzWith (4/3) T ∧ ∀ x, |x| ≤ a → T (moment μ (a+2*σ) x) = x := by
  let f := moment μ (a+2*σ)
  let s := {x : ℝ | |x| ≤ a}
  have hs (x) (hx : x ∈ s) (y) (hy : y ∈ s) : |x-y| ≤ (4/3) * |f x - f y| :=
    truncated_separation hσ hv hx hy
  have hinj : Set.InjOn f s := by
    intro x hx y hy he
    have hh := hs x hx y hy
    rwa [he,sub_self,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
  have hi := hinj.leftInvOn_invFunOn
  have hl : LipschitzOnWith (4/3) (Function.invFunOn f s) (f '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hi hx,hi hy,Real.dist_eq,Real.dist_eq]
    norm_num
    exact hs x hx y hy
  obtain ⟨T,hT,he⟩ := hl.extend_real
  exact ⟨T,hT,fun x hx => (he (Set.mem_image_of_mem f (show x ∈ s from hx))).symm.trans (hi hx)⟩

theorem slope (hσ : 0 < σ) (hz : MemLp id 2 μ) (hv : (∫ z, z^2 ∂μ) ≤ σ^2)
    (hx : |x| ≤ a) (hy : |y| ≤ a) (h : y ≤ x) :
    (3/4) * (x-y) ≤ moment μ (a+2*σ) x - moment μ (a+2*σ) y := by
  exact truncated_slope hσ ((truncated_le hz _).trans hv) hx hy h

theorem separation (hσ : 0 < σ) (hz : MemLp id 2 μ) (hv : (∫ z, z^2 ∂μ) ≤ σ^2)
    (hx : |x| ≤ a) (hy : |y| ≤ a) :
    |x-y| ≤ (4/3) * |moment μ (a+2*σ) x - moment μ (a+2*σ) y| := by
  exact truncated_separation hσ ((truncated_le hz _).trans hv) hx hy

theorem inverse (hσ : 0 < σ) (hz : MemLp id 2 μ) (hv : (∫ z, z^2 ∂μ) ≤ σ^2) (a : ℝ) :
    ∃ T : ℝ → ℝ, LipschitzWith (4/3) T ∧ ∀ x, |x| ≤ a → T (moment μ (a+2*σ) x) = x := by
  exact truncated_inverse hσ ((truncated_le hz _).trans hv)

/-- Apply the same scalar function to each coordinate. -/
def coords {p : ℕ} (T : ℝ → ℝ) (x : E p) : E p := WithLp.toLp 2 fun j => T (x j)

theorem measurable_coords {p : ℕ} {T : ℝ → ℝ} (hT : Measurable T) :
    Measurable (coords (p := p) T) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ)).measurable.comp
    (measurable_pi_lambda _ fun j => hT.comp (by fun_prop))

/-- The extension is applied after aggregation. The bound has no
cost depending on the number of coordinates. -/
theorem truncated_readout (hσ : 0 < σ) (hv : truncated μ (a+2*σ) ≤ σ^2)
    (p : ℕ) :
    ∃ T : E p → E p, Measurable T ∧ ∀ θ : E p, (∀ j, |θ j| ≤ a) → ∀ y : E p,
      ‖T y - θ‖^2 ≤ (4/3)^2 * ‖y - coords (moment μ (a+2*σ)) θ‖^2 := by
  obtain ⟨u,hu,he⟩ := truncated_inverse hσ hv
  refine ⟨coords u,measurable_coords hu.continuous.measurable,?_⟩
  intro θ hθ y
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hh := hu.dist_le_mul (y j) (moment μ (a+2*σ) (θ j))
  rw [he _ (hθ j),Real.dist_eq,Real.dist_eq] at hh
  have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [mul_pow,sq_abs,sq_abs] at ht
  norm_num at ht ⊢
  exact ht

theorem readout (hσ : 0 < σ) (hz : MemLp id 2 μ) (hv : (∫ z, z^2 ∂μ) ≤ σ^2)
    (a : ℝ) (p : ℕ) :
    ∃ T : E p → E p, Measurable T ∧ ∀ θ : E p, (∀ j, |θ j| ≤ a) → ∀ y : E p,
      ‖T y - θ‖^2 ≤ (4/3)^2 * ‖y - coords (moment μ (a+2*σ)) θ‖^2 := by
  exact truncated_readout hσ ((truncated_le hz _).trans hv) p

theorem clip_lipschitz (b : ℝ) : LipschitzWith 1 (clip b) :=
  (LipschitzWith.id.const_min b).const_max (-b)

theorem clip_abs (hb : 0 ≤ b) (x : ℝ) : |clip b x| ≤ |x| := by
  rcases le_total |x| b with h | h
  · rw [clip_eq h]
  · exact (clip_le hb x).trans h

theorem moment_abs (μ : Measure ℝ) [IsProbabilityMeasure μ] (hb : 0 ≤ b) (x : ℝ) :
    |moment μ b x| ≤ b := by
  rw [← Real.norm_eq_abs,moment]
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => clip b (x+z)) (C := b)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact clip_le hb _))

theorem moment_error (μ : Measure ℝ) [IsProbabilityMeasure μ] (hb : 0 ≤ b) (x y : ℝ) :
    |moment μ b x - moment μ b y| ≤ |x-y| := by
  rw [← Real.norm_eq_abs,moment,moment,← integral_sub
    ((memLp μ hb x).integrable (by norm_num)) ((memLp μ hb y).integrable (by norm_num))]
  have hh (z : ℝ) : ‖clip b (x+z) - clip b (y+z)‖ ≤ |x-y| := by
    simpa [Real.dist_eq] using (clip_lipschitz b).dist_le_mul (x+z) (y+z)
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hh)

theorem moment_lipschitz (μ : Measure ℝ) [IsProbabilityMeasure μ] (hb : 0 ≤ b) :
    LipschitzWith 1 (moment μ b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using moment_error μ hb x y

theorem strong_mono (hσ : 0 < σ) (hz : MemLp id 2 μ) (hv : (∫ z, z^2 ∂μ) ≤ σ^2)
    (hx : |x| + 2*σ ≤ b) (hy : |y| + 2*σ ≤ b) :
    3/4 * (x-y)^2 ≤ (x-y) * (moment μ b x - moment μ b y) := by
  have hx' : |x| ≤ b - 2*σ := by linarith
  have hy' : |y| ≤ b - 2*σ := by linarith
  rcases le_total y x with h | h
  · have hh := slope hσ hz hv hx' hy' h
    rw [sub_add_cancel] at hh
    nlinarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]
  · have hh := slope hσ hz hv hy' hx' h
    rw [sub_add_cancel] at hh
    nlinarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]

/-- Only the approximants x and y must lie in the region of strong
monotonicity. The true locations u and v can be arbitrarily large. -/
theorem approximate (hσ : 0 < σ) (hz : MemLp id 2 μ) (hv : (∫ z, z^2 ∂μ) ≤ σ^2)
    (hx : |x| + 2*σ ≤ b) (hy : |y| + 2*σ ≤ b) (u v : ℝ) :
    (x-y)^2 / 2 ≤ (x-y) * (moment μ b u - moment μ b v) +
      2 * (u-x)^2 + 2 * (v-y)^2 := by
  have hb : 0 ≤ b := by linarith [abs_nonneg x]
  have hh (s t d : ℝ) :
      d * (moment μ b s - moment μ b t) ≤ d^2/8 + 2*(s-t)^2 := by
    have hu := sq_le_sq.mpr (moment_error μ hb s t)
    nlinarith [sq_nonneg (d - 4 * (moment μ b s - moment μ b t))]
  linarith [strong_mono hσ hz hv hx hy,hh x u (x-y),hh v y (x-y)]

end ClippedLocation
end FormalDP
end
