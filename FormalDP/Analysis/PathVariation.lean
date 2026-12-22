import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrated tails along differentiable paths

Suppose a real-valued path of functions has measurable derivatives whose
integrated excess above an integrable function is uniformly bounded along
a segment. The same bound holds for every difference quotient on the
segment. This allows differentiation in L¹ using a family of tail bounds
instead of a single integrable pointwise envelope.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Interval
namespace FormalDP
namespace PathVariation
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f q : ℝ → Y → ℝ} {r : Y → ℝ} {t C : ℝ}

private theorem length (t : ℝ) : volume.real (Ι 0 t) = |t| := by
  rw [uIoc, Real.volume_real_Ioc_of_le inf_le_sup, max_sub_min_eq_abs, sub_zero]

/-- The integrated excess of a finite increment is bounded by the length
of the segment times the largest integrated excess of its derivative. -/
theorem increment_tail
    (hf₀ : Integrable (f 0) μ) (hft : Integrable (f t) μ)
    (hq : Measurable (Function.uncurry q)) (hr : Measurable r) (hi : Integrable r μ)
    (hd : ∀ u ∈ uIcc 0 t, ∀ y, HasDerivAt (fun v => f v y) (q u y) u)
    (hint : ∀ u ∈ uIcc 0 t, Integrable (q u) μ)
    (hb : ∀ u ∈ uIcc 0 t, ∫ y, max (‖q u y‖ - r y) 0 ∂μ ≤ C) :
    ∫ y, max (‖f t y - f 0 y‖ - |t| * r y) 0 ∂μ ≤ |t| * C := by
  let m := volume.restrict (Ι 0 t)
  letI : IsFiniteMeasure m := by unfold m uIoc; infer_instance
  let e (u : ℝ) (y : Y) := max (‖q u y‖ - r y) 0
  have he (u : ℝ) (y : Y) : 0 ≤ e u y := le_max_right _ _
  have hm : Measurable (Function.uncurry e) :=
    (hq.norm.sub (hr.comp measurable_snd)).sup measurable_const
  have ha : ∀ᵐ u ∂m, u ∈ uIcc 0 t :=
    (ae_restrict_mem measurableSet_uIoc).mono fun _ hu => uIoc_subset_uIcc hu
  have he' : Integrable (Function.uncurry e) (m.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ha.mono fun u hu => ((hint u hu).norm.sub hi).pos_part
    · apply (integrable_const C).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      filter_upwards [ha] with u hu
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (he _ _)]
      rw [abs_of_nonneg (integral_nonneg (he u))]
      exact hb u hu
  have hv : m.real univ = |t| := by
    simp only [m, Measure.real, Measure.restrict_apply_univ]
    exact length _
  calc
    _ ≤ ∫ y, ∫ u, e u y ∂m ∂μ := by
      apply integral_mono_ae (((hft.sub hf₀).norm.sub (hi.const_mul _)).pos_part)
        he'.integral_prod_right
      filter_upwards [he'.prod_left_ae] with y hy
      change Integrable (fun u => e u y) m at hy
      have hy' : Integrable (fun u => e u y + r y) m := hy.add (integrable_const _)
      have hle (u : ℝ) : ‖q u y‖ ≤ e u y + r y := sub_le_iff_le_add.mp (le_max_left _ _)
      have hiy : Integrable (fun u => q u y) m :=
        hy'.mono' (hq.comp measurable_prodMk_right).aestronglyMeasurable (Eventually.of_forall hle)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hd u hu y) (intervalIntegrable_iff.mpr hiy)
      apply max_le _ (integral_nonneg (fun u => he u y))
      change ‖f t y - f 0 y‖ - |t| * r y ≤ ∫ u, e u y ∂m
      rw [← hftc, sub_le_iff_le_add]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      apply (integral_mono hiy.norm hy' hle).trans
      rw [integral_add hy (integrable_const _), integral_const, hv, smul_eq_mul]
    _ = ∫ u, ∫ y, e u y ∂μ ∂m := (integral_integral_swap he').symm
    _ ≤ ∫ _u, C ∂m :=
      integral_mono_ae he'.integral_prod_left (integrable_const _) (ha.mono fun u hu => hb u hu)
    _ = _ := by rw [integral_const, hv, smul_eq_mul]


/-- The integrated absolute increment bound obtained with threshold zero. -/
theorem increment
    (hf₀ : Integrable (f 0) μ) (hft : Integrable (f t) μ)
    (hq : Measurable (Function.uncurry q))
    (hd : ∀ u ∈ uIcc 0 t, ∀ y, HasDerivAt (fun v => f v y) (q u y) u)
    (hint : ∀ u ∈ uIcc 0 t, Integrable (q u) μ)
    (hb : ∀ u ∈ uIcc 0 t, ∫ y, ‖q u y‖ ∂μ ≤ C) :
    ∫ y, ‖f t y - f 0 y‖ ∂μ ≤ |t| * C := by
  simpa only [mul_zero, sub_zero, max_eq_left (norm_nonneg _)] using
    increment_tail (r := fun _ => 0) (C := C) hf₀ hft hq measurable_const (integrable_zero _ _ _)
      hd hint (fun u hu => by simpa only [sub_zero, max_eq_left (norm_nonneg _)] using hb u hu)

/-- L¹ tails of difference quotients inherit the derivative bound exactly. -/
theorem quotient_tail (ht : t ≠ 0)
    (hf₀ : Integrable (f 0) μ) (hft : Integrable (f t) μ)
    (hq : Measurable (Function.uncurry q)) (hr : Measurable r) (hi : Integrable r μ)
    (hd : ∀ u ∈ uIcc 0 t, ∀ y, HasDerivAt (fun v => f v y) (q u y) u)
    (hint : ∀ u ∈ uIcc 0 t, Integrable (q u) μ)
    (hb : ∀ u ∈ uIcc 0 t, ∫ y, max (‖q u y‖ - r y) 0 ∂μ ≤ C) :
    ∫ y, max (‖t⁻¹ * (f t y - f 0 y)‖ - r y) 0 ∂μ ≤ C := by
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr ht)).mp
  rw [← integral_const_mul]
  have hp := abs_pos.mpr ht
  refine le_trans (le_of_eq ?_) (increment_tail hf₀ hft hq hr hi hd hint hb)
  apply integral_congr_ae
  filter_upwards [] with y
  rw [mul_max_of_nonneg _ _ hp.le, mul_zero, mul_sub, norm_mul, norm_inv, Real.norm_eq_abs,
    ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

omit [SigmaFinite μ] in
/-- A tail criterion for convergence in the integrated absolute error.
A different integrable threshold can be used at each accuracy. -/
theorem tendsto_L1_of_tail {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Y → ℝ} {g : Y → ℝ} (hF : ∀ i, Integrable (F i) μ)
    (hg : Integrable g μ) (hlim : ∀ᵐ y ∂μ, Tendsto (fun i => F i y) l (𝓝 (g y)))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ r : Y → ℝ, Integrable r μ ∧ (∀ y, 0 ≤ r y) ∧
      ∀ᶠ i in l, ∫ y, max (‖F i y‖ - r y) 0 ∂μ ≤ ε) :
    Tendsto (fun i => ∫ y, ‖F i y - g y‖ ∂μ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr,hr₀,hb⟩ := htail (ε / 2) (by positivity)
  let R (y : Y) := r y + ‖g y‖
  let G (i : ι) (y : Y) := min ‖F i y - g y‖ (R y)
  have hR : Integrable R μ := hr.add hg.norm
  have hR₀ (y : Y) : 0 ≤ R y := add_nonneg (hr₀ y) (norm_nonneg _)
  have hi (i : ι) : Integrable (G i) μ := ((hF i).sub hg).norm.inf hR
  have ha : Tendsto (fun i => ∫ y, G i y ∂μ) l (𝓝 0) := by
    have hc : ∀ᵐ y ∂μ, Tendsto (fun i => G i y) l (𝓝 (0 : ℝ)) := by
      filter_upwards [hlim] with y hy
      simpa only [G, sub_self, norm_zero, min_eq_left (hR₀ y)] using
        (hy.sub_const (g y)).norm.min (tendsto_const_nhds (x := R y))
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (F := G) (f := fun _ => 0) R
      (Eventually.of_forall fun i => (hi i).aestronglyMeasurable)
      (Eventually.of_forall fun i => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) (hR₀ y))]
        exact min_le_right _ _) hR hc
  filter_upwards [hb, ha.eventually (gt_mem_nhds (half_pos hε))] with i h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have h₃ : Integrable (fun y => max (‖F i y‖ - r y) 0) μ := ((hF i).norm.sub hr).pos_part
  refine lt_of_le_of_lt (integral_mono ((hF i).sub hg).norm ((hi i).add h₃) ?_) ?_
  · intro y
    change ‖F i y - g y‖ ≤ min _ (r y + ‖g y‖) + max (‖F i y‖ - r y) 0
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right (le_max_right _ _)) (by
      linarith [norm_sub_le (F i y) (g y), le_max_left (‖F i y‖ - r y) 0])
  · simp only [Pi.add_apply, integral_add (hi i) h₃]
    exact (add_lt_add_of_lt_of_le h₂ h₁).trans_eq (add_halves ε)

private theorem eventually_segment {P : ℝ → Prop} (h : ∀ᶠ u in 𝓝 0, P u) :
    ∀ᶠ t in 𝓝 0, ∀ u ∈ uIcc 0 t, P u := by
  obtain ⟨a,b,h₀,hm,hs⟩ := exists_Icc_mem_subset_of_mem_nhds h
  filter_upwards [hm] with t ht u hu
  exact hs (ordConnected_Icc.uIcc_subset h₀ ht hu)

/-- A local L¹ derivative bound implies continuity in the integrated norm. -/
theorem continuous_L1 (hf : ∀ t, Integrable (f t) μ)
    (hq : Measurable (Function.uncurry q))
    (hd : ∀ᶠ u in 𝓝 0, ∀ y, HasDerivAt (fun v => f v y) (q u y) u)
    (hint : ∀ᶠ u in 𝓝 0, Integrable (q u) μ)
    (hb : ∀ᶠ u in 𝓝 0, ∫ y, ‖q u y‖ ∂μ ≤ C) :
    Tendsto (fun u => ∫ y, ‖f u y - f 0 y‖ ∂μ) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => |u| * C) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).abs.mul_const C
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _))
    ?_ ht
  filter_upwards [eventually_segment hd, eventually_segment hint, eventually_segment hb]
    with t h₁ h₂ h₃
  exact increment (hf 0) (hf t) hq h₁ h₂ h₃

/-- Derivatives with locally small integrated tails give genuine L¹
convergence of the difference quotients. -/
theorem differentiable_L1 (hf : ∀ t, Integrable (f t) μ)
    (hq : Measurable (Function.uncurry q))
    (hd : ∀ᶠ u in 𝓝 0, ∀ y, HasDerivAt (fun v => f v y) (q u y) u)
    (hint : ∀ᶠ u in 𝓝 0, Integrable (q u) μ)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ r : Y → ℝ, Measurable r ∧ Integrable r μ ∧
      (∀ y, 0 ≤ r y) ∧ ∀ᶠ u in 𝓝 0, ∫ y, max (‖q u y‖ - r y) 0 ∂μ ≤ ε) :
    Tendsto (fun t => ∫ y, ‖t⁻¹ * (f t y - f 0 y) - q 0 y‖ ∂μ) (𝓝[≠] 0) (𝓝 0) := by
  refine tendsto_L1_of_tail (F := fun t y => t⁻¹ * (f t y - f 0 y))
    (fun t => ((hf t).sub (hf 0)).const_mul _) hint.self_of_nhds ?_ ?_
  · filter_upwards [] with y
    simpa only [zero_add, smul_eq_mul] using (hd.self_of_nhds y).tendsto_slope_zero
  intro ε hε
  obtain ⟨r, hr, hi, hr₀, h⟩ := hb ε hε
  refine ⟨r,hi,hr₀,?_⟩
  filter_upwards [(eventually_segment hd).filter_mono nhdsWithin_le_nhds,
    (eventually_segment hint).filter_mono nhdsWithin_le_nhds,
    (eventually_segment h).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h₁ h₂ h₃ ht
  exact quotient_tail ht (hf 0) (hf t) hq hr hi h₁ h₂ h₃

end PathVariation
end FormalDP
end
