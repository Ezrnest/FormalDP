import FormalDP.Statistics.Models.LocalizedSignals

/-!
# Smooth functions that are one on a finite grid and small in L²

Take increasing powers of a polynomial in [0,1] whose value is one
at each prescribed point and strictly smaller elsewhere. The points
can coincide. No spacing condition enters the construction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open TrigonometricSystem
namespace GridSignals

abbrev Signal := RegressionFunction (uniform 1)

def coord (x : Box 1) := (x 0).val

theorem coord_continuous : Continuous coord := by unfold coord; fun_prop

theorem coord_preserving :
    MeasurePreserving coord (uniform 1) (volume.restrict unitInterval) :=
  (show MeasurePreserving (fun t : unitInterval => t.val) interval
      (volume.restrict unitInterval) from ⟨measurable_subtypeVal,
        map_comap_subtype_coe measurableSet_Icc _⟩).comp
    (measurePreserving_eval (fun _ : Fin 1 => interval) 0)

def Smooth (f : Signal) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ⊤ g ∧ ∀ x, f.eval x = g (coord x)

theorem Smooth.continuous {f : Signal} (h : Smooth f) : Continuous f.eval := by
  obtain ⟨g,hg,he⟩ := h
  simp_rw [funext he]
  exact hg.continuous.comp coord_continuous

variable {k : ℕ} (t : Fin k → Box 1)

theorem off_grid : ∀ᵐ x ∂uniform 1, coord x ∉ Set.range (coord ∘ t) := by
  let S := Set.range (coord ∘ t)
  have he := coord_preserving.measure_preimage
    (Set.finite_range (coord ∘ t)).measurableSet.nullMeasurableSet
  have hn : volume.restrict unitInterval S = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self S).trans_eq
      ((Set.finite_range (coord ∘ t)).measure_zero volume))
  rw [ae_iff]
  simp only [not_not]
  exact he.trans hn

def base (x : ℝ) := 1 - ∏ j, (x - coord (t j))^2

theorem base_smooth : ContDiff ℝ ⊤ (base t) := by
  suffices hh : ∀ I : Finset (Fin k), ContDiff ℝ ⊤
      (fun x : ℝ => ∏ j ∈ I, (x - coord (t j))^2) from contDiff_const.sub (hh _)
  intro I
  induction I using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert j I hj ih =>
    simp only [Finset.prod_insert hj]
    exact ((contDiff_id.sub contDiff_const).pow 2).mul ih

theorem base_grid (j : Fin k) : base t (coord (t j)) = 1 := by
  rw [base,Finset.prod_eq_zero (Finset.mem_univ j) (by simp),sub_zero]

theorem base_bounds (x : Box 1) : base t (coord x) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) ?_),
    sub_le_self _ (Finset.prod_nonneg fun _ _ => sq_nonneg _)⟩
  intro j _
  have hx : coord x ∈ Set.Icc (0 : ℝ) 1 := (x 0).property
  have ht : coord (t j) ∈ Set.Icc (0 : ℝ) 1 := (t j 0).property
  nlinarith [hx.1,hx.2,ht.1,ht.2, mul_nonneg
    (show 0 ≤ 1 - (coord x - coord (t j)) by linarith [hx.2,ht.1])
    (show 0 ≤ 1 + (coord x - coord (t j)) by linarith [hx.1,ht.2])]

theorem base_off_grid {x : Box 1} (hx : coord x ∉ Set.range (coord ∘ t)) :
    base t (coord x) < 1 := by
  refine sub_lt_self _ (Finset.prod_pos fun i _ => sq_pos_of_ne_zero (sub_ne_zero.mpr ?_))
  exact fun hi => hx ⟨i,hi.symm⟩

def peak (m : ℕ) : Signal :=
  let hc := ((base_smooth t).pow m).continuous.comp coord_continuous
  ⟨_, hc.measurable,hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

theorem peak_smooth (m : ℕ) : Smooth (peak t m) :=
  ⟨_, (base_smooth t).pow m,fun _ => rfl⟩

theorem peak_grid (m : ℕ) (j : Fin k) : (peak t m).eval (t j) = 1 := by
  change base t (coord (t j)) ^ m = _
  rw [base_grid,one_pow]

/-- Localize any mean function to the grid. The multiplier is bounded
by one, so even an unbounded square integrable mean is allowed. -/
def masked (f : Signal) (m : ℕ) : Signal :=
  let v (x : Box 1) := f.eval x * (peak t m).eval x
  have hm : Measurable v := f.measurable.mul (peak t m).measurable
  have hi : MemLp v 2 (uniform 1) := by
    refine f.memLp.mono hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [show v x = f.eval x * base t (coord x)^m from rfl, norm_mul,
      Real.norm_of_nonneg (pow_nonneg (base_bounds t x).1 _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (base_bounds t x).1 (base_bounds t x).2)
  ⟨v,hm,hi⟩

theorem masked_grid (f : Signal) (m : ℕ) (j : Fin k) :
    (masked t f m).eval (t j) = f.eval (t j) := by
  simp only [masked, peak_grid, mul_one]

theorem masked_smooth {f : Signal} (hf : Smooth f) (m : ℕ) : Smooth (masked t f m) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hg⟩ := peak_smooth t m
  exact ⟨fun x => F x * G x,hF.mul hG,fun x => by simp only [masked,he,hg]⟩

theorem masked_norm (f : Signal) : Tendsto (fun m => ‖(masked t f m).toLp‖) atTop (𝓝 0) := by
  have he (m) : ‖(masked t f m).toLp‖^2 = ∫ x, ((masked t f m).eval x)^2 ∂uniform 1 := by
    rw [real_l2_norm_sq]
    exact integral_congr_ae ((masked t f m).memLp.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h)
  have h : Tendsto (fun m => ∫ x, ((masked t f m).eval x)^2 ∂uniform 1)
      atTop (𝓝 (∫ _ : Box 1, (0 : ℝ) ∂uniform 1)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (f.eval x)^2)
      (fun m => ((masked t f m).measurable.pow_const 2).aestronglyMeasurable)
      f.memLp.integrable_sq
    · intro m
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (f.eval x * base t (coord x)^m)^2 ≤ _
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (pow_nonneg (base_bounds t x).1 m)
        (pow_le_one₀ (base_bounds t x).1 (base_bounds t x).2))
    · filter_upwards [off_grid t] with x hx
      change Tendsto (fun n : ℕ => (f.eval x * base t (coord x)^n)^2) atTop (𝓝 0)
      simpa only [mul_zero,zero_pow (by decide : 2 ≠ (0 : ℕ))] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (base_bounds t x).1
          (base_off_grid t hx)).const_mul (f.eval x)).pow 2
  simpa only [← he,Real.sqrt_sq (norm_nonneg _),integral_zero,Real.sqrt_zero] using h.sqrt

/-- The mask can preserve continuity or smoothness when the allowed
spatial fluctuation is positive. -/
theorem exists_mask (f : Signal) {B C : ℝ} (hB : 0 ≤ B) :
    ∃ b : Signal, (∀ j, b.eval (t j) = f.eval (t j)) ∧ C * ‖b.toLp‖ ≤ B ∧
      (0 < B → (Continuous f.eval → Continuous b.eval) ∧ (Smooth f → Smooth b)) := by
  rcases hB.eq_or_lt with he|hp
  · let S := coord ⁻¹' Set.range (coord ∘ t)
    have hS : MeasurableSet S :=
      coord_continuous.measurable (Set.finite_range _).measurableSet
    let b : Signal := ⟨S.indicator f.eval,f.measurable.indicator hS,f.memLp.indicator hS.nullMeasurableSet⟩
    have hz : b.toLp = 0 := by
      apply Lp.ext
      filter_upwards [b.memLp.coeFn_toLp,off_grid t,Lp.coeFn_zero ℝ 2 (uniform 1)] with x he hx hz
      exact he.trans ((Set.indicator_of_notMem (show x ∉ S from hx) f.eval).trans hz.symm)
    exact ⟨b,fun j => Set.indicator_of_mem (show t j ∈ S from ⟨j,rfl⟩) f.eval,
      by simp [hz,hB], fun h => False.elim (h.ne he)⟩
  have ht := (masked_norm t f).const_mul C
  rw [mul_zero] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  exact ⟨masked t f m, masked_grid t f m, hm.le, fun _ =>
    ⟨fun hc => hc.mul (peak_smooth t m).continuous,fun hs => masked_smooth t hs m⟩⟩

theorem peak_norm : Tendsto (fun m => ‖(peak t m).toLp‖) atTop (𝓝 0) := by
  let f : Signal := ⟨fun _ => 1,measurable_const,memLp_const _⟩
  have he (m) : masked t f m = peak t m := by
    simp [masked,f]
  simpa only [he] using masked_norm t f

theorem exists_peak {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Signal, Smooth b ∧ (∀ j, b.eval (t j) = 1) ∧ ‖b.toLp‖ < ε := by
  obtain ⟨m,hm⟩ := ((peak_norm t).eventually (gt_mem_nhds hε)).exists
  exact ⟨peak t m, peak_smooth t m,peak_grid t m,hm⟩

/-- The indicator of the prescribed locations has zero L² norm. This
case is used only when the permitted fluctuation radius vanishes. -/
theorem exists_null_peak : ∃ b : Signal, (∀ j, b.eval (t j) = 1) ∧ b.toLp = 0 := by
  let f : Signal := ⟨fun _ => 1,measurable_const,memLp_const _⟩
  obtain ⟨b,hb,hn,_⟩ := exists_mask t f (C := 1) (le_refl 0)
  exact ⟨b,hb,by simpa using hn⟩

/-- Uniformly scale a single peak by any coefficient of absolute value
at most C. For positive radius the peak extends smoothly to the line. -/
theorem exists_scaled_peak {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ b : Signal, (∀ j, b.eval (t j) = 1) ∧ C * ‖b.toLp‖ ≤ B ∧ (0 < B → Smooth b) := by
  rcases hB.eq_or_lt with he|hp
  · obtain ⟨b,hb,hz⟩ := exists_null_peak t
    exact ⟨b,hb,by simp [hz,hB],fun h => False.elim (h.ne he)⟩
  obtain ⟨b,hs,hb,hl⟩ := exists_peak t (show 0 < B / (C+1) by positivity)
  have hu := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hl
  exact ⟨b,hb,by nlinarith [norm_nonneg b.toLp],fun _ => hs⟩

end GridSignals
end FormalDP
end
