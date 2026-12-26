import FormalDP.Analysis.EqualEnergy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth partitions with bounded overlap and controlled mass

A diffuse coordinate allows equal-integral cuts for a nonnegative
weight. Replace each interior cut by a smooth transition to the next
cut. Adjacent differences sum to one, and at most two of them can be
nonzero at a given point, including at the cuts.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace FormalDP
namespace EqualEnergy
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} (hw : Measurable w) (h0 : ∀ t, ∀ᵐ x ∂μ, w x ≠ t)
    (hu : ∀ x, w x ∈ Icc (0:ℝ) 1) {f : X → ℝ} {m : ℕ}

include hw h0 hu in
private theorem choose_cuts (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (he : 0 < ∫ x, f x ∂μ) (hm : 0 < m) :
    ∃ t : ℕ → ℝ, t 0 = -1 ∧ (∀ j, m ≤ j → t j = 1) ∧
      (∀ j, j < m → t j < t (j+1)) ∧ ∀ j,
        (∫ x, {y | w y ≤ t j}.indicator f x ∂μ) =
          (min j m : ℕ) * ((∫ x, f x ∂μ) / m) := by
  let F (t : ℝ) := ∫ x, {y | w y ≤ t}.indicator f x ∂μ
  let u := (∫ x, f x ∂μ) / m
  have ha : {x | w x ≤ -1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x h => by
      change w x ≤ -1 at h
      linarith [(hu x).1]
  have hb : {x | w x ≤ 1} = univ := eq_univ_iff_forall.mpr fun x => (hu x).2
  have hu' : 0 < u := by unfold u; positivity
  have hF : Monotone F := by
    intro a b hab
    refine integral_mono (hf.indicator (measurableSet_le hw measurable_const))
      (hf.indicator (measurableSet_le hw measurable_const)) (fun x => ?_)
    by_cases h : w x ≤ a
    · simp [h,h.trans hab]
    · simp only [indicator_of_notMem (show x ∉ {y | w y ≤ a} from h)]
      exact indicator_nonneg (fun y _ => hn y) _
  have hx (j : ℕ) : ∃ t : ℝ, (j = 0 → t = -1) ∧ (m ≤ j → t = 1) ∧
      F t = (min j m : ℕ) * u := by
    by_cases hj : j = 0
    · subst j
      exact ⟨-1,fun _ => rfl,fun h => False.elim (by omega),by simp [F,ha]⟩
    by_cases hk : m ≤ j
    · refine ⟨1,fun h => False.elim (hj h),fun _ => rfl,?_⟩
      simp only [F,hb,indicator_univ,min_eq_right hk,u]
      field_simp
    have hl : (min j m : ℕ) * u ≤ ∫ x, f x ∂μ := by
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right j m)) hu'.le).trans ?_
      unfold u
      rw [mul_div_cancel₀ _ (by positivity)]
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1)
      (continuous hw h0 hf).continuousOn
      (show (min j m : ℕ) * u ∈ Icc (F (-1)) (F 1) from by
        simp only [F,ha,hb,indicator_empty,integral_zero,indicator_univ,mem_Icc]
        exact ⟨by positivity,hl⟩)
    exact ⟨t,fun h => False.elim (hj h),fun h => False.elim (hk h),ht⟩
  choose t ht ht' h using hx
  refine ⟨t,ht 0 rfl,ht',fun j hj => ?_,h⟩
  refine lt_of_not_ge fun h' => ?_
  have hi := hF h'
  rw [h,h,min_eq_left hj,min_eq_left hj.le,Nat.cast_succ] at hi
  linarith

/-- A smooth partition on the real line, evaluated along the given coordinate. -/
structure Windows (μ : Measure X) (w f : X → ℝ) (m : ℕ) where
  mask : Fin m → ℝ → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (mask j)
  bounds : ∀ j x, mask j (w x) ∈ Icc (0:ℝ) 1
  total : ∀ x, ∑ j, mask j (w x) = 1
  overlap : ∀ x, (∑ j, if mask j (w x) = 0 then 0 else (1:ℝ)) ≤ 2
  mass : ∀ j, (∫ x, mask j (w x)^2 * f x ∂μ) ≤ 2 * ((∫ x, f x ∂μ) / m)

private theorem telescope (g : ℕ → ℝ) (m : ℕ) :
    ∑ i : Fin m, (g (i.val+1) - g i.val) = g m - g 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => g (j+1)-g j)]
  exact Finset.sum_range_sub g m

private theorem smooth_cuts (hm : 0 < m) (t : ℕ → ℝ)
    (ht : ∀ j, j < m → t j < t (j+1)) (hmax : ∀ j, m ≤ j → t j = t m) :
    ∃ G : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (G j)) ∧ (∀ y, G 0 y = 0) ∧
      (∀ y, G m y = 1) ∧ ∀ (j : ℕ) (y : ℝ), t 0 < y → y ≤ t m →
        (if y ≤ t j then (1:ℝ) else 0) ≤ G j y ∧
        G j y ≤ (if y ≤ t (j+1) then (1:ℝ) else 0) := by
  let G (j : ℕ) (y : ℝ) :=
    if j = 0 then 0 else if m ≤ j then 1
    else 1 - Real.smoothTransition ((y - t j) * (t (j+1) - t j)⁻¹)
  refine ⟨G,fun j => ?_,fun y => by simp [G],fun y => by simp [G,hm.ne'],?_⟩
  · by_cases hj : j = 0
    · simp only [G,ite_eq_left hj]; exact contDiff_const
    by_cases hk : m ≤ j
    · simp only [G,ite_eq_right hj,ite_eq_left hk]; exact contDiff_const
    simp only [G,ite_eq_right hj,ite_eq_right hk]
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).mul contDiff_const))
  · intro j y ha hb
    by_cases hj : j = 0
    · subst j
      simp only [G,ite_eq_left,ite_eq_right ha.not_ge,le_refl,true_and]
      split <;> norm_num
    by_cases hk : m ≤ j
    · simp only [G,ite_eq_right hj,ite_eq_left hk]
      rw [hmax (j+1) (by omega),ite_eq_left hb]
      split <;> norm_num
    have hu := sub_pos.mpr (ht j (by omega))
    simp only [G,ite_eq_right hj,ite_eq_right hk]
    constructor
    · split
      · next h =>
          rw [Real.smoothTransition.zero_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)),sub_zero]
      · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    · split
      · exact sub_le_self _ (Real.smoothTransition.nonneg _)
      · next h =>
          rw [Real.smoothTransition.one_of_one_le
            (by rw [← div_eq_mul_inv,one_le_div hu]; linarith),sub_self]

include hw h0 hu in
/-- Each window carries at most twice the average mass. The partition
of unity and the overlap bound hold pointwise, even at atoms of a
different measure used to sample the coordinate. -/
theorem smooth_partition (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (he : 0 < ∫ x, f x ∂μ) (hm : 0 < m) : Nonempty (Windows μ w f m) := by
  obtain ⟨t,ht,ht',hq,hi⟩ := choose_cuts hw h0 hu hf hn he hm
  obtain ⟨G,hG,hG0,hGm,hg⟩ := smooth_cuts hm t hq
    (fun j hj => by rw [ht' j hj,ht' m le_rfl])
  let H (j : ℕ) (x : X) := if w x ≤ t j then (1:ℝ) else 0
  let W (j : Fin m) (y : ℝ) := G (j.val+1) y - G j.val y
  have ha (j : ℕ) (x : X) : H j x ≤ G j (w x) ∧ G j (w x) ≤ H (j+1) x :=
    hg j _ (by rw [ht]; linarith [(hu x).1]) (by rw [ht' m le_rfl]; exact (hu x).2)
  have hb (j : Fin m) (x : X) : 0 ≤ W j (w x) ∧ W j (w x) ≤ H (j.val+2) x - H j.val x :=
    ⟨sub_nonneg.mpr ((ha j.val x).2.trans (ha (j.val+1) x).1),
      sub_le_sub (ha (j.val+1) x).2 (ha j.val x).1⟩
  have hH (j : ℕ) (x : X) : H j x ∈ Icc (0:ℝ) 1 := by unfold H; split <;> simp
  have hw' (j : Fin m) (x : X) : W j (w x) ∈ Icc (0:ℝ) 1 :=
    ⟨(hb j x).1,(hb j x).2.trans ((sub_le_self _ (hH _ x).1).trans (hH _ x).2)⟩
  have hW (j : Fin m) : ContDiff ℝ ∞ (W j) := (hG _).sub (hG _)
  refine ⟨W,hW,hw',fun x => ?_,fun x => ?_,fun j => ?_⟩
  · rw [show (∑ j, W j (w x)) = _ from telescope (fun i => G i (w x)) m,hGm,hG0,sub_zero]
  · have hs (j : Fin m) : (if W j (w x) = 0 then 0 else (1:ℝ)) ≤
        (H (j.val+2) x + H (j.val+1) x) - (H (j.val+1) x + H j.val x) := by
      obtain ⟨hn',hu'⟩ := hb j x
      by_cases h : W j (w x) = 0
      · rw [ite_eq_left h]; linarith
      rw [ite_eq_right h]
      have hp := hn'.lt_of_ne (Ne.symm h)
      have hd : 1 ≤ H (j.val+2) x - H j.val x := by
        unfold H at hu' ⊢
        split_ifs at hu' ⊢ <;> linarith
      linarith
    refine le_trans (Finset.sum_le_sum (fun j _ => hs j)) ?_
    rw [telescope (fun i => H (i+1) x + H i x) m]
    linarith [(hH (m+1) x).2,(hH m x).2,(hH 1 x).1,(hH 0 x).1]
  · let h (i : ℕ) := {y | w y ≤ t i}.indicator f
    have hh (i : ℕ) : Integrable (h i) μ := hf.indicator (measurableSet_le hw measurable_const)
    have hWf : Integrable (fun x => W j (w x)^2 * f x) μ := by
      refine hf.mono' ((((hW j).continuous.measurable.comp hw).pow_const 2).aestronglyMeasurable.mul
        hf.1) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn x))]
      exact mul_le_of_le_one_left (hn x) (pow_le_one₀ (hw' j x).1 (hw' j x).2)
    refine le_trans (integral_mono hWf ((hh (j.val+2)).sub (hh j.val)) (fun x => ?_)) ?_
    · have h' (i : ℕ) : h i x = H i x * f x := by
        by_cases hx : w x ≤ t i <;> simp [h,H,hx]
      rw [Pi.sub_apply,h',h',← sub_mul]
      exact mul_le_mul_of_nonneg_right ((sq_le (hw' j x).1 (hw' j x).2).trans (hb j x).2) (hn x)
    · simp only [Pi.sub_apply]
      rw [integral_sub (hh (j.val+2)) (hh j.val),show (∫ x, h (j.val+2) x ∂μ) = _
        from hi (j.val+2),show (∫ x, h j.val x ∂μ) = _ from hi j.val,← sub_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [min_eq_left j.isLt.le,sub_le_iff_le_add]
      exact (Nat.cast_le.mpr (min_le_left (j.val+2) m)).trans (by push_cast; linarith)

end EqualEnergy
end FormalDP
end
