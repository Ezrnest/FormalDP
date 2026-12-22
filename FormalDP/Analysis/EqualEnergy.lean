import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurable partitions with equal integrals

A diffuse real coordinate cuts any nonnegative integrable weight into
pieces of prescribed mass. The partition labels every point, including
the boundaries. This permits pointwise, as well as almost sure, identities
when a single cell is selected uniformly at random.
-/

noncomputable section
open MeasureTheory Filter Set
namespace FormalDP
namespace EqualEnergy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} (hw : Measurable w) (h0 : ∀ t, ∀ᵐ x ∂μ, w x ≠ t)
    (hu : ∀ x, w x ∈ Icc (0:ℝ) 1) {f : X → ℝ}

include hw h0 in
theorem continuous (hf : Integrable f μ) :
    Continuous (fun t : ℝ => ∫ x, {y | w y ≤ t}.indicator f x ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine continuousAt_of_dominated (bound := fun x => ‖f x‖)
    (.of_forall fun s => (hf.indicator (measurableSet_le hw measurable_const)).1)
    (.of_forall fun s => ae_of_all _ fun x => ?_) hf.norm ?_
  · by_cases h : w x ≤ s <;> simp [h]
  · filter_upwards [h0 t] with x hx
    apply ContinuousAt.congr (continuousAt_const (y := {y | w y ≤ t}.indicator f x))
    rcases lt_or_gt_of_ne hx with hl|hl
    · filter_upwards [eventually_gt_nhds hl] with s hs
      simp [hl.le,hs.le]
    · filter_upwards [eventually_lt_nhds hl] with s hs
      simp [hl.not_ge,hs.not_ge]

include hw h0 hu in
theorem split (hf : Integrable f μ) {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ ∫ x, f x ∂μ) :
    ∃ S : Set X, MeasurableSet S ∧ ∫ x in S, f x ∂μ = r := by
  have hc := continuous hw h0 hf
  have ha : {x | w x ≤ -1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x h => by
      change w x ≤ -1 at h
      linarith [(hu x).1]
  have hb : {x | w x ≤ 1} = univ := eq_univ_iff_forall.mpr fun x => (hu x).2
  obtain ⟨t,_,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn
    (show r ∈ _ from by simp [ha,hb,hr,ht])
  have hm := measurableSet_le hw (measurable_const (a := t))
  exact ⟨_,hm,(integral_indicator hm).symm.trans he⟩

include hw h0 hu in
theorem partition (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) {m : ℕ} (hm : 0 < m) :
    ∃ c : X → Fin m, Measurable c ∧
      ∀ j, (∫ x, if c x = j then f x else 0 ∂μ) = (∫ x, f x ∂μ) / m := by
  classical
  induction m generalizing f with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      refine ⟨fun _ => 0,measurable_const,fun j => ?_⟩
      simp [show j = 0 by omega]
    have hm' : (0:ℝ) < m := by positivity
    let r := (∫ x, f x ∂μ) / (m.succ : ℝ)
    have ht := integral_nonneg (μ := μ) (f := f) hn
    obtain ⟨S,hS,he⟩ := split hw h0 hu hf (r := r) (by unfold r; positivity)
      (div_le_self ht (by exact_mod_cast hm))
    obtain ⟨c,hc,hec⟩ := ih (hf.indicator hS.compl)
      (fun x => indicator_nonneg (fun x _ => hn x) _) (Nat.pos_of_ne_zero h)
    let d (x : X) := if x ∈ S then (0 : Fin m.succ) else (c x).succ
    have hd : Measurable d := Measurable.ite hS measurable_const ((measurable_of_finite (Fin.succ : Fin m → Fin m.succ)).comp hc)
    refine ⟨d,hd,?_⟩
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · refine Eq.trans ?_ he
      rw [← integral_indicator hS]
      exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ S <;> simp [d,hx])
    · have hrest := integral_add_compl hS hf
      rw [he] at hrest
      refine Eq.trans ?_ ((hec k).trans ?_)
      · exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ S <;> simp [d,hx,(Fin.succ_ne_zero k).symm])
      · rw [integral_indicator hS.compl,eq_sub_of_add_eq' hrest]
        unfold r
        simp only [Nat.cast_succ]
        field_simp
        ring

end EqualEnergy
end FormalDP
end
