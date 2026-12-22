import FormalDP.Analysis.LocalInverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Measurable constrained minimizers under a linear perturbation

The tangent-cone inequality holds even at boundary points. A lower
bound on gradient increments controls the error of the selected
minimizer in terms of the perturbation at the true parameter.
-/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ} {S : Set (E p)} (f : E p → ℝ) (g : E p → E p)

theorem exists_measurable_perturbed_minimum (hS : IsCompact S) (hne : S.Nonempty)
    (hf : Continuous f) :
    ∃ T : E p → E p, Measurable T ∧ ∀ y, T y ∈ S ∧
      IsMinOn (fun t => f t - ⟪y,t⟫) S (T y) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : Nonempty S := hne.to_subtype
  let R : Set (E p × S) := ⋂ t : S, {z | f z.2 - ⟪z.1,(z.2 : E p)⟫ ≤ f t - ⟪z.1,(t : E p)⟫}
  have hc : IsClosed R := isClosed_iInter (fun t => isClosed_le
    ((hf.comp continuous_snd.subtype_val).sub (continuous_fst.inner continuous_snd.subtype_val))
    (continuous_const.sub (continuous_fst.inner continuous_const)))
  have hh (y : E p) : ∃ t, (y,t) ∈ R := by
    obtain ⟨x,hx,hu⟩ := hS.exists_isMinOn hne
      ((hf.sub (continuous_const.inner continuous_id : Continuous (fun t => ⟪y,t⟫))).continuousOn)
    exact ⟨⟨x,hx⟩,mem_iInter.mpr fun t => hu t.property⟩
  obtain ⟨T,hm,ht⟩ := exists_measurable_compact_selection hc hh
  exact ⟨fun y => T y, measurable_subtype_coe.comp hm, fun y =>
    ⟨(T y).property, fun x hx => mem_iInter.mp (ht y) ⟨x,hx⟩⟩⟩

theorem perturbed_minimum_inequality (hc : Convex ℝ S) {x y t : E p}
    (hx : x ∈ S) (ht : t ∈ S)
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hm : IsMinOn (fun z => f z - ⟪y,z⟫) S x) :
    0 ≤ ⟪g x - y,t - x⟫ := by
  have hd := hf.sub (innerSL ℝ y).hasFDerivAt
  have hh := hm.localize.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_openSegment_subset (hc.openSegment_subset hx ht))
  rw [inner_sub_left]
  exact hh

theorem exists_measurable_constrained_readout (hS : IsCompact S) (hne : S.Nonempty)
    (hc : Convex ℝ S) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    {c : ℝ} (hpos : 0 < c)
    (hg : ∀ x ∈ S, ∀ t ∈ S, c * ‖x - t‖^2 ≤ ⟪g x - g t,x - t⟫) :
    ∃ T : E p → E p, Measurable T ∧ ∀ y, T y ∈ S ∧
      IsMinOn (fun z => f z - ⟪y,z⟫) S (T y) ∧
      ∀ t ∈ S, ‖T y - t‖^2 ≤ (c^2)⁻¹ * ‖y - g t‖^2 := by
  obtain ⟨T,hm,ht⟩ := exists_measurable_perturbed_minimum f hS hne
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
  refine ⟨T,hm,fun y => ⟨(ht y).1,(ht y).2,fun t ht' => ?_⟩⟩
  have hu := perturbed_minimum_inequality f g hc (ht y).1 ht' (hf _) (ht y).2
  have hh := hg (T y) (ht y).1 t ht'
  have he : c * ‖T y - t‖^2 ≤ ‖y - g t‖ * ‖T y - t‖ := by
    apply hh.trans
    refine le_trans ?_ (real_inner_le_norm (y - g t) (T y - t))
    rw [← neg_sub (T y) t, inner_neg_right] at hu
    simp only [inner_sub_left] at hu ⊢
    linarith
  by_cases hz : T y = t
  · rw [hz, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [sq, ← mul_assoc] at he
  have hu' := le_of_mul_le_mul_right he (norm_sub_pos_iff.mpr hz)
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hu'

end FormalDP
end
