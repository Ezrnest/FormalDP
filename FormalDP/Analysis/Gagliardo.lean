import FormalDP.Analysis.TrigonometricTranslations
import FormalDP.Analysis.FractionalKernel

/-!
# Gagliardo seminorm of tensor series on the unit cube

The two points in the seminorm always lie inside the cube. For the
estimate we translate one integration variable and then enlarge the
possible displacements to the full Euclidean space.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem

variable {d p : ℕ}

def gagliardo (s : ℝ) (f : Box d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖point y - point x‖ ^ (-(d : ℝ) - 2*s)) *
    ENNReal.ofReal ((f y - f x)^2) ∂uniform d ∂uniform d

theorem embed_map (d : ℕ) : (uniform d).map embed =
    volume.restrict (Set.univ.pi (fun _ : Fin d => unitInterval)) := by
  have he : interval.map Subtype.val = volume.restrict unitInterval :=
    map_comap_subtype_coe measurableSet_Icc _
  unfold uniform embed
  rw [Measure.pi_map_pi (X := fun _ => unitInterval) (Y := fun _ => ℝ)
    (f := fun _ => Subtype.val) (fun _ => measurable_subtypeVal.aemeasurable)]
  simp_rw [he, ← Measure.restrict_pi_pi]
  rfl

theorem point_map_le (d : ℕ) : (uniform d).map point ≤ volume := by
  have ht := PiLp.volume_preserving_toLp (Fin d)
  change (uniform d).map ((WithLp.toLp 2) ∘ embed) ≤ volume
  rw [← Measure.map_map ht.measurable (continuous_embed d).measurable, embed_map]
  exact (Measure.map_mono Measure.restrict_le_self ht.measurable).trans_eq ht.map_eq

theorem displacement_map_le (x : Box d) :
    (uniform d).map (fun y => point y - point x) ≤ volume := by
  have ht := measurePreserving_sub_right volume (point x)
  exact (Measure.map_map ht.measurable (point_continuous d).measurable).symm.le.trans
    ((Measure.map_mono (point_map_le d) ht.measurable).trans_eq ht.map_eq)

theorem gagliardo_le_translations (s : ℝ) (F : Point d → ℝ) (hF : Measurable F) :
    gagliardo s (F ∘ point) ≤
      ∫⁻ h : Point d, ENNReal.ofReal (‖h‖ ^ (-(d : ℝ) - 2*s)) *
        ∫⁻ x, ENNReal.ofReal ((F (point x + h) - F (point x))^2) ∂uniform d := by
  let g (x : Box d) (h : Point d) := ENNReal.ofReal (‖h‖ ^ (-(d : ℝ) - 2*s)) *
    ENNReal.ofReal ((F (point x + h) - F (point x))^2)
  have hc := (point_continuous d).measurable
  have hm : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g
    fun_prop
  refine le_trans (b := ∫⁻ x, ∫⁻ h, g x h ∂volume ∂uniform d) ?_ ?_
  · unfold gagliardo
    refine lintegral_mono fun x => ?_
    have hgm : Measurable (g x) := by
      unfold g
      fun_prop
    have hl := lintegral_mono' (displacement_map_le x) (le_refl (g x))
    rw [lintegral_map hgm (hc.fun_sub measurable_const)] at hl
    simpa only [g, ← add_sub_assoc, add_sub_cancel_left, Function.comp_apply] using hl
  · rw [lintegral_lintegral_swap hm.aemeasurable]
    exact le_of_eq (lintegral_congr fun h => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

def gagliardoCost (d : ℕ) (s : ℝ) :=
  FractionalKernel.cost (volume : Measure (Point d)) (4 * Real.pi) (2*s)

theorem gagliardoCost_nonneg (d : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    0 ≤ gagliardoCost d s :=
  FractionalKernel.cost_nonneg _ _ (by positivity) (by linarith)

theorem gagliardo_series {s N : ℝ} (hd : 0 < d) (hs : 0 < s) (hs' : s < 1) (hN : 0 < N)
    (j : Fin p ↪ (Fin d → ℕ)) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N)
    (φ : Fin d → ℕ → ℝ) (a : Fin p → ℝ) :
    gagliardo s (series j φ a) ≤ ENNReal.ofReal
      (gagliardoCost d s * (N^(2*s) * ∑ r, (a r)^2)) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let F : Point d → ℝ := fun x => polynomial j φ a x
  have hc : Continuous F := (polynomial_continuous j φ a).comp (PiLp.continuous_ofLp _ _)
  have he (x : Box d) : F (point x) = series j φ a x := polynomial_embed j φ a x
  have hu := gagliardo_le_translations s F hc.measurable
  simp only [Function.comp_def,he] at hu
  have hr := FractionalKernel.radial_bound (volume : Measure (Point d))
    (by positivity : 0 < 2 * s) (by linarith) hN (4 * Real.pi)
    (Finset.sum_nonneg fun r _ => sq_nonneg (a r) : 0 ≤ ∑ r, (a r)^2)
  rw [show Module.finrank ℝ (Point d) = d from finrank_euclideanSpace_fin] at hr
  refine hu.trans (le_trans ?_ hr)
  exact lintegral_mono fun h => mul_le_mul_right (translation_energy j hj φ a h) _

theorem gagliardo_jet {s N : ℝ} (hd : 0 < d) (hs : 0 < s) (hs' : s < 1) (hN : 0 < N)
    (j : Fin p ↪ (Fin d → ℕ)) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N)
    (a : Fin p → ℝ) (w : List (Fin d)) :
    gagliardo s (jet j a w) ≤ ENNReal.ofReal (gagliardoCost d s *
      (N^(2*s) * (((4 * Real.pi * N)^2)^w.length * ∑ r, (a r)^2))) := by
  exact (gagliardo_series hd hs hs' hN j hj (derivativePhase w) (derivativeCoeff j a w)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (derivativeCoeff_norm_sq hN.le j hj a w) (by positivity))
      (gagliardoCost_nonneg d hs hs')))

end TrigonometricSystem
end FormalDP
end
