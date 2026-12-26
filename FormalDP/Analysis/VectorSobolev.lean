import FormalDP.Analysis.VectorDifferences
import FormalDP.Analysis.SobolevConstants

/-!
# An in-domain Sobolev norm using vector differences

For 0 < α < m the seminorm integrates squared mth forward differences
against ‖h‖^(-d-2α) dh. All h in Euclidean space are allowed, with no
normalization by surface area. At m = 1 this is exactly the double
integral defining the Gagliardo seminorm.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem

variable {d p : ℕ}

def vectorSeminorm (m : ℕ) (α : ℝ) (f : Box d → ℝ) : ℝ≥0∞ :=
  ∫⁻ h : Point d, ENNReal.ofReal (‖h‖ ^ (-(d : ℝ) - 2*α)) * vectorEnergy f m h

def vectorNormSq (m : ℕ) (α : ℝ) (f : Box d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂uniform d) + vectorSeminorm m α f

theorem point_map (d : ℕ) :
    (uniform d).map point = volume.restrict {z : Point d | ∀ i, z i ∈ unitInterval} := by
  let S := {z : Point d | ∀ i, z i ∈ unitInterval}
  have hS : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Icc.preimage (PiLp.continuous_apply _ _ i).measurable
  have ht := PiLp.volume_preserving_toLp (Fin d)
  change (uniform d).map ((WithLp.toLp 2) ∘ embed) = volume.restrict S
  rw [← Measure.map_map ht.measurable (continuous_embed d).measurable, embed_map,
    ← (ht.restrict_preimage hS).map_eq]
  have he : Set.univ.pi (fun _ : Fin d => unitInterval) = (WithLp.toLp 2) ⁻¹' S := by
    ext x
    exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  rw [he]

theorem displacement_map (x : Box d) :
    (uniform d).map (fun y => point y - point x) =
      volume.restrict {h : Point d | x ∈ vectorDomain 1 h} := by
  have ht := measurePreserving_sub_right volume (point x)
  have hS : MeasurableSet {h : Point d | x ∈ vectorDomain 1 h} :=
    (vectorDomain_joint d 1).preimage (measurable_id.prodMk (measurable_const (a := x)))
  change (uniform d).map ((fun y => y - point x) ∘ point) = _
  rw [← Measure.map_map ht.measurable (point_continuous d).measurable, point_map,
    ← (ht.restrict_preimage hS).map_eq]
  have he : {z : Point d | ∀ i, z i ∈ unitInterval} =
      (fun z => z - point x) ⁻¹' {h | x ∈ vectorDomain 1 h} := by
    ext z
    change (∀ i, z i ∈ unitInterval) ↔ ∀ i, (x i).val + (↑(1 : ℕ) : ℝ) * (z i - (x i).val) ∈ unitInterval
    simp
  rw [he]

theorem vectorShift_sub (x y : Box d) :
    vectorShift (point y - point x) x = y := by
  funext i
  change Set.projIcc 0 1 zero_le_one ((x i).val + ((y i).val - (x i).val)) = y i
  rw [← add_sub_assoc,add_sub_cancel_left,Set.projIcc_of_mem _ (y i).property]

theorem vectorSeminorm_swap (m : ℕ) (α : ℝ) {f : Box d → ℝ} (hf : Measurable f) :
    vectorSeminorm m α f = ∫⁻ x, ∫⁻ h : Point d in {h | x ∈ vectorDomain m h},
      ENNReal.ofReal (‖h‖ ^ (-(d : ℝ) - 2*α)) *
        ENNReal.ofReal ((vectorDifference h f m x)^2) ∂volume ∂uniform d := by
  let S := {z : Point d × Box d | z.2 ∈ vectorDomain m z.1}
  let g (h : Point d) (x : Box d) :=
    ENNReal.ofReal (‖h‖ ^ (-(d : ℝ) - 2*α)) * ENNReal.ofReal ((vectorDifference h f m x)^2)
  have hg : Measurable (Function.uncurry g) :=
    Measurable.mul (by fun_prop)
      (((vectorDifference_measurable hf m).pow_const 2).ennreal_ofReal)
  let F (h : Point d) (x : Box d) := S.indicator (Function.uncurry g) (h,x)
  have hF : Measurable (Function.uncurry F) := hg.indicator (vectorDomain_joint d m)
  calc
    _ = ∫⁻ h, ∫⁻ x, F h x ∂uniform d ∂volume := by
      refine lintegral_congr fun h => ?_
      rw [vectorEnergy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator (vectorDomain_measurable m h)]
      rfl
    _ = ∫⁻ x, ∫⁻ h, F h x ∂volume ∂uniform d := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      refine lintegral_congr fun x => ?_
      have hx : MeasurableSet {h : Point d | x ∈ vectorDomain m h} :=
        (vectorDomain_joint d m).preimage (measurable_id.prodMk (measurable_const (a := x)))
      rw [← lintegral_indicator hx]
      rfl

theorem vectorSeminorm_one (α : ℝ) {f : Box d → ℝ} (hf : Measurable f) :
    vectorSeminorm 1 α f = gagliardo α f := by
  rw [vectorSeminorm_swap _ _ hf, gagliardo]
  refine lintegral_congr fun x => ?_
  have hm : Measurable (fun h : Point d => vectorDifference h f 1 x) :=
    (vectorDifference_measurable hf 1).comp (measurable_id.prodMk (measurable_const (a := x)))
  rw [← displacement_map x, lintegral_map (by fun_prop)
    ((point_continuous d).measurable.fun_sub measurable_const)]
  simp only [vectorDifference,vectorShift_sub]

variable {m : ℕ} {α N : ℝ}

theorem vectorSeminorm_planeSeries (hd : 0 < d) (hα : 0 < α) (hm : α < m)
    (hN : 0 < N) (j : Fin p ↪ (Fin d → ℕ)) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N)
    (φ a : Fin p → ℝ) :
    vectorSeminorm m α (planeSeries j φ a) ≤ ENNReal.ofReal
      (vectorCost m α * (N^(2*α) * ∑ r, (a r)^2)) := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hw : 0 ≤ ∑ r, (a r)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr := FractionalKernel.powerRadial_bound (volume : Measure (Point d))
    (by positivity : 0 < 2 * α) (show 2 * α < ((2*m : ℕ) : ℝ) by push_cast; linarith) hN
    (by positivity : 0 ≤ (√(d : ℝ) * (4 * Real.pi))^(2*m)) hw
  rw [show Module.finrank ℝ (Point d) = d from finrank_euclideanSpace_fin] at hr
  refine le_trans ?_ (hr.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (powerCost_le_vectorCost d hα hm) (by positivity))))
  exact lintegral_mono fun h =>
    mul_le_mul_right (vectorEnergy_planeSeries hd hN.le m h j hj φ a) _

def vectorConstant (m : ℕ) (α : ℝ) := 1 + vectorCost m α

theorem vectorConstant_pos (hα : 0 < α) (hm : α < m) : 0 < vectorConstant m α :=
  add_pos_of_pos_of_nonneg zero_lt_one (vectorCost_nonneg hα hm)

theorem vectorNormSq_le (hd : 0 < d) (hp : 0 < p) (hα : 0 < α) (hm : α < m)
    (j : Fin p ↪ (Fin d → ℕ)) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * p ^ (1 / (d : ℝ)))
    (φ a : Fin p → ℝ) :
    vectorNormSq m α (planeSeries j φ a) ≤
      ENNReal.ofReal (vectorConstant m α * (p ^ (2*α / (d : ℝ)) * ∑ r, (a r)^2)) := by
  let N := (p : ℝ) ^ (1 / (d : ℝ))
  have hN : 1 ≤ N := Real.one_le_rpow (by exact_mod_cast hp) (by positivity)
  have he : N ^ (2*α) = (p : ℝ) ^ (2*α / d) := by
    unfold N
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hW : 0 ≤ ∑ r, (a r)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC := vectorCost_nonneg hα hm
  have hi := ((planeSeries_continuous j φ a).fun_pow 2).integrable_of_hasCompactSupport
    (μ := uniform d) (HasCompactSupport.of_compactSpace _)
  rw [vectorNormSq, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => sq_nonneg _), planeSeries_norm_sq hd, ← he,
    vectorConstant, add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hW
    (Real.one_le_rpow hN (by positivity))))
    (vectorSeminorm_planeSeries hd hα hm (zero_lt_one.trans_le hN) j hj φ a)

end TrigonometricSystem
end FormalDP
end
