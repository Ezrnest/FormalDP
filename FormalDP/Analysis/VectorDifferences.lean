import FormalDP.Analysis.PlaneWaves
import FormalDP.Analysis.FractionalKernel
import Mathlib.Topology.Order.ProjIcc

/-!
# Forward differences in arbitrary directions on a cube

The integration domain requires both endpoints of the difference
stencil to lie in the cube. Convexity keeps every intermediate point
inside, so the total shift used below never clips a valid stencil.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem

variable {d p : ℕ}

def vectorShift (h : Point d) (x : Box d) : Box d :=
  fun i => Set.projIcc 0 1 zero_le_one ((x i).val + h i)

theorem vectorShift_continuous (d : ℕ) :
    Continuous (fun z : Point d × Box d => vectorShift z.1 z.2) := by
  refine continuous_pi fun i => (continuous_projIcc (h := zero_le_one)).comp ?_
  exact ((continuous_apply i).comp continuous_snd).subtype_val.add
    ((PiLp.continuous_apply _ _ i).comp continuous_fst)

def vectorDomain (m : ℕ) (h : Point d) :=
  {x : Box d | ∀ i, (x i).val + m * h i ∈ unitInterval}

theorem vectorDomain_mono {h : Point d} {n m : ℕ} (hn : n ≤ m) :
    vectorDomain m h ⊆ vectorDomain n h := by
  intro x hx i
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  rcases le_total 0 (h i) with hi | hi
  · exact ⟨add_nonneg (x i).property.1 (mul_nonneg (by positivity) hi),
      (add_le_add_right (mul_le_mul_of_nonneg_right hn' hi) _).trans (hx i).2⟩
  · exact ⟨(hx i).1.trans (add_le_add_right (mul_le_mul_of_nonpos_right hn' hi) _),
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hi)).trans
        (x i).property.2⟩

theorem point_vectorShift {m : ℕ} {h : Point d} {x : Box d}
    (hx : x ∈ vectorDomain (m + 1) h) :
    point (vectorShift h x) = point x + h := by
  ext i
  have hi := vectorDomain_mono (Nat.succ_pos m) hx i
  rw [Nat.cast_one,one_mul] at hi
  change (Set.projIcc 0 1 zero_le_one ((x i).val + h i)).val = (x i).val + h i
  rw [Set.projIcc_of_mem _ hi]

theorem vectorShift_mem {m : ℕ} {h : Point d} {x : Box d}
    (hx : x ∈ vectorDomain (m + 1) h) : vectorShift h x ∈ vectorDomain m h := by
  intro i
  change point (vectorShift h x) i + m * h i ∈ unitInterval
  rw [point_vectorShift hx]
  change (x i).val + h i + m * h i ∈ unitInterval
  rw [show (x i).val + h i + m * h i = (x i).val + (↑(m+1 : ℕ) : ℝ) * h i by push_cast; ring]
  exact hx i

theorem vectorDomain_joint (d m : ℕ) :
    MeasurableSet {z : Point d × Box d | z.2 ∈ vectorDomain m z.1} := by
  change MeasurableSet {z : Point d × Box d | ∀ i, (z.2 i).val + m * z.1 i ∈ unitInterval}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_Icc.preimage
    (show Measurable (fun z : Point d × Box d => (z.2 i).val + m * z.1 i) by fun_prop)

theorem vectorDomain_measurable (m : ℕ) (h : Point d) : MeasurableSet (vectorDomain m h) :=
  (vectorDomain_joint d m).preimage (measurable_const (a := h) |>.prodMk measurable_id)

def vectorDifference (h : Point d) (f : Box d → ℝ) : ℕ → Box d → ℝ
  | 0 => f
  | m + 1 => fun x => vectorDifference h f m (vectorShift h x) - vectorDifference h f m x

theorem vectorDifference_measurable {f : Box d → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (fun z : Point d × Box d => vectorDifference z.1 f m z.2) := by
  induction m with
  | zero => exact hf.comp measurable_snd
  | succ m ih => exact (ih.comp (measurable_fst.prodMk (vectorShift_continuous d).measurable)).sub ih

def vectorEnergy (f : Box d → ℝ) (m : ℕ) (h : Point d) : ℝ≥0∞ :=
  ∫⁻ x in vectorDomain m h, ENNReal.ofReal ((vectorDifference h f m x)^2) ∂uniform d

theorem vectorEnergy_measurable {f : Box d → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (vectorEnergy f m) := by
  let S := {z : Point d × Box d | z.2 ∈ vectorDomain m z.1}
  have he : vectorEnergy f m = fun h =>
      ∫⁻ x, S.indicator (fun z => ENNReal.ofReal (vectorDifference z.1 f m z.2 ^ 2)) (h, x)
        ∂uniform d := by
    funext h
    rw [vectorEnergy, ← lintegral_indicator (vectorDomain_measurable m h)]
    rfl
  rw [he]
  exact Measurable.lintegral_prod_right'
    (((vectorDifference_measurable hf m).pow_const 2).ennreal_ofReal.indicator (vectorDomain_joint d m))

def planeMultiplier (k : Fin d → ℕ) (h : Point d) :=
  2 * Real.sin (planeAngle k h / 2)

theorem planeWave_shift {m : ℕ} {h : Point d} {x : Box d}
    (hx : x ∈ vectorDomain (m + 1) h) (k : Fin d → ℕ) (φ : ℝ) :
    planeWave k φ (vectorShift h x) - planeWave k φ x =
      planeMultiplier k h * planeWave k (φ + planeAngle k h / 2 + Real.pi / 2) x := by
  unfold planeWave planeMultiplier
  rw [point_vectorShift hx,planeAngle_add,← mul_sub,Real.cos_sub_cos,
    show (planeAngle k (point x) + planeAngle k h + φ + (planeAngle k (point x) + φ)) / 2 =
      planeAngle k (point x) + (φ + planeAngle k h / 2) by ring,
    show (planeAngle k (point x) + planeAngle k h + φ - (planeAngle k (point x) + φ)) / 2 =
      planeAngle k h / 2 by ring, ← add_assoc (planeAngle k (point x)) _ (Real.pi / 2),
    Real.cos_add_pi_div_two]
  ring

theorem vectorDifference_planeSeries (m : ℕ) (h : Point d) (j : Fin p ↪ (Fin d → ℕ))
    (φ a : Fin p → ℝ) :
    ∃ ψ, ∀ x ∈ vectorDomain m h, vectorDifference h (planeSeries j φ a) m x =
      planeSeries j ψ (fun r => a r * planeMultiplier (j r) h ^ m) x := by
  induction m with
  | zero => exact ⟨φ, fun x _ => by simp [vectorDifference]⟩
  | succ m ih =>
    obtain ⟨ψ,hψ⟩ := ih
    refine ⟨fun r => ψ r + planeAngle (j r) h / 2 + Real.pi / 2,fun x hx => ?_⟩
    simp only [vectorDifference]
    rw [hψ _ (vectorShift_mem hx), hψ _ (vectorDomain_mono (Nat.le_succ m) hx)]
    unfold planeSeries
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    rw [← mul_sub, planeWave_shift hx, pow_succ]
    ring

theorem planeMultiplier_le {N : ℝ} (hN : 0 ≤ N) (k : Fin d → ℕ)
    (hk : ∀ i, (k i : ℝ) + 1 ≤ 2 * N) (h : Point d) :
    |planeMultiplier k h| ≤ min 2 (√(d : ℝ) * (4 * Real.pi) * N * ‖h‖) := by
  rw [planeMultiplier, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_min (mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)) ?_
  calc
    _ ≤ 2 * |planeAngle k h / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |planeAngle k h| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring
    _ ≤ _ := planeAngle_le hN k hk h

theorem vectorEnergy_planeSeries {N : ℝ} (hd : 0 < d) (hN : 0 ≤ N) (m : ℕ) (h : Point d)
    (j : Fin p ↪ (Fin d → ℕ)) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N) (φ a : Fin p → ℝ) :
    vectorEnergy (planeSeries j φ a) m h ≤
      ENNReal.ofReal (min (2^(2*m)) ((√(d : ℝ) * (4 * Real.pi) * N * ‖h‖)^(2*m)) *
        ∑ r, (a r)^2) := by
  obtain ⟨ψ,hψ⟩ := vectorDifference_planeSeries m h j φ a
  let b := fun r => a r * planeMultiplier (j r) h ^ m
  have he : vectorEnergy (planeSeries j φ a) m h =
      ∫⁻ x in vectorDomain m h, ENNReal.ofReal (planeSeries j ψ b x ^ 2) ∂uniform d :=
    setLIntegral_congr_fun (vectorDomain_measurable m h) (fun x hx => by rw [hψ x hx])
  have hi := ((planeSeries_continuous j ψ b).fun_pow 2).integrable_of_hasCompactSupport
    (μ := uniform d) (HasCompactSupport.of_compactSpace _)
  rw [he]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg _),
    planeSeries_norm_sq hd, Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun r _ => ?_)
  rw [show (b r)^2 = |planeMultiplier (j r) h| ^ (2*m) * (a r)^2 by
    unfold b
    rw [pow_mul, sq_abs, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m, mul_comm]]
  have ha := le_min_iff.mp (planeMultiplier_le hN _ (hj r) h)
  exact mul_le_mul_of_nonneg_right (le_min (pow_le_pow_left₀ (abs_nonneg _) ha.1 _)
    (pow_le_pow_left₀ (abs_nonneg _) ha.2 _)) (sq_nonneg _)

end TrigonometricSystem
end FormalDP
end
