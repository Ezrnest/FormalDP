import FormalDP.Statistics.Models.SobolevWeak
import FormalDP.Statistics.Models.SobolevDifferences

/-!
# Localized alternatives in the L² ball

The signals have constant L² radius and opposite signs. Their supports
shrink towards a face of the cube but exclude the face itself, so every
fixed point eventually lies outside their support. The full-support
alternatives are constant and work at every smoothness.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter

namespace RegressionFunction
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def localized {S : Set X} (hs : MeasurableSet S) (R : ℝ) : RegressionFunction μ where
  eval := S.indicator (fun _ => R / √(μ.real S))
  measurable := measurable_const.indicator hs
  memLp := (memLp_const _).indicator hs.nullMeasurableSet

theorem localized_norm {S : Set X} (hs : MeasurableSet S) (hp : 0 < μ S) (R : ℝ) :
    ‖(localized (μ := μ) hs R).toLp‖^2 = R^2 := by
  let f := localized (μ := μ) hs R
  have he : ‖f.toLp‖^2 = ∫ x, (f.eval x)^2 ∂μ := by
    rw [real_l2_norm_sq]
    exact integral_congr_ae (f.memLp.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h)
  have hc : 0 < μ.real S := ENNReal.toReal_pos hp.ne' (measure_ne_top μ S)
  have h (x : X) : (f.eval x)^2 = S.indicator (fun _ => (R / √(μ.real S))^2) x := by
    by_cases hx : x ∈ S <;> simp [f,localized,hx]
  change ‖f.toLp‖^2 = _
  rw [he]
  simp_rw [h]
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, div_pow, Real.sq_sqrt hc.le]
  field_simp

theorem localized_neg {S : Set X} (hs : MeasurableSet S) (R : ℝ) :
    (localized (μ := μ) hs (-R)).toLp = -(localized (μ := μ) hs R).toLp := by
  apply Lp.ext
  filter_upwards [(localized (μ := μ) hs (-R)).memLp.coeFn_toLp,
    (localized (μ := μ) hs R).memLp.coeFn_toLp,
    Lp.coeFn_neg (localized (μ := μ) hs R).toLp] with x hx hy hz
  change (localized (μ := μ) hs (-R)).toLp x = _ at hx
  change (localized (μ := μ) hs R).toLp x = _ at hy
  rw [hx,hz, Pi.neg_apply,hy]
  by_cases hh : x ∈ S <;> simp [localized,hh,neg_div]

theorem localized_distance {S : Set X} (hs : MeasurableSet S) (hp : 0 < μ S) (R : ℝ) :
    ‖(localized (μ := μ) hs R).toLp - (localized (μ := μ) hs (-R)).toLp‖^2 / 4 = R^2 := by
  rw [localized_neg, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),mul_pow, localized_norm hs hp]
  ring

end RegressionFunction
namespace Sobolev
open TrigonometricSystem RegressionFunction

variable {d : ℕ}

def strip (i : Fin d) (m : ℕ) : Set (Box d) :=
  {x | (x i).val ∈ Set.Ioc 0 (((m : ℝ)+1)⁻¹)}

theorem strip_measurable (i : Fin d) (m : ℕ) : MeasurableSet (strip i m) :=
  ((measurable_pi_apply i).subtype_val) measurableSet_Ioc

theorem strip_volume (i : Fin d) (m : ℕ) :
    uniform d (strip i m) = ENNReal.ofReal ((m : ℝ)+1)⁻¹ := by
  let r := ((m : ℝ)+1)⁻¹
  have h := (measurePreserving_eval (fun _ : Fin d => interval) i)
  have he : MeasurePreserving (fun x : Box d => (x i).val) (uniform d)
      (volume.restrict unitInterval) :=
    (show MeasurePreserving (fun t : unitInterval => t.val) interval
      (volume.restrict unitInterval) from ⟨measurable_subtypeVal,
        map_comap_subtype_coe measurableSet_Icc _⟩).comp h
  have hr : r ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hs : Set.Ioc 0 r ⊆ unitInterval :=
    fun _ hx => ⟨hx.1.le,hx.2.trans hr⟩
  rw [show strip i m = (fun x : Box d => (x i).val) ⁻¹' Set.Ioc 0 r from rfl,
    he.measure_preimage measurableSet_Ioc.nullMeasurableSet,
    Measure.restrict_apply measurableSet_Ioc,Set.inter_eq_self_of_subset_left hs,
    Real.volume_Ioc,sub_zero]

theorem strip_positive (i : Fin d) (m : ℕ) : 0 < uniform d (strip i m) := by
  rw [strip_volume]
  positivity

theorem strip_eventually (i : Fin d) (x : Box d) :
    ∀ᶠ m in atTop, x ∉ strip i m := by
  by_cases hx : 0 < (x i).val
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hx)] with m hm
    rw [one_div] at hm
    exact fun h => hm.not_ge h.2
  · exact Eventually.of_forall fun _ h => hx h.1

def signal (i : Fin d) (R : ℝ) (m : ℕ) : RegressionFunction (uniform d) :=
  localized (strip_measurable i m) R

theorem signal_mem (i : Fin d) (R : ℝ) (m : ℕ) :
    signal i R m ∈ weakBall d 0 R ∧ signal i (-R) m ∈ weakBall d 0 R := by
  simp only [weakBall_zero_norm,signal,localized_norm _ (strip_positive i m), neg_sq, le_refl, and_self]

theorem signal_distance (i : Fin d) (R : ℝ) (m : ℕ) :
    ‖(signal i R m).toLp - (signal i (-R) m).toLp‖^2 / 4 = R^2 :=
  localized_distance (strip_measurable i m) (strip_positive i m) R

theorem signal_eventually (i : Fin d) (R : ℝ) (x : Box d) :
    ∀ᶠ m in atTop, (signal i R m).eval x = 0 := by
  filter_upwards [strip_eventually i x] with m hm
  simp only [signal, localized, Set.indicator_of_notMem hm]

/-- The full-support alternative with value c on the unit cube. -/
def flat (d : ℕ) (c : ℝ) : RegressionFunction (uniform d) := localized MeasurableSet.univ c

theorem flat_eval (c : ℝ) : (flat d c).eval = fun _ => c := by
  simp [flat,localized,Measure.real]

theorem flat_distance (d : ℕ) (R : ℝ) :
    ‖(flat d R).toLp - (flat d (-R)).toLp‖^2 / 4 = R^2 :=
  localized_distance MeasurableSet.univ (by simp : 0 < uniform d Set.univ) R

/-- Only the term of order zero contributes to the norm. This is
true for every integer order and every fractional remainder. -/
theorem weakNormSq_flat (d m : ℕ) (s c : ℝ) :
    weakNormSq m s (fun w : List (Fin d) => fun _ => if w = [] then c else 0) =
      ENNReal.ofReal (c^2) := by
  have he (r a : ℝ) :
      derivativeEnergy (fun _ : Box d => a) r = ENNReal.ofReal (a^2) := by
    simp [derivativeEnergy,gagliardo]
  unfold weakNormSq
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos m))]
  · simp [multiIndices_zero,he]
  · intro r _ hr
    refine Finset.sum_eq_zero fun w _ => ?_
    have hw : List.ofFn w ≠ [] := fun h => hr (by simpa using congrArg List.length h)
    simp [hw,he]

theorem flat_mem {α R c : ℝ} (hc : c^2 ≤ R^2) : flat d c ∈ weakBall d α R := by
  let D (w : List (Fin d)) (_ : Box d) : ℝ := if w = [] then c else 0
  refine ⟨fun _ => by rw [flat_eval]; exact continuous_const, D, ?_, ?_⟩
  · refine ⟨by rw [flat_eval]; simp [D],fun w _ => memLp_const _,fun w _ i => ?_⟩
    exact weakPartial_restrict i (fun _ => if w = [] then c else 0) (fun _ => 0)
      continuous_const continuous_const (fun _ t => hasDerivAt_const t _)
  · exact (weakNormSq_flat d _ _ _).trans_le (ENNReal.ofReal_le_ofReal hc)

/-- The constant mode has weight one for every period. -/
theorem flat_mem_ball {q : ℕ} {α R c : ℝ} (hc : c^2 ≤ R^2) : flat d c ∈ ball d q α R := by
  let j : Fin 1 ↪ (Fin d → ℤ) := ⟨fun _ _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  let θ : E 1 := WithLp.toLp 2 fun _ => c
  have hj (r : Fin 1) (i : Fin d) : j r i = 0 := rfl
  refine ⟨fun _ => by rw [flat_eval]; exact continuous_const,
    subset_closure (show (flat d c).toLp ∈ polynomials d q α R from
      ⟨1, j, θ, flat d c, ?_, ?_, rfl⟩)⟩
  · simpa [hj,θ,weight] using hc
  · intro x
    simp [flat_eval,hj,θ,basis]

theorem differenceNormSq_flat (d m : ℕ) (α c : ℝ) :
    differenceNormSq (fun _ : Box d => c) (m + 1) α = ENNReal.ofReal (c^2) := by
  have hd (i : Fin d) (h : ℝ) (x : Box d) :
      difference i h (fun _ => c) (m+1) x = 0 := by
    induction m generalizing x with
    | zero => simp [difference]
    | succ m ih =>
      rw [difference]
      dsimp only
      rw [ih, ih, sub_zero]
  simp [differenceNormSq,directional,energy,hd]

theorem flat_mem_intrinsic {α R c : ℝ} (hc : c^2 ≤ R^2) : flat d c ∈ intrinsicBall d α R := by
  refine ⟨fun _ => by rw [flat_eval]; exact continuous_const, ?_⟩
  rw [flat_eval, order, differenceNormSq_flat]
  exact ENNReal.ofReal_le_ofReal hc

theorem differenceBall_norm {m : ℕ} {α R : ℝ} {f : RegressionFunction (uniform d)}
    (hf : f ∈ differenceBall d m α R) : ‖f.toLp‖^2 ≤ R^2 := by
  rw [← weakBall_zero_norm, weakBall_zero]
  exact le_trans (le_add_right le_rfl) hf.2

end Sobolev
end FormalDP
end
