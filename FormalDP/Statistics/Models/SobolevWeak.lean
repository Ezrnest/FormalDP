import FormalDP.Analysis.SobolevConstants
import FormalDP.Statistics.Models.Sobolev

/-!
# Sobolev–Slobodeckij regression functions on the unit cube

The radius uses weak derivatives of integer order and a full
double integral with Euclidean distance for the fractional remainder.
The ball imposes no periodicity or extension condition.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace Sobolev
open TrigonometricSystem

variable {d m : ℕ} {α R : ℝ}

def remainder (α : ℝ) : ℝ := α - ⌊α⌋₊

theorem remainder_nonneg (hα : 0 ≤ α) : 0 ≤ remainder α := sub_nonneg.mpr (Nat.floor_le hα)

theorem remainder_lt (α : ℝ) : remainder α < 1 := by
  unfold remainder
  linarith [Nat.lt_floor_add_one α]

def weakBall (d : ℕ) (α R : ℝ) : Set (RegressionFunction (uniform d)) :=
  {f | (d / (2 : ℝ) < α → Continuous f.eval) ∧
    ∃ D, HasWeakJet ⌊α⌋₊ f.eval D ∧ weakNormSq ⌊α⌋₊ (remainder α) D ≤ ENNReal.ofReal (R^2)}

def weakConstant (d : ℕ) (α : ℝ) := weakCost d ⌊α⌋₊ (remainder α)

theorem weakConstant_pos (d : ℕ) (hα : 0 ≤ α) : 0 < weakConstant d α :=
  weakCost_pos _ _ (remainder_nonneg hα) (remainder_lt α)

theorem weakConstant_zero (d : ℕ) : weakConstant d 0 = 1 := by
  simp [weakConstant,remainder,weakCost_zero]

theorem weakBall_integer (f : RegressionFunction (uniform d)) :
    f ∈ weakBall d m R ↔ (d / (2 : ℝ) < m → Continuous f.eval) ∧
      ∃ D, HasWeakJet m f.eval D ∧
        (∑ r ∈ Finset.range (m+1), ∑ w ∈ multiIndices d r,
          ∫⁻ x, ENNReal.ofReal ((D (List.ofFn w) x)^2) ∂uniform d) ≤ ENNReal.ofReal (R^2) := by
  simp only [weakBall, Set.mem_setOf, remainder, Nat.floor_natCast, sub_self, weakNormSq_integer]

theorem weakBall_zero (f : RegressionFunction (uniform d)) :
    f ∈ weakBall d 0 R ↔ (∫⁻ x, ENNReal.ofReal ((f.eval x)^2) ∂uniform d) ≤ ENNReal.ofReal (R^2) := by
  simp only [weakBall, Set.mem_setOf, remainder, Nat.floor_zero, Nat.cast_zero, sub_zero, weakNormSq_zero]
  constructor
  · rintro ⟨_,D,hD,h⟩
    rwa [hD.1] at h
  · intro h
    exact ⟨fun h => False.elim ((not_lt_of_ge (by positivity)) h),
      fun _ => f.eval, ⟨rfl,fun _ _ => f.memLp,fun _ hw => (Nat.not_lt_zero _ hw).elim⟩,h⟩

theorem weakBall_zero_norm (f : RegressionFunction (uniform d)) :
    f ∈ weakBall d 0 R ↔ ‖f.toLp‖^2 ≤ R^2 := by
  have he : ‖f.toLp‖^2 = ∫ x, (f.eval x)^2 ∂uniform d := by
    rw [real_l2_norm_sq]
    exact integral_congr_ae (f.memLp.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h)
  rw [weakBall_zero,← ofReal_integral_eq_lintegral_ofReal f.memLp.integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _),ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),he]

theorem weakBall_norm {f : RegressionFunction (uniform d)} (hf : f ∈ weakBall d α R) :
    ‖f.toLp‖^2 ≤ R^2 := by
  obtain ⟨_,D,hD,h⟩ := hf
  rw [← weakBall_zero_norm, weakBall_zero, ← hD.1]
  refine le_trans ?_ h
  unfold weakNormSq
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr
    (Nat.succ_pos _)))
  rw [multiIndices_zero]
  simp only [List.ofFn_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, pow_zero,one_smul,derivativeEnergy]
  exact le_add_right le_rfl

/-- Keep the individual modes of the Sobolev block available for
applications which restrict the regularity of sample paths. -/
theorem weak_features {p : ℕ} (hd : 0 < d) (hp : 0 < p) (hα : 0 ≤ α)
    (j : Fin p ↪ (Fin d → ℕ)) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * p ^ (1 / (d : ℝ)))
    (θ : E p) (hθ : ‖θ‖^2 ≤ R^2 / weakConstant d α / p ^ (2*α/d)) :
    (features j).regression θ ∈ weakBall d α R := by
  rw [weakBall, Set.mem_setOf, eval_features]
  refine ⟨fun _ => series_continuous _ _ _, jet j θ, hasWeakJet_series _ _ _, ?_⟩
  have hn := Real.one_le_rpow (by exact_mod_cast hp : 1 ≤ (p : ℝ))
    (by positivity : 0 ≤ 1 / (d : ℝ))
  have h := weakNormSq_le hd (remainder_nonneg hα) (remainder_lt α) hn j hj θ ⌊α⌋₊
  have he : (⌊α⌋₊ : ℝ) + remainder α = α := by unfold remainder; ring
  have hs : ∑ r, (θ r)^2 = ‖θ‖^2 := by simp [EuclideanSpace.norm_sq_eq]
  rw [he, hs, ← Real.rpow_mul (by positivity), show 1 / (d : ℝ) * (2*α) = 2*α / d by ring,
    ← mul_assoc, mul_comm _ (‖θ‖^2)] at h
  rw [div_div] at hθ
  have hc := weakConstant_pos d hα
  have hpα : 0 < weakConstant d α * (p : ℝ) ^ (2*α/d) := mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hp) _)
  exact h.trans (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hpα).mp hθ))

theorem weak_blocks (hd : 0 < d) (hα : 0 ≤ α) (R : ℝ) :
    HasSpectralBlocks (weakBall d α R) (2 * α / d) (R^2 / weakConstant d α) := by
  intro p hp
  obtain ⟨j,hj⟩ := frequencies hd hp
  exact ⟨features j, weak_features hd hp hα j hj⟩

/-- A coefficient constant depending only on the smoothness. -/
def weakBound (α : ℝ) :=
  TrigonometricSystem.weakBound ⌊α⌋₊ (remainder α)

theorem weakBound_pos (hα : 0 ≤ α) : 0 < weakBound α :=
  TrigonometricSystem.weakBound_pos _ (remainder_nonneg hα) (remainder_lt α)

/-- The L² radius available for all resolutions after accounting for
the integer derivatives. It equals the original radius below order one. -/
def weakRadius (d : ℕ) (α R : ℝ) := R / (Real.sqrt d)^⌊α⌋₊

theorem weakRadius_pos (hd : 0 < d) (α : ℝ) (hR : 0 < R) : 0 < weakRadius d α R := by
  unfold weakRadius
  positivity

theorem weakRadius_sq (d : ℕ) (α R : ℝ) :
    (weakRadius d α R)^2 = R^2 / (d : ℝ)^⌊α⌋₊ := by
  rw [weakRadius, div_pow, pow_right_comm, Real.sq_sqrt (by positivity)]

theorem weakRadius_fractional (d : ℕ) (hα : α < 1) (R : ℝ) :
    weakRadius d α R = R := by
  rw [weakRadius, Nat.floor_eq_zero.mpr hα, pow_zero, div_one]

/-- IV.8 with dimension dependence displayed entirely in the radius.
All integer derivatives are included in the ball at every order. -/
theorem weak_blocks_uniform (hd : 0 < d) (hα : 0 ≤ α) (R : ℝ) :
    HasSpectralBlocks (weakBall d α R) (2 * α / d) ((weakRadius d α R)^2 / weakBound α) := by
  intro p hp
  obtain ⟨V,hV⟩ := weak_blocks hd hα R p hp
  refine ⟨V,fun θ hθ => hV θ (hθ.trans (div_le_div_of_nonneg_right ?_ (by positivity)))⟩
  rw [weakRadius_sq,div_div]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (weakConstant_pos d hα)
    (weakCost_le hd _ (remainder_nonneg hα) (remainder_lt α))

theorem weak_fractional_blocks (hd : 0 < d) (hα : 0 ≤ α) (hα' : α < 1) (R : ℝ) :
    HasSpectralBlocks (weakBall d α R) (2 * α / d) (R^2 / weakBound α) := by
  simpa only [weakRadius_fractional d hα' R] using weak_blocks_uniform hd hα R

/-- The same spectral radius is available inside the smooth part of
the ball. All means in the chosen blocks extend to analytic functions. -/
theorem weak_smooth_interval (hα : 0 ≤ α) (R : ℝ) :
    HasSpectralBlocks {f : RegressionFunction (uniform 1) | f ∈ weakBall 1 α R ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ ⊤ g ∧ ∀ x, f.eval x = g (x 0).val}
      (2*α) (R^2 / weakConstant 1 α) := by
  intro p hp
  obtain ⟨j,hj⟩ := frequencies Nat.one_pos hp
  refine ⟨features j, fun θ hθ => ⟨weak_features Nat.one_pos hp hα j hj θ ?_,?_⟩⟩
  · simpa only [Nat.cast_one,div_one] using hθ
  · let g (t : ℝ) := ∑ r, θ r * (√2 * Real.cos
      (((2 * ((j r 0 : ℤ) + 1) : ℤ) : ℝ) * Real.pi * t))
    refine ⟨g,by unfold g; fun_prop,fun x => ?_⟩
    rw [eval_features]
    simp only [series,phaseTensor,Fintype.prod_unique,Pi.zero_apply,phaseMode_zero,mode,wave,g]
    rfl

theorem weak_interval (hα : 0 ≤ α) (R : ℝ) :
    HasSpectralBlocks (weakBall 1 α R) (2 * α) (1 / (weakConstant 1 α / R^2)) := by
  rw [one_div, inv_div]
  simpa only [Nat.cast_one, div_one] using weak_blocks Nat.one_pos hα R

end Sobolev
end FormalDP
end
