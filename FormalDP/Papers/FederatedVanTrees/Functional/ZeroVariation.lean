import FormalDP.PrivateStatistics.Mechanisms.RegressionAverage
import FormalDP.Papers.FederatedVanTrees.Protocol.OneRound
import FormalDP.Papers.FederatedVanTrees.Functional.IndependentGap

/-!
# Zero spatial L² fluctuation radius in the independent design

The set of paths of zero L² distance from the mean is unrestricted
on random Lebesgue null sets. Uniform locations miss those sets. One
private message estimates a histogram from k observations per curve,
where the privacy unit is still a whole curve.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Resolution TrigonometricSystem Sobolev RandomCurve CurveRates

namespace WeakSobolevRates
variable {α R ρ : ℝ} {k n : ℕ}

def zeroVariationRisk (α R : ℝ) (k n : ℕ) (ρ : ℝ) :=
  independentRiskOn (weakBall 1 α R) 0 (fun _ : Unit => uniform 1) (fun _ => k)
    (fun _ => n) (fun _ => ρ)

def histogramBound (p : ℕ) (α R : ℝ) (k n : ℕ) (ρ : ℝ) :=
  p * (R^2+1) / k + 2*p*R^2 / ((n:ℝ)^2 * ρ) + (p:ℝ)^(-(2*α)) * R^2

theorem zero_variation_achieves (p : ℕ) [NeZero p] (hα : 0 < α) (hα' : α < 1)
    (hR : 0 ≤ R) (hk : 0 < k) (hn : 0 < n) (hρ : 0 < ρ) :
    OneRound.Achieves (X := fun _ : Unit => Dataset (Box 1 × E 1) k) (E p)
      (fun _ => n) (fun _ => ρ) (admissible (weakBall 1 α R) 0)
      (fun P _ => iidLaw (P.independent (uniform 1) k) n) (fun P => P.mean.toLp)
      (ENNReal.ofReal (histogramBound p α R k n ρ)) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : MeasureTheory.IsSeparable (uniform 1) := isSeparable_of_sigmaFinite _
  let V := IntervalHistogram.features p
  let M := RegressionAverage.release V R k n ρ
  have hm := RegressionAverage.zcdp V hR k n hρ
  apply OneRound.achieves (fun _ => M) (fun _ => hm) (fun z => V.synthesis (z ()))
    (V.synthesis.continuous.measurable.comp (measurable_pi_apply ()))
  intro P hP
  let Q := (iidLaw (P.independent (uniform 1) k) n).bind M.kernel
  let e (z : E p) := ENNReal.ofReal (‖V.synthesis z - P.mean.toLp‖^2)
  have he : Measurable e := by unfold e; fun_prop
  have ht := measurePreserving_eval (fun _ : Unit => Q) ()
  change (∫⁻ z, e (z ()) ∂Measure.pi (fun _ : Unit => Q)) ≤ _
  rw [← lintegral_map he ht.measurable,ht.map_eq]
  unfold Q
  rw [P.independent_zero_variation hP Measure.AbsolutelyContinuous.rfl]
  have hf := (sq_le_sq₀ (norm_nonneg _) hR).mp (weakBall_norm hP.1)
  have hv : ∀ x, ‖V.v x‖ ≤ Real.sqrt p := fun x => (IntervalHistogram.norm_vector p x).le
  refine le_trans (RegressionAverage.error V P.mean 1 hv hf hk hn hρ)
    (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.sq_sqrt (Nat.cast_nonneg _),one_pow]
  exact add_le_add_right (histogram_error p hα hα' hP.1) _

/-- One client, one vector message, genuine sample-level privacy for
replacement of the whole length-k record. -/
theorem zero_variation_upper (p : ℕ) [NeZero p] (hα : 0 < α) (hα' : α < 1)
    (hR : 0 ≤ R) (hk : 0 < k) (hn : 0 < n) (hρ : 0 < ρ) :
    zeroVariationRisk α R k n ρ ≤ ENNReal.ofReal (histogramBound p α R k n ρ) :=
  (zero_variation_achieves p hα hα' hR hk hn hρ).minimax_le

def denseResolution (α : ℝ) (n : ℕ) := ⌈(n:ℝ)^(2/(2*α+1))⌉₊

def denseConstant (R ρ : ℝ) := 3*R^2 + 2 + 4*R^2 / ρ

theorem dense_bound (hα : 0 < α) (R : ℝ) (hn : 0 < n) (hρ : 0 < ρ) :
    histogramBound (denseResolution α n) α R (n^2) n ρ ≤
      denseConstant R ρ * (n:ℝ)^(-(4*α/(2*α+1))) := by
  let y := (n:ℝ)^(2/(2*α+1))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hy : 1 ≤ y := Real.one_le_rpow hn' (by positivity)
  have hy0 := zero_lt_one.trans_le hy
  let p := denseResolution α n
  have h₁ : y ≤ (p:ℝ) := Nat.le_ceil y
  have h₂ : (p:ℝ) ≤ 2*y := (Nat.ceil_lt_add_one hy0.le).le.trans (by linarith)
  have he : y / (n:ℝ)^2 = (n:ℝ)^(-(4*α/(2*α+1))) := by
    unfold y
    rw [← Real.rpow_natCast (n:ℝ) 2]
    rw [← Real.rpow_sub hn0]
    congr 1
    push_cast
    field_simp
    ring
  have he' : y^(-(2*α)) = (n:ℝ)^(-(4*α/(2*α+1))) := by
    unfold y
    rw [← Real.rpow_mul hn0.le]
    congr 1
    ring
  unfold histogramBound
  push_cast
  calc
    _ ≤ 2*y*(R^2+1)/(n:ℝ)^2 + 2*(2*y)*R^2/((n:ℝ)^2*ρ) + y^(-(2*α))*R^2 := by
      refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hy0 h₁ (by linarith)) (sq_nonneg _))
      · gcongr
      · gcongr
    _ = _ := by
      rw [he',← he,denseConstant]
      ring

/-- With k=n² the private risk decays faster than 1/n for every
1/2 < α < 1 and every fixed positive budget. -/
theorem zero_variation_dense (hα : 0 < α) (hα' : α < 1)
    (hR : 0 ≤ R) (hn : 0 < n) (hρ : 0 < ρ) :
    zeroVariationRisk α R (n^2) n ρ ≤
      ENNReal.ofReal (denseConstant R ρ * (n:ℝ)^(-(4*α/(2*α+1)))) := by
  letI : NeZero (denseResolution α n) := ⟨(Nat.ceil_pos.mpr
    (by positivity : 0 < (n:ℝ)^(2/(2*α+1)))).ne'⟩
  exact (zero_variation_upper (denseResolution α n) hα hα' hR (by positivity) hn hρ).trans
    (ENNReal.ofReal_le_ofReal (dense_bound hα R hn hρ))

theorem zero_variation_lt_recip (hα : 1/2 < α) (hα' : α < 1)
    (hR : 0 ≤ R) (hρ : 0 < ρ) {C : ℝ} (hC : 0 < C) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C * (Real.log n)^r) *
      zeroVariationRisk α R (n^2) n ρ < ENNReal.ofReal ((n:ℝ)⁻¹) := by
  let c := denseConstant R ρ
  have hc : 0 < c := by unfold c denseConstant; positivity
  have ha : 0 < α := by linarith
  have hg : 0 < 4*α/(2*α+1) - 1 := sub_pos.mpr
    ((one_lt_div (by positivity)).mpr (by linarith))
  have h := ((isLittleO_log_rpow_rpow_atTop r hg).comp_tendsto
    tendsto_natCast_atTop_atTop).def (show 0 < 1 / (2*C*c) by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn0 := zero_lt_one.trans_le hn1
  have hl := Real.log_nonneg hn1
  change ‖(Real.log n)^r‖ ≤ 1/(2*C*c) * ‖(n:ℝ)^(4*α/(2*α+1)-1)‖ at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn
  refine lt_of_le_of_lt (mul_le_mul_right (zero_variation_dense ha hα' hR hn' hρ) _)
    ?_
  rw [← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  calc
    _ ≤ C*(1/(2*C*c) * (n:ℝ)^(4*α/(2*α+1)-1)) * (c*(n:ℝ)^(-(4*α/(2*α+1)))) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC.le) (by positivity)
    _ = (n:ℝ)⁻¹ / 2 := by
      rw [Real.rpow_sub hn0,Real.rpow_one,Real.rpow_neg hn0.le]
      field_simp
    _ < _ := half_lt_self (by positivity)

/-- The factor 1/n in the capped expression of IV.9 prevents its
extension to the degenerate radius, even with logarithmic losses. -/
theorem zero_variation_no_lower (hα : 1/2 < α) (hα' : α < 1)
    (hR : 0 ≤ R) (hρ : 0 < ρ) {C : ℝ} (hC : 0 < C) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C * (Real.log n)^r) *
      zeroVariationRisk α R (n^2) n ρ < min 1 (independentTable α 1 ((n^2:ℕ):ℝ) n ρ) := by
  filter_upwards [zero_variation_lt_recip hα hα' hR hρ hC r, eventually_ge_atTop (1:ℕ)]
    with n hn hn'
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn0 := zero_lt_one.trans_le hn1
  have he : ENNReal.ofReal ((n:ℝ)⁻¹) ≤ min 1 (independentTable α 1 ((n^2:ℕ):ℝ) n ρ) := by
    refine le_min (by simpa using ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hn1)) ?_
    rw [independentTable,one_mul,ENNReal.ofReal_inv_of_pos hn0]
    exact le_add_right (le_add_right (le_add_right le_rfl))
  exact hn.trans_le he

/-- The general supremum in IV.9 also fails for zero variation.
Already its p=1 term is at least 1/(2n). -/
theorem zero_variation_no_general (hα : 1/2 < α) (hα' : α < 1)
    (hR : 0 ≤ R) (hρ : 0 < ρ) {C : ℝ} (hC : 0 < C) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C * (Real.log n)^r) *
      zeroVariationRisk α R (n^2) n ρ <
      ⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal (((p:ℝ)^(2*α) +
        ∑ _ : Unit, independentPrecision (2*α) p (n^2:ℕ) n ρ)⁻¹) := by
  filter_upwards [zero_variation_lt_recip hα hα' hR hρ (by positivity : 0 < 2*C) r,
    eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn0 := zero_lt_one.trans_le hn1
  have hh := ENNReal.mul_lt_mul_right (by norm_num : ENNReal.ofReal ((2:ℝ)⁻¹) ≠ 0)
    ENNReal.ofReal_ne_top hn
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    show (2:ℝ)⁻¹ * (2*C * (Real.log n)^r) = C * (Real.log n)^r by ring,
    ← mul_inv] at hh
  refine hh.trans_le (le_iSup_of_le (1:ℕ) (le_iSup_of_le Nat.one_pos
    (ENNReal.ofReal_le_ofReal ?_)))
  rw [Nat.cast_one,Real.one_rpow,Fintype.sum_unique,independentPrecision,
    Real.one_rpow,one_mul]
  apply inv_anti₀ (by positivity)
  have he := min_le_left (n:ℝ) ((1:ℝ)^(2*α-1)*ρ*n^2)
  exact (add_le_add_right ((min_le_right _ _).trans he) _).trans (by linarith)

end WeakSobolevRates
end FormalDP
end
