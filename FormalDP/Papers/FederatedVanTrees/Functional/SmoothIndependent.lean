import FormalDP.Statistics.Models.SmoothSparseCurve
import FormalDP.Papers.FederatedVanTrees.Functional.IndependentGap

/-!
# The independent-design obstruction persists for smooth sample paths

All means in the construction are finite trigonometric sums. Every
realization is a globally smooth function restricted to the interval.
Only the spatial L² deviation is constrained in this comparison.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
namespace FormalDP
open Resolution TrigonometricSystem Sobolev RandomCurve GridSignals SmoothSparseCurve

namespace CurveRates
variable {p m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : ι → ℝ} {a s B L α R : ℝ} {S : Set Signal}

def smoothIndependentRisk (S : Set Signal) (B : ℝ) (Q : ι → Measure (Box 1))
    (k n : ι → ℕ) (ρ : ι → ℝ) :=
  risk (Y := fun i => Dataset (Box 1 × E 1) (k i)) n ρ
    {P ∈ admissible S B | Paths P} (fun P i => P.independent (Q i) (k i)) RandomCurve.mean

variable (Q : ι → Measure (Box 1)) [∀ i, IsProbabilityMeasure (Q i)]
    (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
include hρ

theorem smooth_cube (hm : 0 < m) (hp : 24 ≤ p) (ha : 0 < a) (hB : 0 < B)
    (V : OrthonormalFeatures (uniform 1) p)
    (hS : ∀ v, V.regression (SignCube.vertex a v) ∈ S ∧
      SmoothSignal (V.regression (SignCube.vertex a v)))
    (hs : (2*(m:ℝ)+1) * ((p:ℝ)*a^2) ≤ B^2)
    (hd : 32 * (∑ i, Real.sqrt (ρ i) * (n i * ((k i:ℝ) * (2 / m)))) ≤ Real.sqrt p) :
    ENNReal.ofReal ((p:ℝ)*a^2/64) ≤ smoothIndependentRisk S B Q k n ρ := by
  let f (v : Fin p → Bool) := V.regression (SignCube.vertex a v)
  have he (v) : ‖(f v).toLp‖^2 = (p:ℝ)*a^2 := by
    rw [show f v = _ from rfl,OrthonormalFeatures.toLp_regression,V.norm_synthesis,
      SignCube.norm_sq]
  have hp' : 0 < p := by omega
  choose P hP heq hsmooth hc using fun v =>
    SmoothSparseCurve.exists_admissible (f v) (hS v).1 (hS v).2
      (by rw [he]; positivity) hm hB.le (by rw [he]; exact hs)
  refine federatedMinimaxRisk_sign hp ha n hρ {P ∈ admissible S B | Paths P}
    (fun P i => P.independent (Q i) (k i)) (fun P => P.mean.toLp) P
    (fun v => ⟨hP v,hsmooth v⟩) V.synthesis.adjoint V.synthesis.adjoint.continuous.measurable
    (fun v y => ?_) (fun i => iidLaw (FeatureRegression.input (Q i) 1) (k i))
    (fun v i => hc v (Q i) (k i)) hd
  rw [heq]
  exact V.loss (SignCube.vertex a v) y

/-- Twice the rounded number of cells absorbs the overlap. Shrinking
the fluctuation radius by a factor three covers all rounding cases. -/
theorem smooth_of_blocks (hB : 0 < B) (hL : 0 < L)
    (hS : HasSpectralBlocks {f ∈ S | SmoothSignal f} s L) (hs : 0 ≤ s) (hp : 24 ≤ p)
    (hd : 32 * (∑ i, Real.sqrt (ρ i) * (n i * (k i:ℝ))) ≤ (p:ℝ)^s * Real.sqrt p) :
    ENNReal.ofReal (min L ((B/3)^2) / (p:ℝ)^s / 64) ≤ smoothIndependentRisk S B Q k n ρ := by
  let m := ⌈(p:ℝ)^s⌉₊
  have hp' : 0 < p := by omega
  have hs' : 0 < (p:ℝ)^s := by positivity
  have hm : 0 < m := Nat.ceil_pos.mpr hs'
  have hb : 0 < min L ((B/3)^2) := by positivity
  obtain ⟨V,hV⟩ := hS p hp'
  rw [← radius_sq hp' s hb]
  apply smooth_cube Q k n hρ (by positivity : 0 < 2*m) hp (radius_pos hp' s hb) hB V
  · intro v
    apply hV
    rw [SignCube.norm_sq,radius_sq hp' s hb]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hs'.le
  · rw [radius_sq hp' s hb]
    have hu : 2*((↑(2*m) : ℝ))+1 ≤ 9 * (p:ℝ)^s := by
      push_cast
      have hh : (m:ℝ) < (p:ℝ)^s + 1 := Nat.ceil_lt_add_one hs'.le
      linarith [Real.one_le_rpow (by exact_mod_cast hp' : 1 ≤ (p:ℝ)) hs]
    refine le_trans (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
    rw [mul_assoc,mul_div_cancel₀ _ hs'.ne']
    linarith [min_le_right L ((B/3)^2)]
  · push_cast
    rw [show (2:ℝ) / (2*m) = (m:ℝ)⁻¹ by field_simp]
    simp only [← div_eq_mul_inv,← mul_div_assoc,← Finset.sum_div]
    rw [div_le_iff₀ (by positivity),mul_comm (Real.sqrt _)]
    exact hd.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.sqrt_nonneg _))

/-- The extra lower bound remains valid for a class of smooth paths.
The locations can follow any probability laws, even point masses. -/
theorem smooth_sparse_rate (hS : HasSpectralBlocks {f ∈ S | SmoothSignal f} (2*α) L)
    (hα : 1/2 < α) (hL : 0 < L) (hB : 0 < B) :
    ENNReal.ofReal (sparseConstant α L (B/3) *
      (max 1 (∑ i, Real.sqrt (ρ i) * (n i * (k i:ℝ)))) ^ (-(2*α / (2*α + 1/2)))) ≤
        smoothIndependentRisk S B Q k n ρ := by
  obtain ⟨p,hp,hd,he⟩ := sparse_resolution hα hL (by positivity : 0 < B/3)
    (∑ i, Real.sqrt (ρ i) * (n i * (k i:ℝ)))
  exact (ENNReal.ofReal_le_ofReal he).trans
    (smooth_of_blocks Q k n hρ hB hL hS (by linarith) hp hd)

end CurveRates
namespace WeakSobolevRates
open CurveRates
variable {α R B : ℝ}

theorem smooth_blocks (hα : 0 ≤ α) (R : ℝ) :
    HasSpectralBlocks {f ∈ weakBall 1 α R | SmoothSignal f} (2*α) (R^2 / weakConstant 1 α) := by
  intro p hp
  obtain ⟨V,hV⟩ := weak_smooth_interval hα R p hp
  refine ⟨V,fun θ hθ => ?_⟩
  obtain ⟨hf,g,hg,he⟩ := hV θ hθ
  exact ⟨hf,g,hg.of_le le_top,he⟩

def smoothSingleRisk (α R B : ℝ) (n : ℕ) :=
  smoothIndependentRisk (weakBall 1 α R) B (fun _ : Unit => uniform 1) (fun _ => 1)
    (fun _ => n) (fun _ => (n:ℝ)⁻¹)

theorem smooth_single (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (sparseConstant α (R^2 / weakConstant 1 α) (B/3) *
      (n:ℝ)^(-(2*α / (4*α+1)))) ≤ smoothSingleRisk α R B n := by
  have ha : 0 < α := by linarith
  have hh := smooth_sparse_rate (fun _ : Unit => uniform 1) (fun _ => 1) (fun _ => n)
    (ρ := fun _ => (n:ℝ)⁻¹) (fun _ => by positivity) (smooth_blocks ha.le R)
    hα (div_pos (pow_pos hR _) (weakConstant_pos 1 ha.le)) hB
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : Real.sqrt ((n:ℝ)⁻¹) * n = Real.sqrt n := by
    rw [Real.sqrt_inv,mul_comm,← div_eq_mul_inv,div_eq_iff (by positivity),
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hs : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn'
  have hu : (Real.sqrt n)^(-(2*α / (2*α + 1/2))) = (n:ℝ)^(-(2*α / (4*α+1))) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp
    ring
  simpa only [smoothSingleRisk,Fintype.sum_unique,Nat.cast_one,mul_one,he,max_eq_right hs,hu] using hh

/-- Smoothness of the individual paths, without uniform control, does
not suffice for a matching upper bound in the independent-design row. -/
theorem independent_smooth_no_match (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B)
    {C : ℝ} (hC : 0 < C) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C * (Real.log n)^r) *
      independentTable α 1 1 n (n:ℝ)⁻¹ < smoothSingleRisk α R B n := by
  have hL := div_pos (pow_pos hR 2) (weakConstant_pos 1 (by linarith : 0 ≤ α))
  have hc := sparseConstant_pos α hL (by positivity : 0 < B/3)
  filter_upwards [table_eventually_lt hα hc hC r, eventually_gt_atTop (0:ℕ)] with n hn h
  exact hn.trans_le (smooth_single hα hR hB h)

end WeakSobolevRates
end FormalDP
end
