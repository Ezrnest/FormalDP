import FormalDP.Analysis.Gagliardo
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Equal bins and local averages on the unit interval

Use the usual half-open bins, with the right endpoint assigned to the
last bin. The approximation bound follows directly from the in-domain
Gagliardo seminorm. It requires no boundary extension.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FormalDP
open TrigonometricSystem
namespace IntervalHistogram

variable {p : ℕ} [NeZero p]

private def clamp (p : ℕ) [NeZero p] (j : ℕ) : Fin p :=
  ⟨min j (p-1),by have := NeZero.pos p; omega⟩

def index (p : ℕ) [NeZero p] (x : Box 1) := clamp p ⌊(x 0).val * p⌋₊

theorem measurable_index (p : ℕ) [NeZero p] : Measurable (index p) :=
  (measurable_of_countable (clamp p)).comp
    ((measurable_subtype_coe.comp (measurable_pi_apply (0 : Fin 1))).mul measurable_const).nat_floor

def cell (j : Fin p) := {x : Box 1 | index p x = j}

theorem measurable_cell (j : Fin p) : MeasurableSet (cell j) :=
  measurableSet_eq_fun (measurable_index p) measurable_const

theorem bounds (j : Fin p) {x : Box 1} (hx : x ∈ cell j) :
    (x 0).val ∈ Icc ((j.val : ℝ) / p) ((j.val+1:ℝ) / p) := by
  have hp := NeZero.pos p
  have hp' : 0 < (p:ℝ) := by positivity
  rcases (x 0).property with ⟨ha,hb⟩
  have he := congrArg Fin.val (show index p x = j from hx)
  change min ⌊(x 0).val * p⌋₊ (p-1) = j.val at he
  rw [mem_Icc,div_le_iff₀ hp',le_div_iff₀ hp']
  refine ⟨(Nat.cast_le.mpr (show j.val ≤ ⌊(x 0).val * p⌋₊ by omega)).trans
    (Nat.floor_le (by positivity)),?_⟩
  rcases le_or_gt ⌊(x 0).val * p⌋₊ (p-1) with h|h
  · rw [← he,min_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  · have hh : (j.val:ℝ)+1 = p := by exact_mod_cast (show j.val+1=p by omega)
    rw [hh]
    simpa using mul_le_mul_of_nonneg_right hb hp'.le

theorem diameter {x y : Box 1} (h : index p x = index p y) :
    ‖point y - point x‖ ≤ (p:ℝ)⁻¹ := by
  have hx := bounds (index p y) (x := x) h
  have hy := bounds (index p y) (x := y) rfl
  have hd : ((index p y).val+1:ℝ) / p =
      ((index p y).val:ℝ) / p + (p:ℝ)⁻¹ := by rw [add_div,one_div]
  have he : ‖point y - point x‖ = |(y 0).val - (x 0).val| := by
    rw [EuclideanSpace.norm_eq]
    simp [point,embed,Real.sqrt_sq_eq_abs]
  rw [he,abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem mass (j : Fin p) : (uniform 1).real (cell j) = (p:ℝ)⁻¹ := by
  let w (x : Box 1) := (x 0).val
  have hw : MeasurePreserving w (uniform 1) (volume.restrict unitInterval) :=
    (show MeasurePreserving (fun t : unitInterval => t.val) interval
      (volume.restrict unitInterval) from ⟨measurable_subtype_coe,
        map_comap_subtype_coe measurableSet_Icc _⟩).comp
      (measurePreserving_eval (fun _ : Fin 1 => interval) 0)
  have hp := NeZero.pos p
  have hp' : 0 < (p:ℝ) := by positivity
  let I := Ico ((j.val:ℝ)/p) ((j.val+1:ℝ)/p)
  have hi : I ⊆ unitInterval := by
    intro x h
    refine ⟨le_trans (by positivity) h.1,h.2.le.trans ?_⟩
    rw [div_le_one hp']
    exact_mod_cast j.isLt
  have he : cell j =ᵐ[uniform 1] w ⁻¹' I := by
    filter_upwards [hw.quasiMeasurePreserving.ae ((volume.restrict unitInterval).ae_ne 1)] with x hx
    have hu : w x ∈ Icc (0:ℝ) 1 := (x 0).property
    have hn := mul_nonneg hu.1 hp'.le
    have ht : ⌊w x * p⌋₊ < p := (Nat.floor_lt hn).mpr (by
      simpa using mul_lt_mul_of_pos_right (hu.2.lt_of_ne hx) hp')
    apply propext
    change clamp p ⌊w x * p⌋₊ = j ↔ w x ∈ I
    rw [Fin.ext_iff,show (clamp p ⌊w x * p⌋₊).val = ⌊w x * p⌋₊ from
      min_eq_left (by omega),Nat.floor_eq_iff hn,mem_Ico,div_le_iff₀ hp',lt_div_iff₀ hp']
  rw [Measure.real,measure_congr he,hw.measure_preimage measurableSet_Ico.nullMeasurableSet,
    Measure.restrict_apply measurableSet_Ico,inter_eq_left.mpr hi,Real.volume_Ico,
    add_div,one_div,add_sub_cancel_left,ENNReal.toReal_ofReal (by positivity)]

def average (p : ℕ) [NeZero p] (f : Box 1 → ℝ) (x : Box 1) :=
  p * ∫ y in cell (index p x), f y ∂uniform 1

variable {f : Box 1 → ℝ}

theorem square_average (hf : MemLp f 2 (uniform 1)) (j : Fin p) :
    ((p:ℝ) * ∫ y in cell j, f y ∂uniform 1)^2 ≤
      p * ∫ y in cell j, (f y)^2 ∂uniform 1 := by
  let a := (p:ℝ) * ∫ y in cell j, f y ∂uniform 1
  have hp := NeZero.pos p
  have hh : (∫ y in cell j, 2*a*f y - a^2 ∂uniform 1) ≤
      ∫ y in cell j, (f y)^2 ∂uniform 1 := by
    refine integral_mono ((((hf.integrable (by norm_num)).restrict).const_mul _).sub
      (integrable_const _)) hf.integrable_sq.restrict (fun y => ?_)
    change 2*a*f y - a^2 ≤ _
    nlinarith [sq_nonneg (f y-a)]
  rw [integral_sub (((hf.integrable (by norm_num)).restrict).const_mul _) (integrable_const _),
    integral_const_mul,setIntegral_const,mass,smul_eq_mul] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg p))
  unfold a
  exact le_of_eq (by field_simp; ring)

private theorem local_error (p : ℕ) [NeZero p] (hf : MemLp f 2 (uniform 1)) (x : Box 1) :
    ENNReal.ofReal ((average p f x - f x)^2) ≤
      ENNReal.ofReal p * ∫⁻ y in cell (index p x), ENNReal.ofReal ((f y-f x)^2) ∂uniform 1 := by
  have hg : MemLp (fun y => f y - f x) 2 (uniform 1) := hf.sub (memLp_const (f x))
  rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable_sq.restrict
    (ae_of_all _ fun _ => sq_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg p)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (square_average hg (index p x)))
  have hp := NeZero.pos p
  rw [integral_sub ((hf.integrable (by norm_num)).restrict) (integrable_const _),
    setIntegral_const,mass,smul_eq_mul,mul_sub,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact le_rfl

private theorem scale {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (hu : d ≤ (p:ℝ)⁻¹) :
    (p:ℝ) ≤ (p:ℝ)^(-(2*s)) * d ^ (-(1:ℝ)-2*s) := by
  have hp := NeZero.pos p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hd hu (by linarith : -(1:ℝ)-2*s ≤ 0)) (by positivity))
  rw [Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),
    ← Real.rpow_add (by positivity),show -(2*s) + -(-(1:ℝ)-2*s) = 1 by ring,Real.rpow_one]

/-- The factor 1/p from the cell mass cancels the leading dimension
in the kernel exponent. The diagonal is handled without dividing by zero. -/
theorem error (p : ℕ) [NeZero p] (hf : MemLp f 2 (uniform 1)) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ x, ENNReal.ofReal ((average p f x - f x)^2) ∂uniform 1) ≤
      ENNReal.ofReal ((p:ℝ)^(-(2*s))) * gagliardo s f := by
  unfold gagliardo
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => (local_error p hf x).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (cell (index p x)) _)
  refine lintegral_mono_ae (ae_restrict_of_forall_mem (measurable_cell _) fun y hy => ?_)
  rw [← mul_assoc,Nat.cast_one]
  by_cases he : y = x
  · subst y
    simp
  have hd : 0 < ‖point y - point x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => he (by
    ext i
    exact congrArg (fun z : Point 1 => z i) h))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (p:ℝ)^(-(2*s)))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (scale hs hd
    (diameter (show index p y = index p x from hy).symm))) _

end IntervalHistogram
end FormalDP
end
