import FormalDP.Analysis.SmoothEnergy
import FormalDP.Statistics.Models.SparseObservation
import FormalDP.Statistics.Models.GridSignals

/-!
# Smooth sparse random paths on the unit interval

Choose a window uniformly. The partition of unity preserves the mean,
the window mass controls every path, and the overlap controls the chance
of observing a nonzero signal at each private location. The smoothness
here is C∞ for each path, with no common derivative bounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
namespace FormalDP
open TrigonometricSystem GridSignals

namespace SmoothSparseCurve

def SmoothSignal (f : Signal) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, f.eval x = g (coord x)

def Paths (P : RandomCurve (uniform 1)) := ∀ u, SmoothSignal (P.path u)

theorem SmoothSignal.continuous {f : Signal} (h : SmoothSignal f) : Continuous f.eval := by
  obtain ⟨g,hg,he⟩ := h
  simp_rw [funext he]
  exact hg.continuous.comp coord_continuous

variable {m : ℕ} (f : Signal) (W : EqualEnergy.Windows (uniform 1) coord (fun x => (f.eval x)^2) m)

def path (j : Fin m) : Signal :=
  let v (x : Box 1) := m * f.eval x * W.mask j (coord x)
  have hv : Measurable v := (measurable_const.mul f.measurable).mul
    ((W.smooth j).continuous.measurable.comp coord_continuous.measurable)
  have hi : MemLp v 2 (uniform 1) := by
    refine (f.memLp.const_mul (m:ℝ)).mono hv.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    unfold v
    rw [norm_mul, Real.norm_of_nonneg (W.bounds j x).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (W.bounds j x).2
  ⟨v,hv,hi⟩

variable [NeZero m]

def law : RandomCurve (uniform 1) where
  Ω := Fin m
  law := SparseCurve.uniform m
  path := path f W
  joint := measurable_from_prod_countable_right fun j => (path f W j).measurable
  mean := f
  integrable _ := Integrable.of_finite
  mean_eq x := by
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    rw [integral_fintype Integrable.of_finite]
    simp only [Measure.real,SparseCurve.mass,ENNReal.toReal_inv,ENNReal.toReal_natCast,
      smul_eq_mul,path,← Finset.mul_sum,W.total]
    field_simp

theorem smooth (hf : SmoothSignal f) : Paths (law f W) := by
  obtain ⟨g,hg,he⟩ := hf
  intro j
  refine ⟨fun y => m * g y * W.mask j y, (contDiff_const.mul hg).mul (W.smooth j),fun x => ?_⟩
  simp only [law,path,he]

theorem support (x : Box 1) :
    (law f W).law.real {u | ((law f W).path u).eval x ≠ 0} ≤ 2 / (m:ℝ) := by
  let S := {j : Fin m | W.mask j (coord x) ≠ 0}
  have hs : {j | (path f W j).eval x ≠ 0} ⊆ S := by
    intro j hj h
    exact hj (by simp [path,show W.mask j (coord x) = 0 from h])
  refine le_trans (measureReal_mono (μ := SparseCurve.uniform m) hs) ?_
  rw [← integral_indicator_one ((Set.toFinite S).measurableSet),
    integral_fintype Integrable.of_finite,div_eq_inv_mul]
  simp only [Measure.real,SparseCurve.mass,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (W.overlap x)
  by_cases h : W.mask j (coord x) = 0 <;> simp [S,h]

theorem error (j : Fin m) :
    ‖(path f W j).toLp - f.toLp‖^2 ≤ (2*(m:ℝ) + 1) * ‖f.toLp‖^2 := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have he : ‖f.toLp‖^2 = ∫ x, (f.eval x)^2 ∂uniform 1 := by
    rw [real_l2_norm_sq]
    exact integral_congr_ae (f.memLp.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h)
  let g (x : Box 1) := W.mask j (coord x)^2 * (f.eval x)^2
  have hg : Integrable g (uniform 1) := by
    refine f.memLp.integrable_sq.mono'
      ((((W.smooth j).continuous.measurable.comp coord_continuous.measurable).pow_const
        2).aestronglyMeasurable.mul f.memLp.integrable_sq.1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (W.bounds j x).1 (W.bounds j x).2)
  rw [he,real_l2_norm_sq]
  refine le_trans (integral_mono_ae (Lp.memLp ((path f W j).toLp - f.toLp)).integrable_sq
    ((hg.const_mul ((m:ℝ)^2)).add f.memLp.integrable_sq) ?_) ?_
  · filter_upwards [Lp.coeFn_sub (path f W j).toLp f.toLp,
      (path f W j).memLp.coeFn_toLp,f.memLp.coeFn_toLp] with x hs hp hf
    rw [hs,Pi.sub_apply]
    change ((path f W j).memLp.toLp _ x - f.memLp.toLp _ x)^2 ≤ _
    rw [hp,hf]
    simp only [path,Pi.add_apply,g]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (W.bounds j x).1) (sq_nonneg (f.eval x))]
  · simp only [Pi.add_apply]
    rw [integral_add (hg.const_mul _) f.memLp.integrable_sq,integral_const_mul]
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (W.mass j)
      (sq_nonneg (m:ℝ))) _) ?_
    exact le_of_eq (by field_simp)

omit [NeZero m] in
/-- A single law works simultaneously for every design and every
measurement count. The support estimate applies to entire records. -/
theorem exists_admissible {S : Set Signal} (hf : f ∈ S) (hg : SmoothSignal f)
    (he : 0 < ‖f.toLp‖^2) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (hs : (2*(m:ℝ)+1) * ‖f.toLp‖^2 ≤ B^2) :
    ∃ P ∈ RandomCurve.admissible S B, P.mean = f ∧ Paths P ∧
      ∀ (Q : Measure (Box 1)) [IsProbabilityMeasure Q] (k : ℕ),
        HasCostCoupling (P.independent Q k) (iidLaw (FeatureRegression.input Q 1) k)
          mismatch ((k:ℝ) * (2 / m)) := by
  letI : NeZero m := ⟨hm.ne'⟩
  have h0 (t : ℝ) : ∀ᵐ x ∂uniform 1, coord x ≠ t :=
    coord_preserving.quasiMeasurePreserving.ae ((volume.restrict unitInterval).ae_ne t)
  have he' : 0 < ∫ x, (f.eval x)^2 ∂uniform 1 := by
    refine he.trans_eq ?_
    rw [real_l2_norm_sq]
    exact integral_congr_ae (f.memLp.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h)
  obtain ⟨W⟩ := EqualEnergy.smooth_partition coord_continuous.measurable h0
    (fun x => (x 0).property) f.memLp.integrable_sq (fun _ => sq_nonneg _) he' hm
  exact ⟨law f W,⟨hf,ae_of_all _ fun j => (sq_le_sq₀ (norm_nonneg _) hB).mp
    ((error f W j).trans hs)⟩,rfl,smooth f W hg,
    fun Q _ k => (law f W).noise_coupling (support f W) Q k⟩

end SmoothSparseCurve
end FormalDP
end
