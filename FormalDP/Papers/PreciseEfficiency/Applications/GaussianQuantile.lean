import FormalDP.Statistics.Models.GaussianLocationScale
import FormalDP.Papers.PreciseEfficiency.Extensions.DifferentiableTarget
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Gaussian quantiles with unknown scale

This file formalizes the analytic core of `prop:gauss-quantile-unknown-scale`,
including its actual positive-scale location--scale DQM instantiation and the
rank-one pullback used by the local minimax theorem.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix NNReal ENNReal RealInnerProductSpace Topology
namespace FormalDP

def gaussianQuantileResidualIntegral (zα a : ℝ) : ℝ :=
  ∫ z, |gaussianQuantileResidual zα a z| ∂gaussianReal 0 1

structure GaussianQuantileInfluence (zα : ℝ) where
  toFun : ℝ → ℝ
  measurable_toFun : Measurable toFun
  abs_le : ∀ z, |toFun z| ≤ 1 / 2
  nuisance_zero :
    ∫ z, toFun z * gaussianQuantileNuisance zα z ∂gaussianReal 0 1 = 0

/-! The residual's nonsmoothness is confined to a finite Gaussian-null set.

The polynomial certificate below is the missing regularity step for the
one-dimensional variational problem. It is stated independently of a choice
of minimizer, so it can also be reused for the sign influence and for any
future differentiation of the residual integral. -/

theorem gaussianQuantileResidual_zero_set_finite (zα a : ℝ) :
    Set.Finite {z : ℝ | gaussianQuantileResidual zα a z = 0} := by
  let p : Polynomial ℝ :=
    Polynomial.C (-a) * Polynomial.X ^ 2 +
      Polynomial.C (1 + a * zα) * Polynomial.X ^ 1 + Polynomial.C a
  have hp : p ≠ 0 := by
    intro hp
    by_cases ha : a = 0
    · have hp1 := congrArg (fun q : Polynomial ℝ => q.eval 1) hp
      norm_num [p, ha, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hp1
    · have hp0 := congrArg (fun q : Polynomial ℝ => q.eval 0) hp
      norm_num [p, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hp0
      exact ha hp0
  refine (Polynomial.finite_setOf_isRoot hp).subset ?_
  intro z hz
  change p.IsRoot z
  change p.eval z = 0
  change gaussianQuantileResidual zα a z = 0 at hz
  unfold gaussianQuantileResidual gaussianQuantileNuisance at hz
  have hpoly : -(a * z ^ 2) + (1 + a * zα) * z + a = 0 := by
    convert hz using 1 <;> ring
  convert hpoly using 1 <;>
    simp [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] <;> ring

theorem gaussianQuantileResidual_zero_set_ae (zα a : ℝ) :
    ∀ᵐ z : ℝ ∂gaussianReal 0 1, gaussianQuantileResidual zα a z ≠ 0 := by
  rw [ae_iff]
  have hfinite := gaussianQuantileResidual_zero_set_finite zα a
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  have hzero : gaussianReal 0 1
      {z : ℝ | gaussianQuantileResidual zα a z = 0} = 0 :=
    hfinite.measure_zero (gaussianReal 0 1)
  simpa only [Set.mem_setOf_eq, not_ne_iff] using hzero

theorem gaussianQuantileResidual_abs_hasDerivAt
    (zα a z : ℝ) (hz : gaussianQuantileResidual zα a z ≠ 0) :
    HasDerivAt (fun b : ℝ => |gaussianQuantileResidual zα b z|)
      (-gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z)) a := by
  have hR : HasDerivAt (fun b : ℝ => gaussianQuantileResidual zα b z)
      (-gaussianQuantileNuisance zα z) a := by
    simpa [gaussianQuantileResidual, sub_eq_add_neg, mul_comm, mul_left_comm,
      mul_assoc] using
      ((hasDerivAt_id a).mul_const (gaussianQuantileNuisance zα z)).const_sub z
  have hsgn : (SignType.sign (gaussianQuantileResidual zα a z) : ℝ) =
      Real.sign (gaussianQuantileResidual zα a z) := by
    obtain hh | hh := lt_or_gt_of_ne hz
    · rw [sign_neg hh]
      simp [Real.sign, hh, not_lt.mpr (le_of_lt hh)]
    · rw [sign_pos hh]
      simp [Real.sign, hh, not_lt_of_ge (le_of_lt hh)]
  have habs := (hasDerivAt_abs hz).comp a hR
  simpa [Function.comp_def, smul_eq_mul, hsgn, mul_comm] using habs

private theorem gaussianQuantileResidual_abs_lipschitz (z H : ℝ) :
    LipschitzWith (Real.nnabs H) (fun b : ℝ => |z - b * H|) := by
  have haff : LipschitzWith (Real.nnabs H) (fun b : ℝ => z - b * H) := by
    rw [← Real.toNNReal_abs]
    apply LipschitzWith.of_dist_le'
    intro b c
    simp only [Real.dist_eq]
    calc
      |z - b * H - (z - c * H)| = |(c - b) * H| := by congr 1 <;> ring
      _ = |c - b| * |H| := abs_mul _ _
      _ = |H| * |b - c| := by rw [abs_sub_comm, mul_comm]
      _ ≤ |H| * dist b c := by
        simp only [Real.dist_eq]
        exact le_rfl
  have habs : LipschitzWith 1 (fun x : ℝ => |x|) := by
    apply LipschitzWith.mk_one
    intro x y
    change |(|x| - |y|)| ≤ |x - y|
    exact norm_abs_sub_abs x y
  simpa [Function.comp_def] using habs.comp haff

theorem gaussianQuantileResidualIntegral_hasDerivAt (zα a : ℝ) :
    HasDerivAt (fun b : ℝ => gaussianQuantileResidualIntegral zα b)
      (-∫ z, gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1) a := by
  have hH := gaussianQuantileNuisance_integrable zα
  have hR := gaussianQuantileResidual_integrable zα a
  have hFint : Integrable (fun z => |gaussianQuantileResidual zα a z|)
      (gaussianReal 0 1) := hR.abs
  have hFmeas : ∀ᶠ b : ℝ in 𝓝 a,
      AEStronglyMeasurable (fun z => |gaussianQuantileResidual zα b z|)
        (gaussianReal 0 1) := by
    filter_upwards [] with b
    apply Continuous.aestronglyMeasurable
    unfold gaussianQuantileResidual gaussianQuantileNuisance
    fun_prop
  have hFprime : AEStronglyMeasurable
      (fun z => -gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z)) (gaussianReal 0 1) := by
    apply hH.aestronglyMeasurable.neg.mul
    exact (measurable_realSign.comp (by
      unfold gaussianQuantileResidual gaussianQuantileNuisance
      fun_prop)).aestronglyMeasurable
  have hlips : ∀ᵐ z ∂gaussianReal 0 1,
      LipschitzOnWith (Real.nnabs (gaussianQuantileNuisance zα z))
        (fun b : ℝ => |gaussianQuantileResidual zα b z|) Set.univ := by
    filter_upwards [] with z
    have hh := gaussianQuantileResidual_abs_lipschitz z
      (gaussianQuantileNuisance zα z)
    simpa [gaussianQuantileResidual] using hh.lipschitzOnWith (s := Set.univ)
  have hdiff : ∀ᵐ z ∂gaussianReal 0 1,
      HasDerivAt (fun b : ℝ => |gaussianQuantileResidual zα b z|)
        (-gaussianQuantileNuisance zα z *
          Real.sign (gaussianQuantileResidual zα a z)) a := by
    filter_upwards [gaussianQuantileResidual_zero_set_ae zα a] with z hz
    exact gaussianQuantileResidual_abs_hasDerivAt zα a z hz
  have hh := hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := gaussianReal 0 1) (s := Set.univ) (x₀ := a)
    (bound := fun z => gaussianQuantileNuisance zα z)
    (F := fun b z => |gaussianQuantileResidual zα b z|)
    (F' := fun z => -gaussianQuantileNuisance zα z *
      Real.sign (gaussianQuantileResidual zα a z))
    (by simp) hFmeas hFint hFprime hlips hH hdiff
  unfold gaussianQuantileResidualIntegral
  apply hh.2.congr_deriv
  rw [← integral_neg]
  congr 1
  funext z
  ring

theorem gaussianQuantile_stationary_of_minimizer (zα a : ℝ)
    (hmin : ∀ b : ℝ, gaussianQuantileResidualIntegral zα a ≤
      gaussianQuantileResidualIntegral zα b) :
    ∫ z, gaussianQuantileNuisance zα z *
      Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0 := by
  have hminon : IsMinOn (fun b : ℝ => gaussianQuantileResidualIntegral zα b)
      Set.univ a := isMinOn_univ_iff.mpr hmin
  have hlocal : IsLocalMin (fun b : ℝ => gaussianQuantileResidualIntegral zα b) a :=
    hminon.isLocalMin (by simp)
  have hzero := hlocal.hasDerivAt_eq_zero
    (gaussianQuantileResidualIntegral_hasDerivAt zα a)
  exact neg_eq_zero.mp hzero

namespace GaussianQuantileInfluence

theorem integrable_mul (φ : GaussianQuantileInfluence zα)
    {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun z => φ.toFun z * f z) (gaussianReal 0 1) := by
  apply hf.norm.mono'
    (φ.measurable_toFun.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with z
  change |φ.toFun z * f z| ≤ |f z|
  rw [abs_mul]
  calc
    |φ.toFun z| * |f z| ≤ 1 * |f z| :=
      mul_le_mul_of_nonneg_right (φ.abs_le z |>.trans (by norm_num)) (abs_nonneg _)
    _ = |f z| := one_mul _

theorem slope_le (φ : GaussianQuantileInfluence zα) (a : ℝ) :
    ∫ z, φ.toFun z * z ∂gaussianReal 0 1 ≤
      (1 / 2 : ℝ) * gaussianQuantileResidualIntegral zα a := by
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  have hH := gaussianQuantileNuisance_integrable zα
  have hR := gaussianQuantileResidual_integrable zα a
  have hφz := φ.integrable_mul hz
  have hφH := φ.integrable_mul hH
  have hφaH : Integrable (fun z => φ.toFun z * (a * gaussianQuantileNuisance zα z))
      (gaussianReal 0 1) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hφH.const_mul a
  have hφR : Integrable (fun z => φ.toFun z * gaussianQuantileResidual zα a z)
      (gaussianReal 0 1) := by
    exact φ.integrable_mul hR
  have hzero : ∫ z, φ.toFun z * (a * gaussianQuantileNuisance zα z)
      ∂gaussianReal 0 1 = 0 := by
    calc
      (∫ z, φ.toFun z * (a * gaussianQuantileNuisance zα z)
          ∂gaussianReal 0 1) =
          ∫ z, a * (φ.toFun z * gaussianQuantileNuisance zα z)
            ∂gaussianReal 0 1 := by
              congr 1
              funext z
              ring
      _ = a * ∫ z, φ.toFun z * gaussianQuantileNuisance zα z
            ∂gaussianReal 0 1 := by rw [integral_const_mul]
      _ = 0 := by rw [φ.nuisance_zero, mul_zero]
  have heq : (∫ z, φ.toFun z * z ∂gaussianReal 0 1) =
      ∫ z, φ.toFun z * gaussianQuantileResidual zα a z ∂gaussianReal 0 1 := by
    calc
      _ = (∫ z, φ.toFun z * z ∂gaussianReal 0 1) - 0 := by simp
      _ = (∫ z, φ.toFun z * z ∂gaussianReal 0 1) -
          ∫ z, φ.toFun z * (a * gaussianQuantileNuisance zα z)
            ∂gaussianReal 0 1 := by rw [hzero]
      _ = ∫ z, φ.toFun z * z -
          φ.toFun z * (a * gaussianQuantileNuisance zα z) ∂gaussianReal 0 1 :=
        (integral_sub hφz hφaH).symm
      _ = ∫ z, φ.toFun z * gaussianQuantileResidual zα a z ∂gaussianReal 0 1 := by
        congr 1
        funext z
        unfold gaussianQuantileResidual
        ring
  rw [heq]
  have hright : Integrable (fun z => (1 / 2 : ℝ) *
      |gaussianQuantileResidual zα a z|) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs] using (hR.norm.const_mul (1 / 2 : ℝ))
  calc
    ∫ z, φ.toFun z * gaussianQuantileResidual zα a z ∂gaussianReal 0 1 ≤
        ∫ z, (1 / 2 : ℝ) * |gaussianQuantileResidual zα a z| ∂gaussianReal 0 1 := by
      refine integral_mono hφR hright (fun z => ?_)
      calc
          φ.toFun z * gaussianQuantileResidual zα a z ≤
              |φ.toFun z * gaussianQuantileResidual zα a z| := le_abs_self _
          _ = |φ.toFun z| * |gaussianQuantileResidual zα a z| := abs_mul _ _
          _ ≤ (1 / 2 : ℝ) * |gaussianQuantileResidual zα a z| :=
            mul_le_mul_of_nonneg_right (φ.abs_le z) (abs_nonneg _)
    _ = (1 / 2 : ℝ) * gaussianQuantileResidualIntegral zα a := by
      rw [integral_const_mul]
      rfl

end GaussianQuantileInfluence

def gaussianQuantileSignInfluence (zα a : ℝ)
    (hstationary :
      ∫ z, gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0) :
    GaussianQuantileInfluence zα where
  toFun := fun z => (1 / 2 : ℝ) * Real.sign (gaussianQuantileResidual zα a z)
  measurable_toFun := measurable_const.mul
    (measurable_realSign.comp (by
      unfold gaussianQuantileResidual gaussianQuantileNuisance
      fun_prop))
  abs_le := by
    intro z
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) * |Real.sign (gaussianQuantileResidual zα a z)| ≤
          (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left
          (realSign_abs_le_one (gaussianQuantileResidual zα a z))
          (by norm_num)
      _ = 1 / 2 := by ring
  nuisance_zero := by
    calc
      (∫ z, ((1 / 2 : ℝ) *
          Real.sign (gaussianQuantileResidual zα a z)) *
          gaussianQuantileNuisance zα z ∂gaussianReal 0 1) =
          ∫ z, (1 / 2 : ℝ) *
            (Real.sign (gaussianQuantileResidual zα a z) *
              gaussianQuantileNuisance zα z) ∂gaussianReal 0 1 := by
                congr 1
                funext z
                ring
      _ = (1 / 2 : ℝ) *
          ∫ z, Real.sign (gaussianQuantileResidual zα a z) *
            gaussianQuantileNuisance zα z ∂gaussianReal 0 1 := by
              rw [integral_const_mul]
      _ = 0 := by
        have heq : (∫ z, Real.sign (gaussianQuantileResidual zα a z) *
            gaussianQuantileNuisance zα z ∂gaussianReal 0 1) =
            ∫ z, gaussianQuantileNuisance zα z *
              Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 := by
          congr 1
          funext z
          ring
        rw [heq, hstationary]
        simp

theorem gaussianQuantileSignInfluence_slope
    (zα a : ℝ)
    (hstationary :
      ∫ z, gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0) :
    ∫ z, (gaussianQuantileSignInfluence zα a hstationary).toFun z * z
        ∂gaussianReal 0 1 =
      (1 / 2 : ℝ) * gaussianQuantileResidualIntegral zα a := by
  let φ := gaussianQuantileSignInfluence zα a hstationary
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  have hH := gaussianQuantileNuisance_integrable zα
  have hR := gaussianQuantileResidual_integrable zα a
  have hφz := φ.integrable_mul hz
  have hφH := φ.integrable_mul hH
  have hzero : ∫ z, φ.toFun z * (a * gaussianQuantileNuisance zα z)
      ∂gaussianReal 0 1 = 0 := by
    calc
      (∫ z, φ.toFun z * (a * gaussianQuantileNuisance zα z)
          ∂gaussianReal 0 1) =
          ∫ z, a * (φ.toFun z * gaussianQuantileNuisance zα z)
            ∂gaussianReal 0 1 := by
              congr 1
              funext z
              ring
      _ = a * ∫ z, φ.toFun z * gaussianQuantileNuisance zα z
            ∂gaussianReal 0 1 := by rw [integral_const_mul]
      _ = 0 := by rw [φ.nuisance_zero, mul_zero]
  have heq : (∫ z, φ.toFun z * z ∂gaussianReal 0 1) =
      ∫ z, φ.toFun z * gaussianQuantileResidual zα a z ∂gaussianReal 0 1 := by
    calc
      _ = (∫ z, φ.toFun z * z ∂gaussianReal 0 1) - 0 := by simp
      _ = (∫ z, φ.toFun z * z ∂gaussianReal 0 1) -
          ∫ z, φ.toFun z * (a * gaussianQuantileNuisance zα z)
            ∂gaussianReal 0 1 := by rw [hzero]
      _ = ∫ z, φ.toFun z * z -
          φ.toFun z * (a * gaussianQuantileNuisance zα z) ∂gaussianReal 0 1 :=
        (integral_sub hφz
          (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφH.const_mul a)).symm
      _ = ∫ z, φ.toFun z * gaussianQuantileResidual zα a z ∂gaussianReal 0 1 := by
        congr 1
        funext z
        unfold gaussianQuantileResidual
        ring
  rw [heq]
  calc
    (∫ z, φ.toFun z * gaussianQuantileResidual zα a z ∂gaussianReal 0 1) =
        ∫ z, (1 / 2 : ℝ) *
          |gaussianQuantileResidual zα a z| ∂gaussianReal 0 1 := by
      congr 1
      funext z
      dsimp [φ, gaussianQuantileSignInfluence]
      rw [mul_assoc, realSign_mul_self]
    _ = (1 / 2 : ℝ) * gaussianQuantileResidualIntegral zα a := by
      rw [integral_const_mul]
      rfl

theorem gaussianQuantileD_eq_residualIntegral_of_minimizer
    (zα a : ℝ)
    (hmin : ∀ b : ℝ, gaussianQuantileResidualIntegral zα a ≤
      gaussianQuantileResidualIntegral zα b) :
    gaussianQuantileD zα = gaussianQuantileResidualIntegral zα a := by
  have hne : (Set.range (fun b : ℝ => gaussianQuantileResidualIntegral zα b)).Nonempty :=
    Set.range_nonempty _
  have hbelow : BddBelow (Set.range (fun b : ℝ => gaussianQuantileResidualIntegral zα b)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact integral_nonneg (fun z => abs_nonneg _)
  apply le_antisymm
  · exact csInf_le hbelow ⟨a, rfl⟩
  · apply le_csInf hne
    rintro _ ⟨b, rfl⟩
    exact hmin b

theorem gaussianQuantileD_nonneg (zα : ℝ) : 0 ≤ gaussianQuantileD zα := by
  unfold gaussianQuantileD
  apply Real.sInf_nonneg
  rintro _ ⟨a, rfl⟩
  exact integral_nonneg (fun z => abs_nonneg _)

/-! The variational definition of `gaussianQuantileD` is an actual minimum.

The coercive lower bound below is the direct Gaussian `L¹` argument from the
manuscript: the quadratic nuisance polynomial has positive `L¹` mass, so the
residual cannot remain bounded when its slope diverges.  The finite-root and
dominated-differentiation lemmas above turn any global minimizer into the
stationarity certificate used by the sign statistic. -/

theorem gaussianQuantileNuisance_abs_integral_pos (zα : ℝ) :
    0 < ∫ z, |gaussianQuantileNuisance zα z| ∂gaussianReal 0 1 := by
  letI : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ))
  · unfold gaussianQuantileNuisance
    fun_prop
  · exact (gaussianQuantileNuisance_integrable zα).abs
  · exact fun z => abs_nonneg _
  · simp [gaussianQuantileNuisance]

theorem gaussianQuantileResidualIntegral_lower_bound (zα a : ℝ) :
    |a| * (∫ z, |gaussianQuantileNuisance zα z| ∂gaussianReal 0 1) -
        (∫ z, |z| ∂gaussianReal 0 1) ≤ gaussianQuantileResidualIntegral zα a := by
  have hH := gaussianQuantileNuisance_integrable zα
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  have hHa := hH.abs
  have hza := hz.abs
  have hR := (gaussianQuantileResidual_integrable zα a).abs
  have hscale : Integrable (fun z => |a * gaussianQuantileNuisance zα z|)
      (gaussianReal 0 1) := by
    simpa only [abs_mul] using hHa.const_mul |a|
  have hdiff : Integrable (fun z => |a * gaussianQuantileNuisance zα z| - |z|)
      (gaussianReal 0 1) := hscale.sub hza
  have hpoint : ∀ z : ℝ,
      |a * gaussianQuantileNuisance zα z| - |z| ≤
        |gaussianQuantileResidual zα a z| := by
    intro z
    have hh := abs_sub_abs_le_abs_sub
      (a * gaussianQuantileNuisance zα z) z
    simpa only [gaussianQuantileResidual, abs_sub_comm] using hh
  have hi := integral_mono hdiff hR hpoint
  rw [integral_sub hscale hza] at hi
  have hscale_eq : (∫ z, |a * gaussianQuantileNuisance zα z| ∂gaussianReal 0 1) =
      |a| * ∫ z, |gaussianQuantileNuisance zα z| ∂gaussianReal 0 1 := by
    rw [show (fun z => |a * gaussianQuantileNuisance zα z|) =
        (fun z => |a| * |gaussianQuantileNuisance zα z|) by
          funext z; rw [abs_mul]]
    rw [integral_const_mul]
  rw [hscale_eq] at hi
  exact hi

theorem gaussianQuantileResidualIntegral_continuous (zα : ℝ) :
    Continuous (fun a : ℝ => gaussianQuantileResidualIntegral zα a) := by
  apply continuous_iff_seqContinuous.mpr
  intro u a hu
  change Tendsto (fun n => ∫ z, |gaussianQuantileResidual zα (u n) z|
      ∂gaussianReal 0 1) atTop
    (𝓝 (∫ z, |gaussianQuantileResidual zα a z| ∂gaussianReal 0 1))
  obtain ⟨R, hRpos, hR⟩ :=
    (Metric.isBounded_range_of_tendsto u hu).exists_pos_norm_le
  have hRabs : ∀ n : ℕ, |u n| ≤ R := by
    intro n
    simpa only [Real.norm_eq_abs] using hR (u n) ⟨n, rfl⟩
  have hH := gaussianQuantileNuisance_integrable zα
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  have hbound : Integrable
      (fun z => |z| + R * |gaussianQuantileNuisance zα z|)
      (gaussianReal 0 1) := by
    exact hz.abs.add (hH.abs.const_mul R)
  apply tendsto_integral_of_dominated_convergence
    (fun z : ℝ => |z| + R * |gaussianQuantileNuisance zα z|)
  · intro n
    exact (gaussianQuantileResidual_integrable zα (u n)).abs.aestronglyMeasurable
  · exact hbound
  · intro n
    filter_upwards [] with z
    simp only [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    calc
      |gaussianQuantileResidual zα (u n) z| ≤
          |z| + |u n * gaussianQuantileNuisance zα z| := by
            unfold gaussianQuantileResidual
            exact abs_sub _ _
      _ = |z| + |u n| * |gaussianQuantileNuisance zα z| := by
            rw [abs_mul]
      _ ≤ |z| + R * |gaussianQuantileNuisance zα z| := by
            gcongr
            exact hRabs n
  · filter_upwards [] with z
    have hmul := hu.mul_const (gaussianQuantileNuisance zα z)
    have hres : Tendsto (fun n => gaussianQuantileResidual zα (u n) z)
        atTop (𝓝 (gaussianQuantileResidual zα a z)) := by
      unfold gaussianQuantileResidual
      simpa using (tendsto_const_nhds.sub hmul)
    simpa only [Real.norm_eq_abs] using hres.abs

theorem gaussianQuantileResidualIntegral_pos (zα a : ℝ) :
    0 < gaussianQuantileResidualIntegral zα a := by
  letI : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  by_cases ha : a = 0
  · apply integral_pos_of_integrable_nonneg_nonzero (x := (1 : ℝ))
    · unfold gaussianQuantileResidual gaussianQuantileNuisance
      fun_prop
    · exact (gaussianQuantileResidual_integrable zα a).abs
    · exact fun z => abs_nonneg _
    · simp [ha, gaussianQuantileResidual]
  · apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ))
    · unfold gaussianQuantileResidual gaussianQuantileNuisance
      fun_prop
    · exact (gaussianQuantileResidual_integrable zα a).abs
    · exact fun z => abs_nonneg _
    · simp [gaussianQuantileResidual, gaussianQuantileNuisance, ha]

theorem exists_gaussianQuantileResidualIntegral_minimizer (zα : ℝ) :
    ∃ a : ℝ, (∀ b : ℝ,
      gaussianQuantileResidualIntegral zα a ≤ gaussianQuantileResidualIntegral zα b) ∧
      0 < gaussianQuantileResidualIntegral zα a := by
  let A : ℝ := ∫ z, |gaussianQuantileNuisance zα z| ∂gaussianReal 0 1
  let B : ℝ := ∫ z : ℝ, |z| ∂gaussianReal 0 1
  have hA : 0 < A := by
    dsimp [A]
    exact gaussianQuantileNuisance_abs_integral_pos zα
  have hB : 0 ≤ B := by
    dsimp [B]
    exact integral_nonneg (fun z => abs_nonneg _)
  have hR : 0 < (2 * B + 1) / A := by positivity
  let R : ℝ := (2 * B + 1) / A
  have hzero_mem : (0 : ℝ) ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_self]
    exact hR.le
  have h0 : gaussianQuantileResidualIntegral zα 0 = B := by
    dsimp [B, gaussianQuantileResidualIntegral]
    congr 1
    funext z
    simp [gaussianQuantileResidual]
  have hcomp : ∀ b : ℝ, R ≤ |b| →
      B + 1 ≤ gaussianQuantileResidualIntegral zα b := by
    intro b hb
    have hlow := gaussianQuantileResidualIntegral_lower_bound zα b
    have hmul : R * A ≤ |b| * A := mul_le_mul_of_nonneg_right hb hA.le
    have hRA : R * A = 2 * B + 1 := by
      dsimp [R]
      field_simp
    rw [hRA] at hmul
    linarith
  obtain ⟨a, ha, hmin⟩ :=
    (isCompact_closedBall (0 : ℝ) R).exists_isMinOn
      ⟨0, hzero_mem⟩
      (gaussianQuantileResidualIntegral_continuous zα).continuousOn
  have hmin' : ∀ b ∈ Metric.closedBall (0 : ℝ) R,
      gaussianQuantileResidualIntegral zα a ≤ gaussianQuantileResidualIntegral zα b :=
    isMinOn_iff.mp hmin
  refine ⟨a, ?_, gaussianQuantileResidualIntegral_pos zα a⟩
  intro b
  by_cases hb : b ∈ Metric.closedBall (0 : ℝ) R
  · exact hmin' b hb
  · have hb' : R ≤ |b| := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      exact le_of_not_ge hb
    calc
      gaussianQuantileResidualIntegral zα a ≤ B := by
        calc
          gaussianQuantileResidualIntegral zα a ≤
              gaussianQuantileResidualIntegral zα 0 := hmin' 0 hzero_mem
          _ = B := h0
      _ ≤ B + 1 := by linarith
      _ ≤ gaussianQuantileResidualIntegral zα b := hcomp b hb'

theorem gaussianQuantileD_pos (zα : ℝ) : 0 < gaussianQuantileD zα := by
  obtain ⟨a, hmin, hI⟩ := exists_gaussianQuantileResidualIntegral_minimizer zα
  rw [gaussianQuantileD_eq_residualIntegral_of_minimizer zα a hmin]
  exact hI

theorem gaussianQuantile_optimal_slope
    (zα a : ℝ)
    (hmin : ∀ b : ℝ, gaussianQuantileResidualIntegral zα a ≤
      gaussianQuantileResidualIntegral zα b)
    (hstationary :
      ∫ z, gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0) :
    ∀ φ : GaussianQuantileInfluence zα,
      (∫ z, φ.toFun z * z ∂gaussianReal 0 1) ≤
        (1 / 2 : ℝ) * gaussianQuantileD zα ∧
      (∫ z, (gaussianQuantileSignInfluence zα a hstationary).toFun z * z
        ∂gaussianReal 0 1) = (1 / 2 : ℝ) * gaussianQuantileD zα := by
  intro φ
  have hd := gaussianQuantileD_eq_residualIntegral_of_minimizer zα a hmin
  exact ⟨by simpa [hd] using φ.slope_le a,
    by simpa [hd] using gaussianQuantileSignInfluence_slope zα a hstationary⟩

def gaussianQuantilePrivacyConstant (σ₀ zα : ℝ) : ℝ :=
  2 * σ₀ ^ 2 / (gaussianQuantileD zα) ^ 2

theorem gaussianQuantilePrivacyConstant_eq_main_formula (σ₀ zα d : ℝ)
    (hd : d = gaussianQuantileD zα) :
    gaussianQuantilePrivacyConstant σ₀ zα = 2 * σ₀ ^ 2 / d ^ 2 := by
  simp [gaussianQuantilePrivacyConstant, hd]

/-! The residual direction is the affine normal used in the manuscript's
unknown-scale calculation.  Its pairing with the target gradient is one. -/

def gaussianQuantileResidualDirection (zα a : ℝ) : E 2 :=
  (1 + a * zα) • EuclideanSpace.basisFun (Fin 2) ℝ 0 -
    a • EuclideanSpace.basisFun (Fin 2) ℝ 1

theorem gaussianQuantileResidualDirection_apply (zα a : ℝ) (i : Fin 2) :
    gaussianQuantileResidualDirection zα a i =
      if i = 0 then 1 + a * zα else -a := by
  fin_cases i <;>
    simp [gaussianQuantileResidualDirection, EuclideanSpace.basisFun_apply]

theorem gaussianQuantileResidualDirection_inner_gradient (zα a : ℝ) :
    ⟪gaussianQuantileResidualDirection zα a,
      gaussianQuantileGradient zα⟫ = 1 := by
  rw [real_inner_comm, ← gaussianQuantileTargetDerivative_apply]
  simp [gaussianQuantileResidualDirection, gaussianQuantileTargetDerivative,
    EuclideanSpace.basisFun_apply]
  ring

theorem gaussianLocationScaleScore_inner_residualDirection
    {μ σ : ℝ} {zα a : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ⟪(gaussianLocationScaleScore μ σ hσ).toFun x,
      gaussianQuantileResidualDirection zα a⟫ =
      σ⁻¹ * gaussianQuantileResidual zα a
        (gaussianLocationScaleStandardize μ σ x) := by
  have hs := gaussianLocationScaleScore_coordinates (μ := μ) (σ := σ) hσ x
  rw [gaussianQuantileResidualDirection]
  simp only [inner_sub_right, inner_smul_right, real_inner_comm,
    EuclideanSpace.inner_single_right, gaussianQuantileGradient,
    EuclideanSpace.basisFun_apply, Pi.single_apply, if_true, if_false]
  rw [hs.1, hs.2]
  unfold gaussianQuantileResidual gaussianQuantileNuisance
  have hσ0 : σ ≠ 0 := hσ.ne'
  dsimp [gaussianLocationScaleStandardize]
  simp only [starRingEnd_apply, star_trivial] at ⊢
  field_simp [hσ0]
  ring

theorem gaussianLocationScale_directionalMoment_residual
    {μ σ : ℝ} {zα a : ℝ} (hσ : 0 < σ) :
    directionalMoment (gaussianLocationScaleScore μ σ hσ)
        (gaussianQuantileResidualDirection zα a) =
      σ⁻¹ * gaussianQuantileResidualIntegral zα a := by
  unfold directionalMoment gaussianQuantileResidualIntegral
  have hR := gaussianQuantileResidual_integrable zα a
  have hcomp := (gaussianLocationScaleStandardize_hasLaw μ σ hσ).integral_comp
    (f := fun z : ℝ => |gaussianQuantileResidual zα a z|)
    hR.norm.aestronglyMeasurable
  have hpoint : ∀ x : ℝ,
      |⟪(gaussianLocationScaleScore μ σ hσ).toFun x,
          gaussianQuantileResidualDirection zα a⟫| =
        σ⁻¹ * |gaussianQuantileResidual zα a
          (gaussianLocationScaleStandardize μ σ x)| := by
    intro x
    rw [gaussianLocationScaleScore_inner_residualDirection hσ x,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hσ.le)]
  calc
    (∫ x, |⟪(gaussianLocationScaleScore μ σ hσ).toFun x,
        gaussianQuantileResidualDirection zα a⟫| ∂gaussianLocationScaleLaw μ σ) =
        ∫ x, σ⁻¹ * |gaussianQuantileResidual zα a
          (gaussianLocationScaleStandardize μ σ x)|
            ∂gaussianLocationScaleLaw μ σ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = σ⁻¹ * ∫ x, |gaussianQuantileResidual zα a
          (gaussianLocationScaleStandardize μ σ x)|
            ∂gaussianLocationScaleLaw μ σ := by
      rw [integral_const_mul]
    _ = σ⁻¹ * ∫ z, |gaussianQuantileResidual zα a z| ∂gaussianReal 0 1 := by
      congr 1

def gaussianQuantileResidualSignStatistic
    (μ σ zα a : ℝ) : UnitDiameterStatistic ℝ ℝ where
  toFun := fun x => (1 / 2 : ℝ) * Real.sign
    (gaussianQuantileResidual zα a
      (gaussianLocationScaleStandardize μ σ x))
  measurable_toFun := measurable_const.mul
    (measurable_realSign.comp (by
      unfold gaussianQuantileResidual gaussianQuantileNuisance
        gaussianLocationScaleStandardize
      fun_prop))
  diameter_le := by
    intro x y
    change ‖(1 / 2 : ℝ) * Real.sign
        (gaussianQuantileResidual zα a
          (gaussianLocationScaleStandardize μ σ x)) -
      (1 / 2 : ℝ) * Real.sign
        (gaussianQuantileResidual zα a
          (gaussianLocationScaleStandardize μ σ y))‖ ≤ 1
    rw [Real.norm_eq_abs]
    calc
      |(1 / 2 : ℝ) * Real.sign
          (gaussianQuantileResidual zα a
            (gaussianLocationScaleStandardize μ σ x)) -
        (1 / 2 : ℝ) * Real.sign
          (gaussianQuantileResidual zα a
            (gaussianLocationScaleStandardize μ σ y))| ≤
          |(1 / 2 : ℝ) * Real.sign
            (gaussianQuantileResidual zα a
              (gaussianLocationScaleStandardize μ σ x))| +
          |(1 / 2 : ℝ) * Real.sign
            (gaussianQuantileResidual zα a
              (gaussianLocationScaleStandardize μ σ y))| := abs_sub _ _
      _ = (1 / 2 : ℝ) * |Real.sign
          (gaussianQuantileResidual zα a
            (gaussianLocationScaleStandardize μ σ x))| +
          (1 / 2 : ℝ) * |Real.sign
            (gaussianQuantileResidual zα a
              (gaussianLocationScaleStandardize μ σ y))| := by
        rw [abs_mul, abs_mul]
        norm_num
      _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by
        gcongr
        · exact realSign_abs_le_one _
        · exact realSign_abs_le_one _
      _ = 1 := by ring

theorem gaussianQuantileResidualSign_scoreOperator_apply
    {μ σ zα a : ℝ} (hσ : 0 < σ)
    (hstationary :
      (∫ z, gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1) = 0)
    (h : E 2) :
    scoreOperator (gaussianLocationScaleScore μ σ hσ)
        (gaussianQuantileResidualSignStatistic μ σ zα a).toFun
        ((gaussianQuantileResidualSignStatistic μ σ zα a).memLp
          (gaussianLocationScaleLaw μ σ) 2) h =
      σ⁻¹ * (gaussianQuantileResidualIntegral zα a / 2) *
        ⟪gaussianQuantileGradient zα, h⟫ := by
  let φ := gaussianQuantileSignInfluence zα a hstationary
  have hstd := gaussianLocationScaleStandardize_hasLaw μ σ hσ
  have hmp := hstd.measurePreserving
    (gaussianLocationScaleStandardize_measurable μ σ)
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  have hH := gaussianQuantileNuisance_integrable zα
  have hφz : Integrable (fun z => z * φ.toFun z) (gaussianReal 0 1) := by
    simpa [mul_comm] using φ.integrable_mul hz
  have hφH : Integrable (fun z => gaussianQuantileNuisance zα z * φ.toFun z)
      (gaussianReal 0 1) := by
    simpa [mul_comm] using φ.integrable_mul hH
  have hZlaw : Integrable (fun x =>
      gaussianLocationScaleStandardize μ σ x *
        φ.toFun (gaussianLocationScaleStandardize μ σ x))
      (gaussianLocationScaleLaw μ σ) := by
    simpa only [Function.comp_def] using hmp.integrable_comp_of_integrable hφz
  have hHlaw : Integrable (fun x =>
      gaussianQuantileNuisance zα (gaussianLocationScaleStandardize μ σ x) *
        φ.toFun (gaussianLocationScaleStandardize μ σ x))
      (gaussianLocationScaleLaw μ σ) := by
    simpa only [Function.comp_def] using hmp.integrable_comp_of_integrable hφH
  have hZeq : (∫ x, gaussianLocationScaleStandardize μ σ x *
      φ.toFun (gaussianLocationScaleStandardize μ σ x)
        ∂gaussianLocationScaleLaw μ σ) =
      ∫ z, z * φ.toFun z ∂gaussianReal 0 1 := by
    have hh := hstd.integral_comp
      (f := fun z : ℝ => z * φ.toFun z) hφz.aestronglyMeasurable
    simpa only [Function.comp_def] using hh
  have hHeq : (∫ x, gaussianQuantileNuisance zα
      (gaussianLocationScaleStandardize μ σ x) *
        φ.toFun (gaussianLocationScaleStandardize μ σ x)
          ∂gaussianLocationScaleLaw μ σ) =
      ∫ z, gaussianQuantileNuisance zα z * φ.toFun z ∂gaussianReal 0 1 := by
    have hh := hstd.integral_comp
      (f := fun z : ℝ => gaussianQuantileNuisance zα z * φ.toFun z)
      hφH.aestronglyMeasurable
    simpa only [Function.comp_def] using hh
  have hzφ : (∫ z, z * φ.toFun z ∂gaussianReal 0 1) =
      (1 / 2 : ℝ) * gaussianQuantileResidualIntegral zα a := by
    simpa only [φ, mul_comm] using
      gaussianQuantileSignInfluence_slope zα a hstationary
  have hHφ : (∫ z, gaussianQuantileNuisance zα z * φ.toFun z
      ∂gaussianReal 0 1) = 0 := by
    simpa only [φ, mul_comm] using
      (gaussianQuantileSignInfluence zα a hstationary).nuisance_zero
  have hinner (x : ℝ) :
      ⟪(gaussianLocationScaleScore μ σ hσ).toFun x, h⟫ =
        σ⁻¹ * (gaussianLocationScaleStandardize μ σ x * h 0 +
          (gaussianLocationScaleStandardize μ σ x ^ 2 - 1) * h 1) := by
    change ⟪∑ i : Fin 2, gaussianLocationScaleCoordinate μ σ i x •
        EuclideanSpace.basisFun (Fin 2) ℝ i, h⟫ = _
    simp only [Fin.sum_univ_two, inner_add_left, real_inner_smul_left,
      gaussianLocationScaleCoordinate, if_pos rfl,
      if_neg (by norm_num : (1 : Fin 2) ≠ 0), EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, Pi.single_apply, if_true, if_false]
    dsimp [gaussianLocationScaleStandardize]
    field_simp [hσ.ne']
    simp only [starRingEnd_apply, star_trivial]
    ring
  rw [scoreOperator_apply]
  change (∫ x, ⟪(gaussianLocationScaleScore μ σ hσ).toFun x, h⟫ *
      ((1 / 2 : ℝ) * Real.sign
        (gaussianQuantileResidual zα a
          (gaussianLocationScaleStandardize μ σ x)))
        ∂gaussianLocationScaleLaw μ σ) = _
  calc
    _ = ∫ x, σ⁻¹ * ((gaussianLocationScaleStandardize μ σ x *
          φ.toFun (gaussianLocationScaleStandardize μ σ x)) *
          (h 0 + zα * h 1) +
        (gaussianQuantileNuisance zα
          (gaussianLocationScaleStandardize μ σ x) *
          φ.toFun (gaussianLocationScaleStandardize μ σ x)) * h 1)
          ∂gaussianLocationScaleLaw μ σ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hinner]
      dsimp [φ, gaussianQuantileSignInfluence]
      unfold gaussianQuantileResidual gaussianQuantileNuisance
      ring
    _ = σ⁻¹ * ((∫ x, gaussianLocationScaleStandardize μ σ x *
          φ.toFun (gaussianLocationScaleStandardize μ σ x)
            ∂gaussianLocationScaleLaw μ σ) * (h 0 + zα * h 1) +
        (∫ x, gaussianQuantileNuisance zα
          (gaussianLocationScaleStandardize μ σ x) *
          φ.toFun (gaussianLocationScaleStandardize μ σ x)
            ∂gaussianLocationScaleLaw μ σ) * h 1) := by
      rw [integral_const_mul]
      congr 1
      rw [integral_add (hZlaw.mul_const (h 0 + zα * h 1))
        (hHlaw.mul_const (h 1)), integral_mul_const, integral_mul_const]
    _ = σ⁻¹ * ((∫ z, z * φ.toFun z ∂gaussianReal 0 1) * (h 0 + zα * h 1) +
        (∫ z, gaussianQuantileNuisance zα z * φ.toFun z
          ∂gaussianReal 0 1) * h 1) := by rw [hZeq, hHeq]
    _ = σ⁻¹ * (gaussianQuantileResidualIntegral zα a / 2) *
        ⟪gaussianQuantileGradient zα, h⟫ := by
      have hg : ⟪gaussianQuantileGradient zα, h⟫ = h 0 + zα * h 1 := by
        calc
          ⟪gaussianQuantileGradient zα, h⟫ =
              gaussianQuantileTargetDerivative zα h :=
            (gaussianQuantileTargetDerivative_apply zα h).symm
          _ = h 0 + zα * h 1 := rfl
      rw [hzφ, hHφ, zero_mul, add_zero, hg]
      ring

/-! ### The target-space lift and the actual-risk interface

The scalar target is represented in `E 1`, as required by the finite-sample
risk API.  This makes the rank deficiency of the quantile target explicit:
the pullback of the one-dimensional identity loss is the rank-one quadratic
form generated by `gα = (1,zα)`. -/

def gaussianQuantileTargetVector (zα : ℝ) (θ : E 2) : E 1 :=
  gaussianQuantileTarget zα θ • EuclideanSpace.basisFun (Fin 1) ℝ 0

def gaussianQuantileTargetLinearMap (zα : ℝ) : E 2 →L[ℝ] E 1 :=
  (gaussianQuantileTargetDerivative zα).smulRight
    (EuclideanSpace.basisFun (Fin 1) ℝ 0)

theorem gaussianQuantileTargetVector_apply (zα : ℝ) (θ : E 2) :
    gaussianQuantileTargetVector zα θ 0 = gaussianQuantileTarget zα θ := by
  simp [gaussianQuantileTargetVector, EuclideanSpace.basisFun_apply]

theorem gaussianQuantileTargetLinearMap_apply (zα : ℝ) (h : E 2) :
    gaussianQuantileTargetLinearMap zα h =
      gaussianQuantileTargetDerivative zα h •
        EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  rfl

theorem gaussianQuantileTargetVector_hasFDerivAt (zα : ℝ) (θ : E 2) :
    HasFDerivAt (gaussianQuantileTargetVector zα)
      (gaussianQuantileTargetLinearMap zα) θ := by
  exact (gaussianQuantileTarget_hasFDerivAt zα θ).smul_const
    (EuclideanSpace.basisFun (Fin 1) ℝ 0)

def gaussianQuantilePullbackMatrix (zα : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (gaussianQuantileGradient zα i) * (gaussianQuantileGradient zα j)

theorem gaussianQuantilePullbackWeight_quadratic (zα : ℝ) (h : E 2) :
    ⟪h, pullbackWeight (gaussianQuantileTargetLinearMap zα)
        (ContinuousLinearMap.id ℝ (E 1)) h⟫ =
      ⟪gaussianQuantileGradient zα, h⟫ ^ 2 := by
  rw [pullbackWeight_quadratic]
  simp only [ContinuousLinearMap.id_apply]
  rw [gaussianQuantileTargetLinearMap_apply]
  simp only [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs]
  have hb : ‖EuclideanSpace.basisFun (Fin 1) ℝ 0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp [EuclideanSpace.basisFun_apply]
  rw [mul_pow, hb, mul_one, sq_abs]
  rw [gaussianQuantileTargetDerivative_apply]

theorem gaussianQuantilePullbackWeight_apply (zα : ℝ) (h : E 2) :
    pullbackWeight (gaussianQuantileTargetLinearMap zα)
        (ContinuousLinearMap.id ℝ (E 1)) h =
      ⟪gaussianQuantileGradient zα, h⟫ • gaussianQuantileGradient zα := by
  apply ext_inner_right ℝ
  intro k
  change ⟪(gaussianQuantileTargetLinearMap zα).adjoint
      ((ContinuousLinearMap.id ℝ (E 1))
        (gaussianQuantileTargetLinearMap zα h)), k⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearMap.id_apply,
    gaussianQuantileTargetLinearMap_apply,
    gaussianQuantileTargetDerivative_apply, gaussianQuantileGradient,
    EuclideanSpace.basisFun_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, EuclideanSpace.inner_basisFun_real,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    Pi.single_apply, if_true, if_false, real_inner_comm,
    starRingEnd_apply, star_trivial]
  simp
  ring

theorem gaussianQuantilePullbackWeight_gradient (zα : ℝ) :
    pullbackWeight (gaussianQuantileTargetLinearMap zα)
        (ContinuousLinearMap.id ℝ (E 1)) (gaussianQuantileGradient zα) =
      (1 + zα ^ 2) • gaussianQuantileGradient zα := by
  have hg : ⟪gaussianQuantileGradient zα, gaussianQuantileGradient zα⟫ =
      1 + zα ^ 2 := by
    rw [gaussianQuantileGradient]
    simp only [EuclideanSpace.basisFun_apply, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      Pi.single_apply, if_true, if_false, real_inner_comm,
      starRingEnd_apply, star_trivial]
    norm_num
    ring
  rw [gaussianQuantilePullbackWeight_apply, hg]

theorem gaussianQuantileResidualSign_gram_eq_pullback
    {μ σ zα a : ℝ} (hσ : 0 < σ)
    (hstationary :
      ∫ z, gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0) :
    gram (scoreOperator (gaussianLocationScaleScore μ σ hσ)
      (gaussianQuantileResidualSignStatistic μ σ zα a).toFun
      ((gaussianQuantileResidualSignStatistic μ σ zα a).memLp
        (gaussianLocationScaleLaw μ σ) 2)) =
      (σ⁻¹ * (gaussianQuantileResidualIntegral zα a / 2)) ^ 2 •
        pullbackWeight (gaussianQuantileTargetLinearMap zα)
          (ContinuousLinearMap.id ℝ (E 1)) := by
  let A := scoreOperator (gaussianLocationScaleScore μ σ hσ)
    (gaussianQuantileResidualSignStatistic μ σ zα a).toFun
    ((gaussianQuantileResidualSignStatistic μ σ zα a).memLp
      (gaussianLocationScaleLaw μ σ) 2)
  let B := pullbackWeight (gaussianQuantileTargetLinearMap zα)
    (ContinuousLinearMap.id ℝ (E 1))
  apply selfAdjoint_eq_of_quadratic_eq (gram_selfAdjoint A) ?_ ?_
  · simp [B, pullbackWeight, ContinuousLinearMap.adjoint_comp]
  · intro h
    rw [gram_inner, gaussianQuantileResidualSign_scoreOperator_apply hσ
      hstationary h, real_inner_self_eq_norm_sq]
    rw [ContinuousLinearMap.smul_apply, inner_smul_right,
      gaussianQuantilePullbackWeight_quadratic]
    rw [Real.norm_eq_abs, sq_abs]
    ring

theorem gaussianQuantilePullbackWeight_operatorMatrix (zα : ℝ) :
    operatorMatrix 2 (pullbackWeight (gaussianQuantileTargetLinearMap zα)
      (ContinuousLinearMap.id ℝ (E 1))) = gaussianQuantilePullbackMatrix zα := by
  ext i j
  rw [operatorMatrix_apply]
  change ⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i,
      (pullbackWeight (gaussianQuantileTargetLinearMap zα)
        (ContinuousLinearMap.id ℝ (E 1)))
        ((EuclideanSpace.basisFun (Fin 2) ℝ) j)⟫ =
      (gaussianQuantileGradient zα i) * (gaussianQuantileGradient zα j)
  change ⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i,
      (gaussianQuantileTargetLinearMap zα).adjoint
        ((ContinuousLinearMap.id ℝ (E 1))
          (gaussianQuantileTargetLinearMap zα
            ((EuclideanSpace.basisFun (Fin 2) ℝ) j)))⟫ = _
  rw [(gaussianQuantileTargetLinearMap zα).adjoint_inner_right]
  simp only [ContinuousLinearMap.id_apply, gaussianQuantileTargetLinearMap_apply,
    inner_smul_left, inner_smul_right]
  rw [gaussianQuantileTargetDerivative_apply, gaussianQuantileTargetDerivative_apply]
  simp [gaussianQuantileGradient, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    gaussianQuantilePullbackMatrix]
  ring

theorem gaussianQuantileResidualSign_gram_matrix_eq_pullback
    {μ σ zα a : ℝ} (hσ : 0 < σ)
    (hstationary :
      ∫ z, gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0) :
    operatorMatrix 2 (gram (scoreOperator (gaussianLocationScaleScore μ σ hσ)
      (gaussianQuantileResidualSignStatistic μ σ zα a).toFun
      ((gaussianQuantileResidualSignStatistic μ σ zα a).memLp
        (gaussianLocationScaleLaw μ σ) 2))) =
      (σ⁻¹ * (gaussianQuantileResidualIntegral zα a / 2)) ^ 2 •
        gaussianQuantilePullbackMatrix zα := by
  rw [gaussianQuantileResidualSign_gram_eq_pullback hσ hstationary,
    map_smul, gaussianQuantilePullbackWeight_operatorMatrix]

theorem gaussianQuantilePullbackMatrix_rank_one (zα : ℝ) :
    gaussianQuantilePullbackMatrix zα =
      fun i j => gaussianQuantileGradient zα i * gaussianQuantileGradient zα j := rfl

theorem gaussianQuantilePullbackWeight_rank_one (zα : ℝ) :
    operatorMatrix 2 (pullbackWeight (gaussianQuantileTargetLinearMap zα)
      (ContinuousLinearMap.id ℝ (E 1))) =
      fun i j => gaussianQuantileGradient zα i * gaussianQuantileGradient zα j := by
  rw [gaussianQuantilePullbackWeight_operatorMatrix,
    gaussianQuantilePullbackMatrix_rank_one]

theorem gaussianQuantilePullbackWeight_positiveSemidefinite (zα : ℝ) :
    PositiveSemidefinite (pullbackWeight (gaussianQuantileTargetLinearMap zα)
      (ContinuousLinearMap.id ℝ (E 1))) := by
  apply pullbackWeight_positiveSemidefinite
  rw [← operatorMatrix_posSemidef_iff]
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
  rw [hid]
  exact Matrix.PosSemidef.one

/-! The following two identities are the matrix part of the rank-one
calculation.  They are kept next to the application so that the later
constant computation does not silently replace the singular loss by an
ordinary inverse. -/

theorem gaussianQuantilePullbackMatrix_vecMulVec (zα : ℝ) :
    gaussianQuantilePullbackMatrix zα =
      Matrix.vecMulVec (gaussianQuantileGradient zα) (gaussianQuantileGradient zα) := by
  ext i j
  rfl

theorem gaussianQuantilePullbackMatrix_mulVec (zα : ℝ) (x : Fin 2 → ℝ) :
    gaussianQuantilePullbackMatrix zα *ᵥ x =
      (gaussianQuantileGradient zα ⬝ᵥ x) • gaussianQuantileGradient zα := by
  rw [gaussianQuantilePullbackMatrix_vecMulVec]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct,
      gaussianQuantileGradient, EuclideanSpace.basisFun_apply]
  <;> ring

theorem gaussianQuantilePullbackMatrix_trace_mul (zα : ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (gaussianQuantilePullbackMatrix zα * K) =
      gaussianQuantileGradient zα ⬝ᵥ (K *ᵥ gaussianQuantileGradient zα) := by
  rw [gaussianQuantilePullbackMatrix_vecMulVec, Matrix.trace_mul_comm,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem gaussianQuantilePullbackMatrix_posSemidefinite (zα : ℝ) :
    (gaussianQuantilePullbackMatrix zα).PosSemidef := by
  rw [← gaussianQuantilePullbackWeight_operatorMatrix zα]
  exact (operatorMatrix_posSemidef_iff _).mpr
    (gaussianQuantilePullbackWeight_positiveSemidefinite zα)

theorem gaussianQuantile_extendedInverseLoss_eq_rangeInverse_quadratic
    (zα : ℝ) {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J.PosSemidef)
    (hfinite : extendedInverseLoss (gaussianQuantilePullbackMatrix zα) J ≠ ⊤) :
    extendedInverseLoss (gaussianQuantilePullbackMatrix zα) J =
      ENNReal.ofReal (gaussianQuantileGradient zα ⬝ᵥ
        (rangeInverse hJ.isHermitian *ᵥ gaussianQuantileGradient zα)) := by
  have hker := (extendedInverseLoss_ne_top_iff_kernel
    (gaussianQuantilePullbackMatrix_posSemidefinite zα) hJ).mp hfinite
  rw [extendedInverseLoss_eq_trace_rangeInverse
    (gaussianQuantilePullbackMatrix_posSemidefinite zα) hJ hker,
    gaussianQuantilePullbackMatrix_trace_mul]

theorem gaussianQuantile_gradient_mem_range_of_finite
    (zα : ℝ) {K : E 2 →L[ℝ] E 2} (hK : PositiveSemidefinite K)
    (hfinite : extendedInverseLoss (gaussianQuantilePullbackMatrix zα)
      (operatorMatrix 2 K) ≠ ⊤) :
    ∃ v : E 2, K v = gaussianQuantileGradient zα := by
  have hJ : (operatorMatrix 2 K).PosSemidef :=
    (operatorMatrix_posSemidef_iff K).mpr hK
  have hker := (extendedInverseLoss_ne_top_iff_kernel
    (gaussianQuantilePullbackMatrix_posSemidefinite zα) hJ).mp hfinite
  have horth : gaussianQuantileGradient zα ∈ K.toLinearMap.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    have hxJ : (operatorMatrix 2 K) *ᵥ x = 0 := by
      rw [operatorMatrix_mulVec]
      simpa using hx
    have hxW := hker x hxJ
    have hxscalar : gaussianQuantileGradient zα ⬝ᵥ x = 0 := by
      have hx0 := congrFun hxW (0 : Fin 2)
      rw [gaussianQuantilePullbackMatrix_mulVec] at hx0
      simpa [gaussianQuantileGradient, EuclideanSpace.basisFun_apply] using hx0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa using hxscalar
  have hself : K.toLinearMap.adjoint = K.toLinearMap := by
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    exact congrArg ContinuousLinearMap.toLinearMap hK.1
  have hrange : K.toLinearMap.kerᗮ = K.toLinearMap.range := by
    rw [LinearMap.orthogonal_ker, hself]
  rw [hrange] at horth
  exact horth

theorem gaussianQuantile_extendedInverseLoss_eq_of_normal
    (zα : ℝ) {K : E 2 →L[ℝ] E 2} (hK : PositiveSemidefinite K)
    {v : E 2} (hv : K v = gaussianQuantileGradient zα) :
    extendedInverseLoss (gaussianQuantilePullbackMatrix zα)
      (operatorMatrix 2 K) =
      ENNReal.ofReal ⟪v, gaussianQuantileGradient zα⟫ := by
  have hJ : (operatorMatrix 2 K).PosSemidef :=
    (operatorMatrix_posSemidef_iff K).mpr hK
  have hker : ∀ x : Fin 2 → ℝ,
      (operatorMatrix 2 K) *ᵥ x = 0 →
        gaussianQuantilePullbackMatrix zα *ᵥ x = 0 := by
    intro x hx
    let x' : E 2 := WithLp.toLp 2 x
    have hx' : (operatorMatrix 2 K) *ᵥ WithLp.ofLp x' = 0 := by
      simpa [x'] using hx
    have hxK : K x' = 0 := by
      rw [operatorMatrix_mulVec] at hx'
      simpa using hx'
    have hin : ⟪gaussianQuantileGradient zα, x'⟫ =
        ⟪v, K x'⟫ := by
      calc
        ⟪gaussianQuantileGradient zα, x'⟫ = ⟪K v, x'⟫ := by rw [hv]
        _ = ⟪v, K.adjoint x'⟫ := by
          exact (K.adjoint_inner_right v x').symm
        _ = ⟪v, K x'⟫ := by rw [hK.1]
    have hdot : gaussianQuantileGradient zα ⬝ᵥ x = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hin
      simpa [x', dotProduct_comm, hxK] using hin
    rw [gaussianQuantilePullbackMatrix_mulVec, hdot, zero_smul]
  have hfinite := (extendedInverseLoss_ne_top_iff_kernel
    (gaussianQuantilePullbackMatrix_posSemidefinite zα) hJ).mpr hker
  rw [gaussianQuantile_extendedInverseLoss_eq_rangeInverse_quadratic
    zα hJ hfinite]
  have htrace : gaussianQuantileGradient zα ⬝ᵥ
      (rangeInverse hJ.isHermitian *ᵥ gaussianQuantileGradient zα) =
      ⟪gaussianQuantileGradient zα,
        operatorRangeInverse hK (gaussianQuantileGradient zα)⟫ := by
    rw [← operatorRangeInverse_matrix hK]
    have hquad := operatorMatrix_quadratic
      (operatorRangeInverse hK) (gaussianQuantileGradient zα)
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using hquad
  rw [htrace, real_inner_comm,
    operatorRangeInverse_inner_of_solve hK hv]

theorem gaussianQuantile_extendedInverseLoss_eq_rank_one
    (zα c : ℝ) (hc : 0 < c) :
    extendedInverseLoss (gaussianQuantilePullbackMatrix zα)
      (operatorMatrix 2 (c ^ 2 •
        pullbackWeight (gaussianQuantileTargetLinearMap zα)
          (ContinuousLinearMap.id ℝ (E 1)))) =
      ENNReal.ofReal (c⁻¹ ^ 2) := by
  let B := pullbackWeight (gaussianQuantileTargetLinearMap zα)
    (ContinuousLinearMap.id ℝ (E 1))
  let g := gaussianQuantileGradient zα
  let n : ℝ := 1 + zα ^ 2
  have hn : 0 < n := by
    dsimp [n]
    nlinarith [sq_nonneg zα]
  have hcn : 0 < c ^ 2 * n := mul_pos (sq_pos_of_pos hc) hn
  have hden : c ^ 2 + c ^ 2 * zα ^ 2 ≠ 0 := by positivity
  have hB : PositiveSemidefinite B := by
    apply pullbackWeight_positiveSemidefinite
    rw [← operatorMatrix_posSemidef_iff]
    have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
    rw [hid]
    exact Matrix.PosSemidef.one
  have hK : PositiveSemidefinite (c ^ 2 • B) := by
    refine ⟨?_, ?_⟩
    · simp [hB.1]
    · intro h
      rw [ContinuousLinearMap.smul_apply, inner_smul_right]
      exact mul_nonneg (sq_nonneg c) (hB.2 h)
  let v : E 2 := (c ^ 2 * n)⁻¹ • g
  have hv : (c ^ 2 • B) v = g := by
    dsimp [v, g, B, n]
    rw [ContinuousLinearMap.smul_apply, map_smul,
      gaussianQuantilePullbackWeight_gradient]
    simp only [smul_smul, one_smul, starRingEnd_apply, star_trivial]
    field_simp [ne_of_gt hcn, hden]
    simp
  have hvg : ⟪v, g⟫ = c⁻¹ ^ 2 := by
    dsimp [v, g, n]
    rw [inner_smul_left]
    have hgg : ⟪gaussianQuantileGradient zα,
        gaussianQuantileGradient zα⟫ = 1 + zα ^ 2 := by
      rw [gaussianQuantileGradient]
      simp only [EuclideanSpace.basisFun_apply, inner_add_left, inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
        Pi.single_apply, if_true, if_false, real_inner_comm,
        starRingEnd_apply, star_trivial]
      norm_num
      ring
    rw [hgg]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [ne_of_gt hcn, ne_of_gt hc, hden]
  rw [gaussianQuantile_extendedInverseLoss_eq_of_normal zα hK hv, hvg]

theorem gaussianQuantile_extendedInverseLoss_ge_rank_one
    {μ σ zα a : ℝ} (hσ : 0 < σ)
    (hstationary :
      ∫ z, gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0)
    (hI : 0 < gaussianQuantileResidualIntegral zα a)
    {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : J ∈ diameterMatrixInformationRegion
      (gaussianLocationScaleScore μ σ hσ)) :
    ENNReal.ofReal ((σ⁻¹ *
      (gaussianQuantileResidualIntegral zα a / 2))⁻¹ ^ 2) ≤
      extendedInverseLoss (gaussianQuantilePullbackMatrix zα) J := by
  rw [diameterMatrixInformationRegion_eq_image] at hJ
  obtain ⟨K, hKregion, rfl⟩ := hJ
  have hK := diameterInformationRegion_positiveSemidefinite
    (gaussianLocationScaleScore μ σ hσ) hKregion
  let q := gaussianQuantileResidualDirection zα a
  let g := gaussianQuantileGradient zα
  let c : ℝ := σ⁻¹ * (gaussianQuantileResidualIntegral zα a / 2)
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (inv_pos.mpr hσ) (by linarith)
  by_cases htop : extendedInverseLoss (gaussianQuantilePullbackMatrix zα)
      (operatorMatrix 2 K) = ⊤
  · rw [htop]
    exact le_top
  · have hfinite : extendedInverseLoss (gaussianQuantilePullbackMatrix zα)
        (operatorMatrix 2 K) ≠ ⊤ := htop
    obtain ⟨v, hv⟩ := gaussianQuantile_gradient_mem_range_of_finite zα hK hfinite
    have henergy := diameterInformationRegion_directional_bound
      (gaussianLocationScaleScore μ σ hσ) q hKregion
    have henergy' : ⟪q, K q⟫ ≤ c ^ 2 := by
      calc
        ⟪q, K q⟫ ≤
            (directionalMoment (gaussianLocationScaleScore μ σ hσ) q / 2) ^ 2 :=
          henergy
        _ = c ^ 2 := by
          rw [gaussianLocationScale_directionalMoment_residual hσ]
          dsimp [c]
          ring
    have hqpair : ⟪q, g⟫ = 1 := by
      exact gaussianQuantileResidualDirection_inner_gradient zα a
    have hqpos : 0 < ⟪q, K q⟫ := by
      have hnonneg : 0 ≤ ⟪q, K q⟫ := hK.2 q
      by_contra hn
      have hzero : ⟪q, K q⟫ = 0 := le_antisymm (le_of_not_gt hn) hnonneg
      have hz := normal_pairing_zero_of_energy_zero hK hv hzero
      rw [hqpair] at hz
      norm_num at hz
    have hray := normal_rayleigh_le hK hv q
    have hray' : 1 / ⟪q, K q⟫ ≤ ⟪v, g⟫ := by
      rw [hqpair] at hray
      simpa using hray
    have hrecip : c⁻¹ ^ 2 ≤ 1 / ⟪q, K q⟫ := by
      have hh := one_div_le_one_div_of_le hqpos henergy'
      simpa [div_eq_mul_inv, inv_pow] using hh
    rw [gaussianQuantile_extendedInverseLoss_eq_of_normal zα hK hv]
    exact ENNReal.ofReal_le_ofReal (hrecip.trans hray')

theorem gaussianQuantile_privateEfficiencyConstant_eq_main
    {μ σ zα a : ℝ} (hσ : 0 < σ)
    (hstationary :
      ∫ z, gaussianQuantileNuisance zα z *
        Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0)
    (hI : 0 < gaussianQuantileResidualIntegral zα a) :
    privateEfficiencyConstant (gaussianLocationScaleScore μ σ hσ)
        (gaussianQuantilePullbackMatrix zα) =
      ENNReal.ofReal (2 * σ ^ 2 /
        (gaussianQuantileResidualIntegral zα a) ^ 2) := by
  let s := gaussianLocationScaleScore μ σ hσ
  let Φ := gaussianQuantileResidualSignStatistic μ σ zα a
  let K₀ := gram (scoreOperator s Φ.toFun (Φ.memLp
    (gaussianLocationScaleLaw μ σ) 2))
  let B := pullbackWeight (gaussianQuantileTargetLinearMap zα)
    (ContinuousLinearMap.id ℝ (E 1))
  let c : ℝ := σ⁻¹ * (gaussianQuantileResidualIntegral zα a / 2)
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (inv_pos.mpr hσ) (by linarith)
  have hK₀ : K₀ = c ^ 2 • B := by
    dsimp [K₀, s, Φ, c, B]
    exact gaussianQuantileResidualSign_gram_eq_pullback hσ hstationary
  have hK₀mem : K₀ ∈ diameterInformationRegion s := by
    apply subset_closure
    refine ⟨Module.finrank ℝ ℝ, Φ.euclidean, ?_⟩
    exact (gram_euclidean s Φ).symm
  have hJ₀ : operatorMatrix 2 K₀ ∈ diameterMatrixInformationRegion s := by
    rw [diameterMatrixInformationRegion_eq_image]
    exact ⟨K₀, hK₀mem, rfl⟩
  have hJ₀loss : extendedInverseLoss (gaussianQuantilePullbackMatrix zα)
      (operatorMatrix 2 K₀) = ENNReal.ofReal (c⁻¹ ^ 2) := by
    rw [hK₀]
    exact gaussianQuantile_extendedInverseLoss_eq_rank_one zα c hc
  have hJ₀min : IsMinOn
      (extendedInverseLoss (gaussianQuantilePullbackMatrix zα))
      (diameterMatrixInformationRegion s) (operatorMatrix 2 K₀) := by
    intro J hJ
    rw [hJ₀loss]
    exact gaussianQuantile_extendedInverseLoss_ge_rank_one hσ hstationary hI hJ
  rw [privateEfficiencyConstant_eq_of_min s _ hJ₀ hJ₀min, hJ₀loss]
  norm_num
  have htwo : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    simpa using (ENNReal.ofReal_inv_of_pos (x := (2 : ℝ))
      (by norm_num)).symm
  rw [htwo,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  congr 1
  dsimp [c]
  field_simp [hσ.ne', ne_of_gt hI]

theorem gaussianQuantile_privateEfficiencyConstant_eq_d
    {μ σ zα a : ℝ} (hσ : 0 < σ)
    (hmin : ∀ b : ℝ, gaussianQuantileResidualIntegral zα a ≤
      gaussianQuantileResidualIntegral zα b) :
    privateEfficiencyConstant (gaussianLocationScaleScore μ σ hσ)
        (gaussianQuantilePullbackMatrix zα) =
      ENNReal.ofReal (2 * σ ^ 2 / (gaussianQuantileD zα) ^ 2) := by
  have hd := gaussianQuantileD_eq_residualIntegral_of_minimizer zα a hmin
  have hstationary := gaussianQuantile_stationary_of_minimizer zα a hmin
  rw [hd]
  exact gaussianQuantile_privateEfficiencyConstant_eq_main hσ hstationary
    (gaussianQuantileResidualIntegral_pos zα a)

theorem gaussianQuantile_unifiedEfficiencyConstant_zero_eq_d
    {μ σ zα a : ℝ} (hσ : 0 < σ)
    (hmin : ∀ b : ℝ, gaussianQuantileResidualIntegral zα a ≤
      gaussianQuantileResidualIntegral zα b) :
    unifiedEfficiencyConstant (gaussianLocationScaleScore μ σ hσ)
        (gaussianQuantilePullbackMatrix zα)
        (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1) =
        ENNReal.ofReal (2 * σ ^ 2 / (gaussianQuantileD zα) ^ 2) := by
  rw [unifiedEfficiencyConstant_zero]
  exact gaussianQuantile_privateEfficiencyConstant_eq_d hσ hmin

/-! The following theorem is the concrete local minimax connection.  It is
conditional only on the genuine two-parameter dominated DQM package; once the
package is supplied, the conclusion is exactly the manuscript risk limit and
uses the rank-one pullback above. -/

theorem gaussianQuantile_affineTarget_local_minimax
    {zα : ℝ} {U : Set (E 2)} {μ : Measure ℝ} [SigmaFinite μ]
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (hI : (operatorMatrix 2 (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n /
      (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk
        (fun θ : E 2 => μ.withDensity
          (fun x : ℝ => (M.density θ x : ℝ≥0∞)))
        (gaussianQuantileTargetVector zα) n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        {θ | ∃ u : E 2, ‖u‖ ≤ (R n : ℝ) ∧
          θ = θ₀.val + Real.sqrt (commonVarianceScale
            (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀)
        (gaussianQuantilePullbackMatrix zα) hβ)) := by
  have hh := M.affineTarget_local_minimax_tendsto θ₀ hC1
    (gaussianQuantileTargetLinearMap zα) 0
    (ContinuousLinearMap.id ℝ (E 1))
    (by
      rw [← operatorMatrix_posSemidef_iff]
      have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
      rw [hid]
      exact Matrix.PosSemidef.one) hI R ρ hρ hR hbudget
    hradius hβ hshare
  rw [gaussianQuantilePullbackWeight_operatorMatrix] at hh
  have htarget : (fun θ : E 2 => (0 : E 1) +
      gaussianQuantileTargetLinearMap zα θ) = gaussianQuantileTargetVector zα := by
    funext θ
    rw [zero_add, gaussianQuantileTargetLinearMap_apply,
      gaussianQuantileTargetDerivative_apply]
    rw [gaussianQuantileTargetVector]
    congr 1
    rw [gaussianQuantileGradient, EuclideanSpace.basisFun_apply,
      inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left]
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp [gaussianQuantileTarget]
  rw [htarget] at hh
  exact hh

/-! The abstract local theorem instantiated with the actual positive-scale
Gaussian location--scale DQM package, including its proved L¹ smoothness. -/

theorem gaussianQuantile_gaussianLocationScale_local_minimax
    {zα : ℝ} (θ₀ : gaussianLocationScaleParameterDomain)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n /
      (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk
        (fun θ : E 2 => gaussianLocationScaleReference.withDensity
          (fun x : ℝ => (gaussianLocationScaleDensity θ x : ℝ≥0∞)))
        (gaussianQuantileTargetVector zα) n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        {θ | ∃ u : E 2, ‖u‖ ≤ (R n : ℝ) ∧
          θ = θ₀.val + Real.sqrt (commonVarianceScale
            (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant
        ((gaussianLocationScaleDQM).score θ₀)
        (gaussianQuantilePullbackMatrix zα) hβ)) := by
  letI : SigmaFinite gaussianLocationScaleReference := by
    unfold gaussianLocationScaleReference
    infer_instance
  exact gaussianQuantile_affineTarget_local_minimax
    (gaussianLocationScaleDQM) θ₀ gaussianLocationScaleDQM_densityL1_contDiffOn
    (gaussianLocationScaleDQM_fisher_posDef θ₀)
    R ρ hρ hR hbudget hradius hβ hshare

/-! At the privacy endpoint, the preceding abstract limit has the concrete
Gaussian location--scale constant once a minimizing residual direction is
certified. -/

private theorem privateEfficiencyConstant_eq_of_measure_eq
    {X : Type*} [MeasurableSpace X] {p : ℕ}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Score μ p} {t : Score ν p}
    (hμν : μ = ν) (hfun : s.toFun = t.toFun)
    (W : Matrix (Fin p) (Fin p) ℝ) :
    privateEfficiencyConstant s W = privateEfficiencyConstant t W := by
  cases hμν
  cases s with
  | mk s hs hc =>
    cases t with
    | mk t ht hc' =>
      cases hfun
      rfl

theorem gaussianQuantile_gaussianLocationScale_local_minimax_eq_d
    {zα : ℝ} (θ₀ : gaussianLocationScaleParameterDomain)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n /
      (1 + (n : ℝ) * ρ n)) atTop (𝓝 0))
    {a : ℝ}
    (hmin : ∀ b : ℝ, gaussianQuantileResidualIntegral zα a ≤
      gaussianQuantileResidualIntegral zα b) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk
        (fun θ : E 2 => gaussianLocationScaleReference.withDensity
          (fun x : ℝ => (gaussianLocationScaleDensity θ x : ℝ≥0∞)))
        (gaussianQuantileTargetVector zα) n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        {θ | ∃ u : E 2, ‖u‖ ≤ (R n : ℝ) ∧
          θ = θ₀.val + Real.sqrt (commonVarianceScale
            (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (ENNReal.ofReal (2 * (θ₀.val 1) ^ 2 /
        (gaussianQuantileD zα) ^ 2))) := by
  have hstationary := gaussianQuantile_stationary_of_minimizer zα a hmin
  have hh := gaussianQuantile_gaussianLocationScale_local_minimax
    (zα := zα) θ₀ R ρ hρ hR hbudget hradius
    (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1) hshare
  letI : IsProbabilityMeasure
      (gaussianLocationScaleReference.withDensity
        (fun x => (gaussianLocationScaleDensity θ₀.val x : ℝ≥0∞))) := by
    rw [gaussianLocationScaleDensity_law θ₀.property]
    infer_instance
  rw [unifiedEfficiencyConstant_zero] at hh
  have hconst :
      privateEfficiencyConstant ((gaussianLocationScaleDQM).score θ₀)
          (gaussianQuantilePullbackMatrix zα) =
        ENNReal.ofReal (2 * (θ₀.val 1) ^ 2 /
          (gaussianQuantileD zα) ^ 2) := by
    calc
      privateEfficiencyConstant ((gaussianLocationScaleDQM).score θ₀)
          (gaussianQuantilePullbackMatrix zα) =
          privateEfficiencyConstant
            (gaussianLocationScaleScore (θ₀.val 0) (θ₀.val 1) θ₀.property)
              (gaussianQuantilePullbackMatrix zα) :=
        privateEfficiencyConstant_eq_of_measure_eq
          (gaussianLocationScaleDQM_law θ₀)
          (by
            change (gaussianLocationScaleScore
              (θ₀.val 0) (θ₀.val 1) θ₀.property).toFun =
                (gaussianLocationScaleScore
                  (θ₀.val 0) (θ₀.val 1) θ₀.property).toFun
            rfl) _
      _ = ENNReal.ofReal (2 * (θ₀.val 1) ^ 2 /
          (gaussianQuantileD zα) ^ 2) :=
        gaussianQuantile_privateEfficiencyConstant_eq_d
          θ₀.property hmin
  rw [hconst] at hh
  exact hh

/-- `tab:exact-constants`: The Gaussian location-scale quantile table constant has no supplied minimizer. -/
theorem gaussianQuantile_table_privateConstant {μ σ zα : ℝ} (hσ : 0 < σ) :
    privateEfficiencyConstant (gaussianLocationScaleScore μ σ hσ)
      (gaussianQuantilePullbackMatrix zα) =
      ENNReal.ofReal (2*σ^2/(gaussianQuantileD zα)^2) := by
  obtain ⟨a, ha⟩ := exists_gaussianQuantileResidualIntegral_minimizer zα
  exact gaussianQuantile_privateEfficiencyConstant_eq_d hσ ha.1

/-- The displayed quantile constant on the original location-scale experiment
and windows, with the scalar nuisance minimization discharged internally. -/
theorem gaussianQuantile_table_local_minimax (zα : ℝ) (θ₀ : gaussianLocationScaleParameterDomain)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk
        (fun θ : E 2 => gaussianLocationScaleReference.withDensity
          (fun x : ℝ => (gaussianLocationScaleDensity θ x : ℝ≥0∞)))
        (gaussianQuantileTargetVector zα) n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        {θ | ∃ u : E 2, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (ENNReal.ofReal (2*(θ₀.val 1)^2/(gaussianQuantileD zα)^2))) := by
  obtain ⟨a, ha⟩ := exists_gaussianQuantileResidualIntegral_minimizer zα
  exact gaussianQuantile_gaussianLocationScale_local_minimax_eq_d θ₀ R ρ hρ hR hbudget hradius hshare ha.1



/-! The original two-coordinate perturbation, rather than an unspecified
invertible approximation of the rank-one information matrix. -/

def gaussianQuantileInvertibleStatistic (μ σ zα a c ε : ℝ)
    (hε : ε ∈ Set.Ioo 0 1) : UnitDiameterStatistic ℝ (E 2) where
  toFun x := (Real.sqrt (1-ε^2)*(gaussianQuantileResidualSignStatistic μ σ zα a).toFun x) •
    EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    (ε*(gaussianLocationScaleTailStatistic μ σ c).toFun x) •
    EuclideanSpace.basisFun (Fin 2) ℝ 1
  measurable_toFun :=
    (((gaussianQuantileResidualSignStatistic μ σ zα a).measurable_toFun.const_mul _).smul_const _).add
      (((gaussianLocationScaleTailStatistic μ σ c).measurable_toFun.const_mul _).smul_const _)
  diameter_le := by
    intro x y
    let φ := gaussianQuantileResidualSignStatistic μ σ zα a
    let ψ := gaussianLocationScaleTailStatistic μ σ c
    have hφ : |φ.toFun x-φ.toFun y| ≤ 1 := by simpa [Real.norm_eq_abs] using φ.diameter_le x y
    have hψ : |ψ.toFun x-ψ.toFun y| ≤ 1 := by simpa [Real.norm_eq_abs] using ψ.diameter_le x y
    have hs : 0 ≤ 1-ε^2 := by nlinarith [hε.1,hε.2]
    have he : ‖(Real.sqrt (1-ε^2)*φ.toFun x) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (ε*ψ.toFun x) • EuclideanSpace.basisFun (Fin 2) ℝ 1 -
        ((Real.sqrt (1-ε^2)*φ.toFun y) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (ε*ψ.toFun y) • EuclideanSpace.basisFun (Fin 2) ℝ 1)‖^2 =
        (1-ε^2)*(φ.toFun x-φ.toFun y)^2+ε^2*(ψ.toFun x-ψ.toFun y)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        EuclideanSpace.basisFun_apply, Pi.single_apply, smul_eq_mul]
      norm_num
      nlinarith [Real.sq_sqrt hs]
    have hφ2 : (φ.toFun x-φ.toFun y)^2 ≤ 1 := by nlinarith [sq_abs (φ.toFun x-φ.toFun y),abs_nonneg (φ.toFun x-φ.toFun y)]
    have hψ2 : (ψ.toFun x-ψ.toFun y)^2 ≤ 1 := by nlinarith [sq_abs (ψ.toFun x-ψ.toFun y),abs_nonneg (ψ.toFun x-ψ.toFun y)]
    change ‖_‖ ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hφ2 hs,
      mul_le_mul_of_nonneg_left hψ2 (sq_nonneg ε), norm_nonneg
        ((Real.sqrt (1-ε^2)*φ.toFun x) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (ε*ψ.toFun x) • EuclideanSpace.basisFun (Fin 2) ℝ 1 -
        ((Real.sqrt (1-ε^2)*φ.toFun y) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (ε*ψ.toFun y) • EuclideanSpace.basisFun (Fin 2) ℝ 1))]

private theorem scoreMatrix_coordinate {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (s : Score μ 2) (Φ : UnitDiameterStatistic X (E 2)) (i j : Fin 2) :
    statisticScoreMatrix s Φ i j = ∫ x, s.toFun x j*Φ.toFun x i ∂μ := by
  rw [statisticScoreMatrix_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

/-- The original mean derivative is upper triangular and nonsingular. -/
theorem gaussianQuantileInvertibleStatistic_scoreMatrix {μ σ zα a c ε : ℝ}
    (hσ : 0 < σ) (hc : 0 < c) (hε : ε ∈ Set.Ioo 0 1)
    (hstationary : ∫ z, gaussianQuantileNuisance zα z*
      Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0) :
    statisticScoreMatrix (gaussianLocationScaleScore μ σ hσ)
      (gaussianQuantileInvertibleStatistic μ σ zα a c ε hε) =
      !![Real.sqrt (1-ε^2)*(gaussianQuantileResidualIntegral zα a/(2*σ)),
          Real.sqrt (1-ε^2)*(gaussianQuantileResidualIntegral zα a/(2*σ))*zα;
        0, ε*(2*c*gaussianPDFReal 0 1 c/σ)] := by
  have hφ (j : Fin 2) :
      (∫ x, (gaussianLocationScaleScore μ σ hσ).toFun x j*
        (gaussianQuantileResidualSignStatistic μ σ zα a).toFun x ∂gaussianLocationScaleLaw μ σ) =
      (gaussianQuantileResidualIntegral zα a/(2*σ))*gaussianQuantileGradient zα j := by
    have hh := gaussianQuantileResidualSign_scoreOperator_apply (μ := μ) hσ hstationary
      (EuclideanSpace.basisFun (Fin 2) ℝ j)
    rw [scoreOperator_apply] at hh
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, smul_eq_mul, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using hh
  have hψ (j : Fin 2) :
      (∫ x, (gaussianLocationScaleScore μ σ hσ).toFun x j*
        (gaussianLocationScaleTailStatistic μ σ c).toFun x ∂gaussianLocationScaleLaw μ σ) =
      if j = 0 then 0 else 2*c*gaussianPDFReal 0 1 c/σ := by
    simp_rw [gaussianLocationScaleScore_apply]
    simpa only [mul_comm] using gaussianLocationScaleTail_scoreCoordinate (μ := μ) hσ hc j
  ext i j
  rw [scoreMatrix_coordinate]
  fin_cases i <;> fin_cases j <;>
    simp only [gaussianQuantileInvertibleStatistic, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.basisFun_apply, Pi.single_apply, smul_eq_mul] <;> norm_num
  all_goals
    simp_rw [show ∀ x y z : ℝ, x*(y*z) = y*(x*z) from fun x y z => by ring]
    rw [integral_const_mul]
    first | rw [hφ] | rw [hψ]
    simp [gaussianQuantileGradient, EuclideanSpace.basisFun_apply]
    <;> ring



theorem gaussianQuantileInvertibleStatistic_det {μ σ zα a c ε : ℝ}
    (hσ : 0 < σ) (hc : 0 < c) (hε : ε ∈ Set.Ioo 0 1)
    (hstationary : ∫ z, gaussianQuantileNuisance zα z*
      Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0) :
    (statisticScoreMatrix (gaussianLocationScaleScore μ σ hσ)
      (gaussianQuantileInvertibleStatistic μ σ zα a c ε hε)).det ≠ 0 := by
  rw [gaussianQuantileInvertibleStatistic_scoreMatrix hσ hc hε hstationary,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.head_fin_const, mul_zero, sub_zero]
  have hs : 0 < 1-ε^2 := by nlinarith [hε.1,hε.2]
  have hε0 := hε.1
  have hD := gaussianQuantileResidualIntegral_pos zα a
  have hpdf := gaussianPDFReal_pos (0 : ℝ) (1 : ℝ≥0) c (by norm_num)
  positivity

private theorem gaussianQuantile_triangularTrace {r t z : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) :
    Matrix.trace (gaussianQuantilePullbackMatrix z *
      (!![r,r*z;0,t] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((1/2 : ℝ) • 1) *
      ((!![r,r*z;0,t] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).conjTranspose) = 1/(2*r^2) := by
  simp [gaussianQuantilePullbackMatrix, gaussianQuantileGradient, EuclideanSpace.basisFun_apply,
    Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.conjTranspose_apply, mul_inv_rev, hr, ht]
  field_simp
  <;> ring

/-- Exact privacy risk constant of the specified two-coordinate inverse release. -/
theorem gaussianQuantileInvertibleStatistic_trace {μ σ zα a c ε : ℝ}
    (hσ : 0 < σ) (hc : 0 < c) (hε : ε ∈ Set.Ioo 0 1)
    (hstationary : ∫ z, gaussianQuantileNuisance zα z*
      Real.sign (gaussianQuantileResidual zα a z) ∂gaussianReal 0 1 = 0) :
    let A := statisticScoreMatrix (gaussianLocationScaleScore μ σ hσ)
      (gaussianQuantileInvertibleStatistic μ σ zα a c ε hε)
    Matrix.trace (gaussianQuantilePullbackMatrix zα * A⁻¹ * ((1/2 : ℝ) • 1) *
      (A⁻¹).conjTranspose) = 2*σ^2/((1-ε^2)*(gaussianQuantileResidualIntegral zα a)^2) := by
  dsimp only
  rw [gaussianQuantileInvertibleStatistic_scoreMatrix hσ hc hε hstationary]
  have hs : 0 < 1-ε^2 := by nlinarith [hε.1,hε.2]
  have hε0 := hε.1
  have hD := gaussianQuantileResidualIntegral_pos zα a
  have hpdf := gaussianPDFReal_pos (0 : ℝ) (1 : ℝ≥0) c (by norm_num)
  rw [gaussianQuantile_triangularTrace (by positivity) (by positivity)]
  rw [mul_pow, div_pow, Real.sq_sqrt hs.le]
  field_simp
  <;> ring



/-- A fixed positive sequence of original perturbations tending to zero. -/
def gaussianQuantilePerturbation (j : ℕ) : ℝ := 1/((j : ℝ)+2)

theorem gaussianQuantilePerturbation_mem (j : ℕ) : gaussianQuantilePerturbation j ∈ Set.Ioo 0 1 := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  constructor
  · unfold gaussianQuantilePerturbation; positivity
  · unfold gaussianQuantilePerturbation
    apply (div_lt_one (by positivity)).mpr
    linarith

theorem gaussianQuantilePerturbation_tendsto : Tendsto gaussianQuantilePerturbation atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

def gaussianQuantileInvertibleSequence (θ₀ : gaussianLocationScaleParameterDomain)
    (zα a c : ℝ) (j : ℕ) : UnitDiameterStatistic ℝ (E 2) :=
  gaussianQuantileInvertibleStatistic (θ₀.val 0) (θ₀.val 1) zα a c
    (gaussianQuantilePerturbation j) (gaussianQuantilePerturbation_mem j)

private theorem gaussianLocationScale_scoreMatrix_eq (θ₀ : gaussianLocationScaleParameterDomain)
    (Φ : UnitDiameterStatistic ℝ (E 2)) :
    statisticScoreMatrix (gaussianLocationScaleDQM.score θ₀) Φ =
      statisticScoreMatrix (gaussianLocationScaleScore (θ₀.val 0) (θ₀.val 1) θ₀.property) Φ := by
  ext i j
  rw [statisticScoreMatrix_apply, statisticScoreMatrix_apply]
  change (∫ x, ⟪(gaussianLocationScaleScore (θ₀.val 0) (θ₀.val 1) θ₀.property).toFun x,
    EuclideanSpace.basisFun (Fin 2) ℝ j⟫*⟪Φ.toFun x, EuclideanSpace.basisFun (Fin 2) ℝ i⟫
    ∂gaussianLocationScaleReference.withDensity
      (fun x => (gaussianLocationScaleDQM.density θ₀.val x : ℝ≥0∞))) = _
  rw [gaussianLocationScaleDQM_law]

/-- Constant convergence for the actual specified perturbation sequence. -/
theorem gaussianQuantileInvertibleSequence_trace_tendsto
    (θ₀ : gaussianLocationScaleParameterDomain) {zα a c : ℝ} (hc : 0 < c)
    (hmin : ∀ b : ℝ, gaussianQuantileResidualIntegral zα a ≤ gaussianQuantileResidualIntegral zα b) :
    Tendsto (fun j =>
      let A := statisticScoreMatrix (gaussianLocationScaleDQM.score θ₀)
        (gaussianQuantileInvertibleSequence θ₀ zα a c j)
      Matrix.trace (gaussianQuantilePullbackMatrix zα * A⁻¹ *
        mixedCovariance (statisticCovarianceMatrix
          (gaussianQuantileInvertibleSequence θ₀ zα a c j)
          (gaussianLocationScaleReference.withDensity
            (fun x => (gaussianLocationScaleDQM.density θ₀.val x : ℝ≥0∞)))) 0 *
        (A⁻¹).conjTranspose)) atTop (𝓝 (2*(θ₀.val 1)^2/(gaussianQuantileD zα)^2)) := by
  have hstationary := gaussianQuantile_stationary_of_minimizer zα a hmin
  have hD := gaussianQuantileD_pos zα
  have hd : gaussianQuantileResidualIntegral zα a = gaussianQuantileD zα :=
    (gaussianQuantileD_eq_residualIntegral_of_minimizer zα a hmin).symm
  have hlim : Tendsto (fun j : ℕ => 2*(θ₀.val 1)^2/
      ((1-(gaussianQuantilePerturbation j)^2)*(gaussianQuantileD zα)^2)) atTop
      (𝓝 (2*(θ₀.val 1)^2/((1-(0 : ℝ)^2)*(gaussianQuantileD zα)^2))) := tendsto_const_nhds.div
    ((tendsto_const_nhds.sub (gaussianQuantilePerturbation_tendsto.pow 2)).mul
      tendsto_const_nhds)
    (show (1-(0 : ℝ)^2)*(gaussianQuantileD zα)^2 ≠ 0 by positivity)
  convert! hlim using 1
  · funext j
    dsimp only
    rw [mixedCovariance_zero, gaussianLocationScale_scoreMatrix_eq]
    exact (gaussianQuantileInvertibleStatistic_trace θ₀.property hc
      (gaussianQuantilePerturbation_mem j) hstationary).trans (by rw [hd])
  · simp

/-- Slow diagonal attainment uses these exact two-coordinate statistics and
actual Gaussian empirical means followed by their own mean inverses. -/
theorem gaussianQuantile_exists_prescribed_attainment
    (θ₀ : gaussianLocationScaleParameterDomain) (zα : ℝ) {c : ℝ} (hc : 0 < c)
    (windows : ℕ → Set gaussianLocationScaleParameterDomain) (ρ : ℕ → ℝ)
    (hwindow : ∀ V ∈ 𝓝 θ₀, ∀ᶠ n : ℕ in atTop, ∀ t ∈ windows n, t ∈ V)
    (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hscale : Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ)
      (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
      (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 0)) :
    let a := Classical.choose (exists_gaussianQuantileResidualIntegral_minimizer zα)
    ∃ (j : ℕ → ℕ) (F : ℕ → E 2 → E 2) (hm : ∀ k, Measurable (F k)),
      Tendsto j atTop atTop ∧
      (∀ k, gaussianLocationScaleDQM.IsStatisticMeanInverse θ₀
        (gaussianQuantileInvertibleSequence θ₀ zα a c k) (F k)) ∧
      (∀ n, 0 < ρ n → IsZCDP
        ((gaussianEmpiricalMean (gaussianQuantileInvertibleSequence θ₀ zα a c (j n)) n (ρ n)).postprocess (F (j n)) (hm (j n))) (ρ n)) ∧
      (∀ n (t : gaussianLocationScaleParameterDomain), quadraticRisk
        ((gaussianEmpiricalMean (gaussianQuantileInvertibleSequence θ₀ zα a c (j n)) n (ρ n)).postprocess (F (j n)) (hm (j n)))
        (iidLaw (gaussianLocationScaleReference.withDensity
          (fun x => (gaussianLocationScaleDQM.density t.val x : ℝ≥0∞))) n)
        (pullbackWeight (gaussianQuantileTargetLinearMap zα) (ContinuousLinearMap.id ℝ (E 1)))
        t.val ≠ ⊤) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ t ∈ windows n,
        |(quadraticRisk
          ((gaussianEmpiricalMean (gaussianQuantileInvertibleSequence θ₀ zα a c (j n)) n (ρ n)).postprocess (F (j n)) (hm (j n)))
          (iidLaw (gaussianLocationScaleReference.withDensity
            (fun x => (gaussianLocationScaleDQM.density t.val x : ℝ≥0∞))) n)
          (pullbackWeight (gaussianQuantileTargetLinearMap zα) (ContinuousLinearMap.id ℝ (E 1)))
          t.val).toReal / commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)-
            2*(θ₀.val 1)^2/(gaussianQuantileD zα)^2| < η := by
  let a := Classical.choose (exists_gaussianQuantileResidualIntegral_minimizer zα)
  have hmin : ∀ b : ℝ, gaussianQuantileResidualIntegral zα a ≤ gaussianQuantileResidualIntegral zα b :=
    (Classical.choose_spec (exists_gaussianQuantileResidualIntegral_minimizer zα)).1
  have hstationary := gaussianQuantile_stationary_of_minimizer zα a hmin
  apply gaussianLocationScaleDQM.exists_prescribedStatistic_diagonal_uniformRisk
    gaussianLocationScaleDQM_densityL1_contDiffOn θ₀
    (gaussianQuantileInvertibleSequence θ₀ zα a c)
    (fun k => ?_)
    (pullbackWeight (gaussianQuantileTargetLinearMap zα) (ContinuousLinearMap.id ℝ (E 1)))
    (gaussianQuantilePullbackWeight_positiveSemidefinite zα) 0
    (2*(θ₀.val 1)^2/(gaussianQuantileD zα)^2) ?_
    windows ρ hwindow hρ hscale hshare
  · simpa only [gaussianQuantilePullbackWeight_operatorMatrix, Matrix.mul_assoc] using
      gaussianQuantileInvertibleSequence_trace_tendsto θ₀ hc hmin
  · rw [gaussianLocationScale_scoreMatrix_eq]
    exact gaussianQuantileInvertibleStatistic_det θ₀.property hc
      (gaussianQuantilePerturbation_mem k) hstationary



/-- Reading out the quantile preserves exactly the rank-one weighted risk of
any parameter estimator, including the specified diagonal sequence above. -/
theorem gaussianQuantile_estimator_readout_risk {X : Type*} [MeasurableSpace X] {n : ℕ}
    (K : EstimatorKernel X n 2) (P : Measure (Dataset X n)) (zα : ℝ) (θ : E 2) :
    quadraticRisk (K.postprocess (gaussianQuantileTargetVector zα)
      (gaussianQuantileTargetLinearMap zα).measurable) P (ContinuousLinearMap.id ℝ (E 1))
      (gaussianQuantileTargetVector zα θ) =
      quadraticRisk K P (pullbackWeight (gaussianQuantileTargetLinearMap zα)
        (ContinuousLinearMap.id ℝ (E 1))) θ := by
  have hfun : (fun z : E 2 => (0 : E 1)+(gaussianQuantileTargetLinearMap zα) z) =
      gaussianQuantileTargetVector zα := by
    funext z
    simp [gaussianQuantileTargetVector, gaussianQuantileTargetLinearMap,
      gaussianQuantileTargetDerivative, gaussianQuantileTarget]
  have htarget := congrFun hfun θ
  simpa only [hfun, htarget] using quadraticRisk_affine_postprocess K P
    (gaussianQuantileTargetLinearMap zα) (ContinuousLinearMap.id ℝ (E 1)) (0 : E 1) θ

end FormalDP
