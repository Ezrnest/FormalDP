import FormalDP.Analysis.DyadicCover
import FormalDP.Statistics.Models.ClippedLocation
import FormalDP.Statistics.Models.LocalFeatures

/-!
# Comparing regressions by finitely many local clipped moments

A different threshold can be used on each cell in the comparison.
A single logarithmic list suffices for all pairs of functions in the
class, even without a uniform bound on the regression functions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace LocalFeatures
open DyadicCover ClippedLocation
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p r : ℕ} {K C R B σ : ℝ} (V : LocalFeatures μ p r K C)

def radius (K C R σ : ℝ) := Real.sqrt (1 + 12*σ^2 + 24*K^2*C*R^2)

theorem radius_pos (hc : 0 ≤ C) (K R σ : ℝ) : 0 < radius K C R σ := by
  unfold radius
  positivity

theorem thresholds (hp : 0 < p) (σ : ℝ) {c d : Fin p → E r}
    (hc : ∑ j, ‖c j‖^2 ≤ 4*C*R^2) (hd : ∑ j, ‖d j‖^2 ≤ 4*C*R^2) :
    let T := radius K C R σ
    ∃ l : Fin p → Fin (depth p),
      (∀ x, |V.fit c x| + 2*σ ≤ scale p T (l (V.cell x))) ∧
      (∀ x, |V.fit d x| + 2*σ ≤ scale p T (l (V.cell x))) ∧
      ∑ j, (scale p T (l j))^2 ≤ 5 * p * T^2 := by
  intro T
  let a (j : Fin p) := 2*σ + Real.sqrt p*K*‖c j‖ + Real.sqrt p*K*‖d j‖
  have hk := V.K_pos
  have ht := V.C_pos
  have hu (j : Fin p) :
      (a j)^2 ≤ 12*σ^2 + (3*p*K^2)*‖c j‖^2 + (3*p*K^2)*‖d j‖^2 := by
    have hh (u v w : ℝ) : (u+v+w)^2 ≤ 3*u^2 + 3*v^2 + 3*w^2 := by
      nlinarith [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]
    refine (hh _ _ _).trans_eq ?_
    simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have ha : ∑ j, (a j)^2 ≤ p * T^2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu j)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum]
    unfold T radius
    rw [Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 3*p*K^2),
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 3*p*K^2),Nat.cast_nonneg (α := ℝ) p]
  obtain ⟨l,hl,hh⟩ := cover hp (radius_pos ht.le K R σ) a ha
  refine ⟨l,fun x => le_trans ?_ (hl (V.cell x)),fun x => le_trans ?_ (hl (V.cell x)),hh⟩
  · unfold a
    linarith [V.fit_abs c x,show 0 ≤ Real.sqrt p*K*‖d (V.cell x)‖ by positivity]
  · unfold a
    linarith [V.fit_abs d x,show 0 ≤ Real.sqrt p*K*‖c (V.cell x)‖ by positivity]

def piece (j : Fin p) (i : Fin r) (x : X) := if V.cell x = j then V.v x i else 0

theorem measurable_piece (j : Fin p) (i : Fin r) : Measurable (V.piece j i) := by
  exact Measurable.ite (V.measurable_cell (measurableSet_singleton j))
    ((show Measurable (fun z : E r => z i) by fun_prop).comp V.measurable) measurable_const

theorem piece_abs (j : Fin p) (i : Fin r) (x : X) :
    |V.piece j i x| ≤ Real.sqrt p * K := by
  rw [piece]
  split
  · exact (PiLp.norm_apply_le _ _).trans (V.bound _)
  · rw [abs_zero]
    exact (norm_nonneg _).trans (V.bound x)

def localMoment (ν : Measure ℝ) (b : ℝ) (f : RegressionFunction μ) (j : Fin p) (i : Fin r) :=
  (∫ x, V.piece j i x * moment ν b (f.eval x) ∂μ) / b

def pair (ν : Measure ℝ) (b : Fin p → ℝ) (f : RegressionFunction μ) (c : Fin p → E r)
    (x : X) := V.fit c x * moment ν (b (V.cell x)) (f.eval x)

theorem pair_sum (ν : Measure ℝ) (b : Fin p → ℝ) (f : RegressionFunction μ) (c : Fin p → E r)
    (x : X) :
    V.pair ν b f c x = ∑ j, ∑ i, c j i * (V.piece j i x * moment ν (b j) (f.eval x)) := by
  rw [Finset.sum_eq_single (V.cell x)]
  · simp only [pair,fit,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Finset.sum_mul,
      piece,if_true,mul_assoc]
  · intro j _ hj
    simp [piece,Ne.symm hj]
  · simp

variable [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem integrable_piece_moment (ν : Measure ℝ) [IsProbabilityMeasure ν] {b : ℝ}
    (hb : 0 ≤ b) (f : RegressionFunction μ) (j : Fin p) (i : Fin r) :
    Integrable (fun x => V.piece j i x * moment ν b (f.eval x)) μ := by
  refine Integrable.of_bound ((V.measurable_piece j i).mul
    ((moment_lipschitz ν hb).continuous.measurable.comp f.measurable)).aestronglyMeasurable
    (Real.sqrt p*K*b) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (V.piece_abs _ _ _) (moment_abs ν hb _) (abs_nonneg _)
    ((norm_nonneg _).trans (V.bound x))

theorem pair_integral (ν : Measure ℝ) [IsProbabilityMeasure ν] {b : Fin p → ℝ}
    (hb : ∀ j, 0 < b j) (f : RegressionFunction μ) (c : Fin p → E r) :
    Integrable (V.pair ν b f c) μ ∧
      (∫ x, V.pair ν b f c x ∂μ) = ∑ j, ∑ i, c j i * (b j * V.localMoment ν (b j) f j i) := by
  have hh (j : Fin p) (i : Fin r) := (V.integrable_piece_moment ν (hb j).le f j i).const_mul (c j i)
  have hu (j : Fin p) := integrable_finsetSum Finset.univ (fun i _ => hh j i)
  rw [show V.pair ν b f c = _ from funext (V.pair_sum ν b f c)]
  refine ⟨integrable_finsetSum _ (fun j _ => hu j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hu j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => hh j i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,localMoment,mul_div_cancel₀ _ (hb j).ne']

/-- The selected moment differences, rescaled to the original units. -/
def contrast (ν : Measure ℝ) (b : Fin p → ℝ) (f g : RegressionFunction μ)
    (j : Fin p) (i : Fin r) :=
  b j * (V.localMoment ν (b j) f j i - V.localMoment ν (b j) g j i)

theorem integrated_slope (hσ : 0 < σ) (hz : MemLp id 2 ν) (hv : (∫ z, z^2 ∂ν) ≤ σ^2)
    {b : Fin p → ℝ} (hb : ∀ j, 0 < b j) {c d : Fin p → E r}
    (hc : ∀ x, |V.fit c x| + 2*σ ≤ b (V.cell x))
    (hd : ∀ x, |V.fit d x| + 2*σ ≤ b (V.cell x)) {f g : RegressionFunction μ}
    (hf : (∫ x, (f.eval x - V.fit c x)^2 ∂μ) ≤ B)
    (hg : (∫ x, (g.eval x - V.fit d x)^2 ∂μ) ≤ B) :
    (∫ x, (V.fit c x - V.fit d x)^2 ∂μ) / 2 ≤
      (∑ j, ∑ i, (c j - d j) i * V.contrast ν b f g j i) + 4*B := by
  obtain ⟨hi,he⟩ := V.pair_integral ν hb f (c-d)
  obtain ⟨hi',he'⟩ := V.pair_integral ν hb g (c-d)
  have hl : Integrable (fun x => (V.fit c x - V.fit d x)^2) μ :=
    ((V.memLp_fit c).sub (V.memLp_fit d)).integrable_sq
  have hr : Integrable (fun x => 2 * (f.eval x - V.fit c x)^2) μ :=
    (f.memLp.sub (V.memLp_fit c)).integrable_sq.const_mul 2
  have hr' : Integrable (fun x => 2 * (g.eval x - V.fit d x)^2) μ :=
    (g.memLp.sub (V.memLp_fit d)).integrable_sq.const_mul 2
  have hu := integral_mono (hl.div_const 2) (((hi.sub hi').add hr).add hr') (fun x => by
    simp only [Pi.sub_apply,Pi.add_apply,pair,fit_sub,← mul_sub]
    exact approximate hσ hz hv (hc x) (hd x) (f.eval x) (g.eval x))
  rw [integral_div,integral_add' ((hi.sub hi').add hr) hr',integral_add' (hi.sub hi') hr,
    integral_sub' hi hi',he,he',integral_const_mul,integral_const_mul] at hu
  simp only [contrast,mul_sub,Finset.sum_sub_distrib,Pi.sub_apply] at hu ⊢
  linarith

omit [IsProbabilityMeasure μ] in
theorem pair_bound (c d : Fin p → E r) (z : Fin p → Fin r → ℝ) :
    (∑ j, ∑ i, (c j - d j) i * z j i) ≤
      (∫ x, (V.fit c x - V.fit d x)^2 ∂μ) / 4 + C * ∑ j, ∑ i, (z j i)^2 := by
  have hC := V.C_pos
  have hy (a u : ℝ) : a*u ≤ a^2/(4*C) + C*u^2 := by
    field_simp
    nlinarith [sq_nonneg (a - 2*C*u)]
  have he := V.lower_sub c d
  have hh : (∑ j, ‖c j-d j‖^2) / (4*C) ≤ (∫ x, (V.fit c x - V.fit d x)^2 ∂μ) / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ (add_le_add_left hh _)
  simp only [EuclideanSpace.real_norm_sq_eq,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hy _ _

omit [IsProbabilityMeasure μ] in
theorem loss_three (f g h k : RegressionFunction μ) :
    ‖f.toLp - g.toLp‖^2 ≤
      3 * ((∫ x, (f.eval x - h.eval x)^2 ∂μ) +
        (∫ x, (h.eval x - k.eval x)^2 ∂μ) + (∫ x, (g.eval x - k.eval x)^2 ∂μ)) := by
  rw [← RegressionFunction.sub_norm_sq,← RegressionFunction.sub_norm_sq,
    ← RegressionFunction.sub_norm_sq]
  have hu : ‖f.toLp - g.toLp‖ ≤ ‖f.toLp - h.toLp‖ + ‖h.toLp - k.toLp‖ +
      ‖g.toLp - k.toLp‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ k.toLp _).trans ?_
    rw [norm_sub_rev k.toLp g.toLp]
    exact add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
  have hh (u v w : ℝ) : (u+v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
    nlinarith [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (hh _ _ _)

theorem compare (hp : 0 < p) (hσ : 0 < σ) (hz : MemLp id 2 ν)
    (hv : (∫ z, z^2 ∂ν) ≤ σ^2) (hb : B ≤ R^2) {f g : RegressionFunction μ}
    (hf : ‖f.toLp‖^2 ≤ R^2) (hg : ‖g.toLp‖^2 ≤ R^2)
    (hf' : V.Approximates f B) (hg' : V.Approximates g B) :
    let T := radius K C R σ
    ∃ l : Fin p → Fin (depth p),
      (∑ j, (scale p T (l j))^2 ≤ 5 * p * T^2) ∧
      ‖f.toLp - g.toLp‖^2 ≤ 54*B +
        12*C * ∑ j, ∑ i, (V.contrast ν (scale p T ∘ l) f g j i)^2 := by
  intro T
  obtain ⟨c,hc,hc'⟩ := V.coefficients hf' hf hb
  obtain ⟨d,hd,hd'⟩ := V.coefficients hg' hg hb
  obtain ⟨l,hl,hl',h⟩ := V.thresholds hp σ hc' hd'
  refine ⟨l,h,?_⟩
  let b := scale p T ∘ l
  have ht (j) : 0 < b j := scale_pos p (radius_pos V.C_pos.le K R σ) (l j)
  have he := V.integrated_slope hσ hz hv ht hl hl' hc hd
  have hi := V.pair_bound c d (V.contrast ν b f g)
  have hh := loss_three f g (V.regression c) (V.regression d)
  simp only [regression] at hh
  change _ ≤ 54*B + 12*C * ∑ j, ∑ i, (V.contrast ν b f g j i)^2
  linarith

end LocalFeatures
end FormalDP
end
