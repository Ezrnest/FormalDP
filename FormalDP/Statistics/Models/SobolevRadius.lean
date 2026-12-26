import FormalDP.Statistics.Models.Sobolev
import FormalDP.Probability.BoundedStatistics

/-!
# L² radii for real Fourier ellipsoids

The constant, sine and cosine modes form an orthonormal system on
the unit torus. Restricting a polynomial from a larger torus incurs
the volume ratio because our torus measure is normalized.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace Sobolev
open TrigonometricSystem
variable {d m q : ℕ}

private def offset (k : ℤ) := if 0 < k then (0 : ℝ) else Real.pi / 2

private theorem basis_phase {k : ℤ} (hk : k ≠ 0) (x : unitInterval) :
    basis 1 k x = √2 * phaseWave k (offset k) x := by
  simp only [basis,ite_eq_right hk,Nat.cast_one,div_one,phaseWave,offset]
  rw [show (k : ℝ) * (2 * Real.pi) * x.val = 2 * k * Real.pi * x.val by ring]
  split_ifs
  · rw [add_zero]
  · rw [Real.cos_add_pi_div_two, mul_neg,neg_mul,neg_mul,Real.sin_neg]

private theorem integral_basis {k : ℤ} (hk : k ≠ 0) : (∫ x, basis 1 k x ∂interval) = 0 := by
  simp_rw [basis_phase hk]
  rw [integral_const_mul, integral_phaseWave, ite_eq_right hk, mul_zero]

private theorem basis_product {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0) (x : unitInterval) :
    basis 1 k x * basis 1 l x =
      phaseWave (k+l) (offset k + offset l) x +
      phaseWave (k-l) (offset k - offset l) x := by
  rw [basis_phase hk,basis_phase hl,mul_mul_mul_comm,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold phaseWave
  push_cast
  rw [show ((k : ℝ) + l) * (2 * Real.pi) * x.val + (offset k + offset l) =
        ((k : ℝ) * (2 * Real.pi) * x.val + offset k) +
        ((l : ℝ) * (2 * Real.pi) * x.val + offset l) by ring,
      show ((k : ℝ) - l) * (2 * Real.pi) * x.val + (offset k - offset l) =
        ((k : ℝ) * (2 * Real.pi) * x.val + offset k) -
        ((l : ℝ) * (2 * Real.pi) * x.val + offset l) by ring, Real.cos_sub]
  rw [Real.cos_add ((k : ℝ) * (2 * Real.pi) * x.val + offset k)]
  ring

theorem basis_orthogonal (k l : ℤ) :
    (∫ x, basis 1 k x * basis 1 l x ∂interval) = if k = l then 1 else 0 := by
  have hb (x : unitInterval) : basis 1 0 x = 1 := by simp [basis]
  by_cases hk : k = 0
  · subst k
    by_cases hl : l = 0
    · simp [hl,hb]
    · simp [hb,integral_basis hl,Ne.symm hl]
  by_cases hl : l = 0
  · simp [hl,hb,hk,integral_basis hk]
  have hi (j : ℤ) (t : ℝ) : Integrable (phaseWave j t) interval :=
    (phaseWave_continuous j t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [basis_product hk hl]
  rw [integral_add (hi _ _) (hi _ _), integral_phaseWave, integral_phaseWave]
  have hsum : (if k+l = 0 then Real.cos (offset k + offset l) else 0) = 0 := by
    split_ifs with h
    · unfold offset
      split_ifs <;> first | omega | simp [Real.cos_pi_div_two]
    · rfl
  simp only [hsum,zero_add,sub_eq_zero]
  by_cases he : k = l <;> simp [he]

theorem basis_continuous (q : ℕ) (k : ℤ) : Continuous (basis q k) := by
  unfold basis
  split_ifs <;> fun_prop

def fullMode (j : Fin d → ℤ) (x : Box d) : ℝ := ∏ i, basis 1 (j i) (x i)

theorem fullMode_orthogonal (j k : Fin d → ℤ) :
    (∫ x, fullMode j x * fullMode k x ∂uniform d) = if j = k then 1 else 0 := by
  simp only [fullMode,← Finset.prod_mul_distrib]
  rw [uniform,integral_fintype_prod_eq_prod (fun i x => basis 1 (j i) x * basis 1 (k i) x)]
  split_ifs with h
  · simp [basis_orthogonal,h]
  obtain ⟨i,hi⟩ : ∃ i, j i ≠ k i := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [basis_orthogonal,ite_eq_right hi])

def fullFeatures (j : Fin m ↪ (Fin d → ℤ)) : OrthonormalFeatures (uniform d) m :=
  let v (x : Box d) : E m := WithLp.toLp 2 fun r => fullMode (j r) x
  have hc : Continuous v :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r =>
      continuous_finsetProd _ fun i _ => (basis_continuous _ _).comp (continuous_apply i))
  { v := v
    measurable := hc.measurable
    memLp := hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    orthonormal := fun r s => by
      change (∫ x, fullMode (j r) x * fullMode (j s) x ∂uniform d) = _
      simp [fullMode_orthogonal,j.injective.eq_iff] }

def contract (hq : 0 < q) (x : unitInterval) : unitInterval :=
  ⟨x.val / q, div_nonneg x.property.1 (by positivity),
    (div_le_one (by positivity : 0 < (q : ℝ))).mpr
      (x.property.2.trans (by exact_mod_cast hq : (1 : ℝ) ≤ q))⟩

theorem contract_continuous (hq : 0 < q) : Continuous (contract hq) := by
  unfold contract
  fun_prop

private theorem contract_interval (hq : 0 < q) (s : Set unitInterval) :
    interval (contract hq ⁻¹' s) =
      ENNReal.ofReal (q : ℝ) * interval (s ∩ {x | x.val ≤ (q : ℝ)⁻¹}) := by
  have hq' : 0 < (q : ℝ) := by positivity
  have he : Subtype.val '' (contract hq ⁻¹' s) =
      (fun x => (q : ℝ)⁻¹ * x) ⁻¹' (Subtype.val '' (s ∩ {x : unitInterval | x.val ≤ (q : ℝ)⁻¹})) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨contract hq y,⟨hy,?_⟩,?_⟩
      · change y.val / q ≤ (q : ℝ)⁻¹
        rw [← one_div]
        exact div_le_div_of_nonneg_right y.property.2 hq'.le
      · exact div_eq_inv_mul _ _
    · rintro ⟨y,⟨hy,hy'⟩,he⟩
      have hh : y.val * q = x := by
        simp only [he,inv_mul_eq_div,div_mul_cancel₀ _ hq'.ne']
      let z : unitInterval := ⟨x, by rw [← hh]; exact mul_nonneg y.property.1 hq'.le,
        by
          rw [← hh]
          exact (mul_le_mul_of_nonneg_right hy' hq'.le).trans (inv_mul_cancel₀ hq'.ne').le⟩
      have hz : contract hq z = y := Subtype.ext (by
        change x / q = y.val
        exact (div_eq_iff hq'.ne').mpr hh.symm)
      exact ⟨z,Set.mem_preimage.mpr (hz.symm ▸ hy),rfl⟩
  rw [interval, comap_subtypeVal_apply (s := unitInterval) measurableSet_Icc,
    comap_subtypeVal_apply (s := unitInterval) measurableSet_Icc, he,
    Real.volume_preimage_mul_left (inv_ne_zero hq'.ne'), inv_inv, abs_of_pos hq']

def rescale (hq : 0 < q) (x : Box d) : Box d := fun i => contract hq (x i)

theorem rescale_continuous (hq : 0 < q) : Continuous (rescale (d := d) hq) :=
  continuous_pi fun i => (contract_continuous hq).comp (continuous_apply i)

theorem rescale_density (hq : 0 < q) :
    (uniform d).map (rescale hq) ≤ ENNReal.ofReal ((q : ℝ)^d) • uniform d := by
  let S : Fin d → Set unitInterval := fun _ => {x | x.val ≤ (q : ℝ)⁻¹}
  have hm := (contract_continuous hq).measurable
  haveI : IsProbabilityMeasure (interval.map (contract hq)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he : (uniform d).map (rescale hq) =
      ENNReal.ofReal ((q : ℝ)^d) • (uniform d).restrict (Set.univ.pi S) := by
    unfold uniform rescale
    rw [Measure.pi_map_pi (f := fun _ => contract hq) (fun _ => hm.aemeasurable),
      Measure.restrict_pi_pi]
    apply Measure.pi_eq
    intro s hs
    rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,ENNReal.ofReal_pow (by positivity)]
    simp_rw [Measure.restrict_apply (hs _),Measure.map_apply hm (hs _),contract_interval,
      Finset.prod_mul_distrib]
    simp
  rw [he]
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self s) _

theorem basis_rescale (hq : 0 < q) (k : ℤ) (x : unitInterval) :
    basis 1 k (contract hq x) = basis q k x := by
  simp only [basis,contract,Nat.cast_one,div_one]
  split_ifs <;> ring_nf

theorem fullFeatures_rescale (hq : 0 < q) (j : Fin m ↪ (Fin d → ℤ)) (θ : E m) (x : Box d) :
    ⟪(fullFeatures j).v (rescale hq x),θ⟫ =
      ∑ r, θ r * ∏ i, basis q (j r i) (x i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
  simp [fullFeatures,fullMode,rescale,basis_rescale]

theorem polynomials_norm (hq : 0 < q) {α R : ℝ} (hα : 0 ≤ α)
    {g : Lp ℝ 2 (uniform d)} (hg : g ∈ polynomials d q α R) :
    ‖g‖^2 ≤ (q : ℝ)^d * R^2 := by
  obtain ⟨m,j,θ,f,hθ,hf,rfl⟩ := hg
  let V := fullFeatures j
  have hn : ‖θ‖^2 ≤ R^2 := by
    refine le_trans ?_ hθ
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Real.norm_eq_abs,sq_abs]
    exact le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_rpow (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hα)
  have he : ‖f.toLp‖^2 =
      ∫ x, ⟪V.v x,θ⟫^2 ∂(uniform d).map (rescale hq) := by
    rw [real_l2_norm_sq, integral_map (rescale_continuous hq).measurable.aemeasurable
      (show AEStronglyMeasurable (fun x => ⟪V.v x,θ⟫^2) _ from
        ((FeatureRegression.model_measurable _ V.measurable θ).pow_const 2).aestronglyMeasurable)]
    apply integral_congr_ae
    filter_upwards [f.memLp.coeFn_toLp] with x hx
    rw [show f.toLp x = f.eval x from hx, hf, fullFeatures_rescale]
  have hi := ((V.memLp.inner_const (𝕜 := ℝ) θ).smul_measure
    (c := ENNReal.ofReal ((q : ℝ)^d)) ENNReal.ofReal_ne_top).integrable_sq
  have h := integral_mono_measure (rescale_density hq) (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), V.energy, smul_eq_mul] at h
  rw [he]
  exact h.trans (mul_le_mul_of_nonneg_left hn (by positivity))

theorem ball_norm (hq : 0 < q) {α R : ℝ} (hα : 0 ≤ α)
    {f : RegressionFunction (uniform d)} (hf : f ∈ ball d q α R) :
    ‖f.toLp‖^2 ≤ (q : ℝ)^d * R^2 := by
  have hs : polynomials d q α R ⊆ {g | ‖g‖^2 ≤ (q : ℝ)^d * R^2} :=
    fun _ hg => polynomials_norm hq hα hg
  exact closure_minimal hs (isClosed_le (continuous_norm.pow 2) continuous_const) hf.2

theorem periodic_norm {α R : ℝ} (hα : 0 ≤ α)
    {f : RegressionFunction (uniform d)} (hf : f ∈ ball d 1 α R) : ‖f.toLp‖^2 ≤ R^2 := by
  simpa using ball_norm (by decide : 0 < 1) hα hf

private def reflected (f : RegressionFunction (uniform d)) : RegressionFunction (uniform d) :=
  ⟨-f.eval, f.measurable.neg, f.memLp.neg⟩

private theorem reflected_toLp (f : RegressionFunction (uniform d)) :
    (reflected f).toLp = -f.toLp := by
  apply Lp.ext
  filter_upwards [(reflected f).memLp.coeFn_toLp, Lp.coeFn_neg f.toLp,
    f.memLp.coeFn_toLp] with x h₁ h₂ h₃
  exact h₁.trans ((congrArg Neg.neg h₃.symm).trans h₂.symm)

theorem polynomials_neg (d q : ℕ) (α R : ℝ) :
    Set.MapsTo Neg.neg (polynomials d q α R) (polynomials d q α R) := by
  rintro _ ⟨m,j,θ,f,hθ,hf,rfl⟩
  refine ⟨m,j,-θ,reflected f,?_,fun x => ?_,(reflected_toLp _).symm⟩
  · simpa using hθ
  · simp [reflected,hf,Finset.sum_neg_distrib]

theorem ball_symmetric (d q : ℕ) (α R : ℝ) :
    ∀ f ∈ ball d q α R, ∃ g ∈ ball d q α R, g.toLp = -f.toLp := by
  intro f hf
  refine ⟨reflected f,⟨fun h => (hf.1 h).neg,?_⟩,reflected_toLp _⟩
  rw [reflected_toLp]
  exact ((polynomials_neg _ _ _ _).closure continuous_neg) hf.2

private def firstSine (q : ℕ) (x : Box 1) := basis q (-1) (x 0)

private theorem firstSine_continuous : Continuous (firstSine q) :=
  (basis_continuous _ _).comp (continuous_apply _)

private theorem firstSine_pos (hq : 2 ≤ q) :
    0 < ∫ x, firstSine q x ∂uniform 1 := by
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := by linarith
  let a := 2 * (1 / (q : ℝ))
  have hap : 0 < a := by unfold a; positivity
  have ha : a ≤ 1 := by rw [show a = 2 / (q : ℝ) by unfold a; ring]; exact (div_le_one hqp).mpr hq'
  have he (x : Box 1) : firstSine q x = √2 * Real.sin (a * Real.pi * (x 0).val) := by
    norm_num [firstSine,basis,a]
  have hle (x : Box 1) : a * Real.pi * (x 0).val ≤ Real.pi * (x 0).val :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left Real.pi_pos.le ha) (x 0).property.1
  have hn : 0 ≤ firstSine q := by
    intro x
    rw [he]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (mul_nonneg hap.le Real.pi_pos.le) (x 0).property.1)
      ((hle x).trans (mul_le_of_le_one_right Real.pi_pos.le (x 0).property.2)))
  rw [integral_pos_iff_support_of_nonneg hn
    (firstSine_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hl : MeasurePreserving (fun x : Box 1 => (x 0).val) (uniform 1)
      (volume.restrict unitInterval) :=
    (show MeasurePreserving (fun t : unitInterval => t.val) interval
      (volume.restrict unitInterval) from ⟨measurable_subtypeVal,
        map_comap_subtype_coe measurableSet_Icc _⟩).comp
      (measurePreserving_eval (fun _ : Fin 1 => interval) 0)
  refine lt_of_lt_of_le ?_ (measure_mono
    (show (fun x : Box 1 => (x 0).val) ⁻¹' Set.Ioo 0 1 ⊆ Function.support (firstSine q) from ?_))
  · rw [hl.measure_preimage measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self,
      Real.volume_Ioo]
    norm_num
  · intro x hx
    change 0 < (x 0).val ∧ (x 0).val < 1 at hx
    rw [Function.mem_support,he]
    exact (mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hx.1)
      ((hle x).trans_lt (mul_lt_of_lt_one_right Real.pi_pos hx.2)))).ne'

/-- With normalized measure on a larger torus, the restriction can
have L² norm strictly greater than the coefficient radius. A constant
and the first sine suffice for every finite smoothness. -/
theorem exists_above_radius (hq : 2 ≤ q) (α : ℝ) {R : ℝ} (hR : R ≠ 0) :
    ∃ f ∈ ball 1 q α R, R^2 < ‖f.toLp‖^2 := by
  let b := ∫ x, firstSine q x ∂uniform 1
  let W := weight (d := 1) q α (fun _ => -1)
  have hb : 0 < b := firstSine_pos hq
  have hw : 0 < W := by
    refine Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
  let a := b / W
  let D := 1 + a * b
  let c := R / √D
  have ha : 0 < a := div_pos hb hw
  have hd : 1 < D := lt_add_of_pos_right _ (mul_pos ha hb)
  have hdp : 0 < D := zero_lt_one.trans hd
  have hnorm : c^2 * D = R^2 := by
    rw [show c = R / √D from rfl,div_pow, Real.sq_sqrt hdp.le,div_mul_cancel₀ _ hdp.ne']
  let v (x : Box 1) := c + (c * a) * firstSine q x
  have hv : Continuous v :=
    continuous_const.add (continuous_const.mul firstSine_continuous)
  let f : RegressionFunction (uniform 1) :=
    ⟨v,hv.measurable,hv.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  refine ⟨f,⟨fun _ => hv,subset_closure ?_⟩,?_⟩
  · let j : Fin 2 ↪ (Fin 1 → ℤ) := ⟨![fun _ => 0,fun _ => -1], by
      intro i l he
      have hh := congrFun he 0
      fin_cases i <;> fin_cases l <;> first | rfl | norm_num at hh⟩
    let θ : E 2 := WithLp.toLp 2 ![c,c*a]
    refine ⟨2,j,θ,f,?_,fun x => ?_,rfl⟩
    · have h₀ : weight q α (j 0) = 1 := by
        rw [show j 0 = fun _ => 0 from rfl]
        simp [weight]
      have h₁ : weight q α (j 1) = W := rfl
      rw [Fin.sum_univ_two,h₀,h₁]
      change 1 * c^2 + W * (c * a)^2 ≤ R^2
      have hw' : W * a = b := by unfold a; field_simp
      rw [← hnorm,show D = 1 + a * (W * a) by rw [hw']]
      exact le_of_eq (by ring)
    · rw [Fin.sum_univ_two,Fintype.prod_unique,Fintype.prod_unique]
      change c + c * a * firstSine q x = c * basis q 0 (x 0) + c * a * firstSine q x
      simp [basis]
  · have hi : Integrable (firstSine q) (uniform 1) :=
      firstSine_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm : (∫ x, f.eval x ∂uniform 1) = c * D := by
      change (∫ x, c + c * a * firstSine q x ∂uniform 1) = _
      rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,
        integral_const_mul]
      change c + c * a * b = c * (1 + a * b)
      ring
    have hsq := sq_integral_le_integral_sq f.memLp
    rw [hm, mul_pow,pow_two D,← mul_assoc,hnorm] at hsq
    have he : ‖f.toLp‖^2 = ∫ x, (f.eval x)^2 ∂uniform 1 := by
      rw [real_l2_norm_sq]
      exact integral_congr_ae (f.memLp.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h)
    rw [he]
    exact lt_of_lt_of_le (lt_mul_of_one_lt_right (sq_pos_of_ne_zero hR) hd) hsq

end Sobolev
end FormalDP
end
