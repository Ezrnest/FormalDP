import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import FormalDP.LinearAlgebra.Euclidean
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Analysis / Lp

Jointly measurable representatives and product maps support differentiation in L².
-/

section

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
/-- Squared L² norm is the integral of the squared representative. -/
theorem real_l2_norm_sq (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end FormalDP
end

end

section

/-! Jointly measurable representatives of measurable L² families. -/
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {μ : Measure X} [IsSeparable μ]

/-- Measurable countable selection gives jointly measurable representatives approximating
an L² family at a prescribed positive accuracy. -/
theorem l2Family_joint_approximation (F : T → Lp ℝ 2 μ) (hF : StronglyMeasurable F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ G : T → Lp ℝ 2 μ,
      Measurable (fun z : T × X => G z.1 z.2) ∧ ∀ t, dist (G t) (F t) < ε := by
  classical
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  borelize ↥(Lp ℝ 2 μ)
  obtain ⟨u, hu⟩ := exists_dense_seq ↥(Lp ℝ 2 μ)
  have hex : ∀ t, ∃ k, dist (u k) (F t) < ε := fun t =>
    by simpa only [dist_comm] using (Metric.denseRange_iff.mp hu) (F t) ε hε
  let k : T → ℕ := fun t => Nat.find (hex t)
  have hk : Measurable k := measurable_find hex fun j =>
    measurableSet_lt (measurable_const.dist hF.measurable) measurable_const
  refine ⟨fun t => u (k t), ?_, fun t => Nat.find_spec (hex t)⟩
  have hujoint : Measurable (fun z : ℕ × X => u z.1 z.2) :=
    measurable_from_prod_countable_right fun j => (Lp.stronglyMeasurable (u j)).measurable
  exact hujoint.comp ((hk.comp measurable_fst).prodMk measurable_snd)

omit [IsSeparable μ] in
/-- Geometrically accurate L² approximations converge almost everywhere along the full
sequence, so their measurable real liminf is a representative of the target. -/
theorem l2_fast_liminf_ae [IsFiniteMeasure μ] (G : ℕ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ)
    (hG : ∀ n, dist (G n) f < (1 / 2 : ℝ)^n) :
    (fun x => liminf (fun n => G n x) atTop) =ᵐ[μ] (fun x => f x) := by
  have hc : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm ((fun x => G n x) - (fun x => G m x)) 2 μ <
        (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)^N := by
    intro N n m hn hm
    have hn' : (1 / 2 : ℝ)^n ≤ (1 / 2 : ℝ)^N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hm' : (1 / 2 : ℝ)^m ≤ (1 / 2 : ℝ)^N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hd : dist (G n) (G m) < 2 * (1 / 2 : ℝ)^N := by
      calc
        _ ≤ dist (G n) f + dist (G m) f := dist_triangle_right _ _ _
        _ < (1 / 2 : ℝ)^n + (1 / 2 : ℝ)^m := add_lt_add (hG n) (hG m)
        _ ≤ 2 * (1 / 2 : ℝ)^N := by linarith
    rw [← Lp.edist_def, edist_dist]
    convert (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd using 1; simp [ENNReal.inv_pow]
  have hsum : ∑' n : ℕ, (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)^n ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    norm_num
  have ha := Lp.ae_tendsto_of_cauchy_eLpNorm
    (fun n => (Lp.stronglyMeasurable (G n)).aestronglyMeasurable) (p := 2) (by norm_num) hsum hc
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop
      (𝓝 (liminf (fun n => G n x) atTop)) := by
    filter_upwards [ha] with x hx
    obtain ⟨l, hl⟩ := hx
    rwa [hl.liminf_eq]
  have ht : Tendsto G atTop (𝓝 f) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hG n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun n => (Lp.stronglyMeasurable (G n)).aestronglyMeasurable) hlim)
    (tendstoInMeasure_of_tendsto_Lp ht)

/-- Every strongly measurable L² family over a finite separable reference measure admits
one jointly measurable representative, with agreement for every parameter separately. -/
theorem l2Family_exists_joint_representative [IsFiniteMeasure μ]
    (F : T → Lp ℝ 2 μ) (hF : StronglyMeasurable F) :
    ∃ f : T → X → ℝ, Measurable (fun z : T × X => f z.1 z.2) ∧
      ∀ t, f t =ᵐ[μ] (fun x => F t x) := by
  choose G hm hG using fun n : ℕ =>
    l2Family_joint_approximation F hF ((1 / 2 : ℝ)^n) (pow_pos (by norm_num) n)
  refine ⟨fun t x => liminf (fun n => G n t x) atTop, ?_, ?_⟩
  · exact Measurable.liminf hm
  · intro t
    exact l2_fast_liminf_ae (fun n => G n t) (F t) (fun n => hG n t)
end FormalDP
end

end

section

/-! Continuous multiplication of L² functions on separate sample spaces,
for the DQM product rule in `lem:markov-dqm`. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [SFinite μ] [SFinite ν] in
theorem memLp_product (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    MemLp (fun z : X × Y => f z.1 * g z.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq
    ((Lp.aestronglyMeasurable f).aemeasurable.comp_fst.fun_mul
      (Lp.aestronglyMeasurable g).aemeasurable.comp_snd).aestronglyMeasurable).mpr
  simpa only [mul_pow] using (Lp.memLp f).integrable_sq.mul_prod (Lp.memLp g).integrable_sq

def l2Product (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) : Lp ℝ 2 (μ.prod ν) :=
  (memLp_product f g).toLp (fun z => f z.1 * g z.2)

omit [SFinite μ] [SFinite ν] in
theorem l2Product_coe (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    l2Product f g =ᵐ[μ.prod ν] (fun z => f z.1 * g z.2) :=
  (memLp_product f g).coeFn_toLp

theorem l2Product_norm (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    ‖l2Product f g‖ = ‖f‖ * ‖g‖ := by
  have hs (a : Lp ℝ 2 μ) : ‖a‖ ^ 2 = ∫ x, a x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have ht (a : Lp ℝ 2 ν) : ‖a‖ ^ 2 = ∫ x, a x ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have he : ‖l2Product f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, hs, ht,
      ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards [l2Product_coe f g] with z hz
    rw [hz]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow]
  nlinarith [norm_nonneg (l2Product f g), norm_nonneg f, norm_nonneg g,
    mul_nonneg (norm_nonneg f) (norm_nonneg g)]

omit [SFinite μ] [SFinite ν] in
theorem l2Product_add_left (f k : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    l2Product (f + k) g = l2Product f g + l2Product k g := by
  apply Lp.ext
  filter_upwards [l2Product_coe (f + k) g, l2Product_coe f g, l2Product_coe k g,
    Lp.coeFn_add (l2Product f g) (l2Product k g),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_add f k)] with z h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  rw [h1, h4, h2, h3, h5, add_mul]

omit [SFinite μ] [SFinite ν] in
theorem l2Product_add_right (f : Lp ℝ 2 μ) (g k : Lp ℝ 2 ν) :
    l2Product f (g + k) = l2Product f g + l2Product f k := by
  apply Lp.ext
  filter_upwards [l2Product_coe f (g + k), l2Product_coe f g, l2Product_coe f k,
    Lp.coeFn_add (l2Product f g) (l2Product f k),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Lp.coeFn_add g k)] with z h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  rw [h1, h4, h2, h3, h5, mul_add]

omit [SFinite μ] [SFinite ν] in
theorem l2Product_smul_left (r : ℝ) (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    l2Product (r • f) g = r • l2Product f g := by
  apply Lp.ext
  filter_upwards [l2Product_coe (r • f) g, l2Product_coe f g,
    Lp.coeFn_smul r (l2Product f g),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_smul r f)] with z h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h3 h4
  rw [h1, h3, h2, h4, mul_assoc]

omit [SFinite μ] [SFinite ν] in
theorem l2Product_smul_right (r : ℝ) (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    l2Product f (r • g) = r • l2Product f g := by
  apply Lp.ext
  filter_upwards [l2Product_coe f (r • g), l2Product_coe f g,
    Lp.coeFn_smul r (l2Product f g),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Lp.coeFn_smul r g)] with z h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h3 h4
  rw [h1, h3, h2, h4, mul_left_comm]

/-- Tensoring scalar L² functions is a bounded bilinear operation of norm at most one. -/
def l2ProductCLM : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 (μ.prod ν) :=
  (LinearMap.mk₂ ℝ l2Product l2Product_add_left l2Product_smul_left
    l2Product_add_right l2Product_smul_right).mkContinuous₂ 1
      (fun f g => by simp [l2Product_norm])

theorem l2ProductCLM_apply (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    l2ProductCLM f g = l2Product f g := rfl

/-- The L² product rule used for square-root density maps. -/
theorem l2Product_hasFDerivAt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → Lp ℝ 2 μ} {G : H → Lp ℝ 2 ν}
    {A : H →L[ℝ] Lp ℝ 2 μ} {B : H →L[ℝ] Lp ℝ 2 ν} {θ : H}
    (hF : HasFDerivAt F A θ) (hG : HasFDerivAt G B θ) :
    HasFDerivAt (fun t => l2Product (F t) (G t))
      (l2ProductCLM.precompR H (F θ) B + l2ProductCLM.precompL H A (G θ)) θ :=
  l2ProductCLM.hasFDerivAt_of_bilinear hF hG

end FormalDP
end

end

section

/-! Shared coordinate expansion for scalar Lᵖ-valued derivatives. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℕ}

/-- Coordinate formulas for a scalar Lᵖ-valued operator extend to every Euclidean direction. -/
theorem lpDerivative_apply_ae {q : ENNReal} [Fact (1 ≤ q)] (D : E p →L[ℝ] Lp ℝ q ν) (v : Y → E p)
    (hc : ∀ i : Fin p, D (EuclideanSpace.basisFun (Fin p) ℝ i) =ᵐ[ν] fun y => v y i)
    (h : E p) : D h =ᵐ[ν] fun y => ⟪v y, h⟫ := by
  have hd : D h = ∑ i : Fin p, h i • D (EuclideanSpace.basisFun (Fin p) ℝ i) := by
    calc
      _ = D (∑ i, (EuclideanSpace.basisFun (Fin p) ℝ).repr h i •
          EuclideanSpace.basisFun (Fin p) ℝ i) :=
        congrArg D ((EuclideanSpace.basisFun (Fin p) ℝ).sum_repr h).symm
      _ = _ := by simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr]
  rw [hd]
  have hs := fun i : Fin p => Lp.coeFn_smul (h i) (D (EuclideanSpace.basisFun (Fin p) ℝ i))
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : Fin p => h i • D (EuclideanSpace.basisFun (Fin p) ℝ i)),
    ae_all_iff.mpr hs, ae_all_iff.mpr hc] with y hsum hsm hc
  rw [hsum]
  simp_rw [hsm, Pi.smul_apply, smul_eq_mul, hc]
  simp [PiLp.inner_apply]


end FormalDP
end

end

noncomputable section
open MeasureTheory
namespace FormalDP
variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Finite coordinate functions have a canonical linear L² realization. -/
def finiteCountingL2 : (A → ℝ) →L[ℝ] Lp ℝ 2 (Measure.count : Measure A) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => ((SimpleFunc.ofFinite f).memLp_of_isFiniteMeasure 2 Measure.count).toLp f
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The L² realization represents the original coordinate function. -/
theorem finiteCountingL2_coe (f : A → ℝ) :
    (finiteCountingL2 f : A → ℝ) =ᵐ[Measure.count] f :=
  ((SimpleFunc.ofFinite f).memLp_of_isFiniteMeasure 2 Measure.count).coeFn_toLp

/-- Finite coordinate functions have a continuous linear L¹ realization. -/
def finiteCountingL1 : (A → ℝ) →L[ℝ] Lp ℝ 1 (Measure.count : Measure A) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => ((SimpleFunc.ofFinite f).memLp_of_isFiniteMeasure 1 Measure.count).toLp f
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The L¹ realization represents the same finite coordinate function. -/
theorem finiteCountingL1_coe (f : A → ℝ) :
    (finiteCountingL1 f : A → ℝ) =ᵐ[Measure.count] f :=
  ((SimpleFunc.ofFinite f).memLp_of_isFiniteMeasure 1 Measure.count).coeFn_toLp

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP

/-- Extend finitely many coordinates by zero on the natural-number sample space. -/
def initialSegmentExtension {n : ℕ} (f : Fin n → ℝ) (x : ℕ) : ℝ :=
  if h : x < n then f ⟨x, h⟩ else 0

theorem initialSegmentExtension_memLp {n : ℕ} (f : Fin n → ℝ) (r : ℝ≥0∞) :
    MemLp (initialSegmentExtension f) r (Measure.count : Measure ℕ) := by
  haveI : IsFiniteMeasure ((Measure.count : Measure ℕ).restrict (Set.Iio n)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hh : MemLp (initialSegmentExtension f) r ((Measure.count : Measure ℕ).restrict (Set.Iio n)) := by
    apply MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ i, ‖f i‖)
    apply Filter.Eventually.of_forall
    intro x
    unfold initialSegmentExtension
    split
    · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    · simp only [norm_zero]
      exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have he : (Set.Iio n).indicator (initialSegmentExtension f) = initialSegmentExtension f := by
    funext x
    by_cases hx : x < n <;> simp [Set.indicator, initialSegmentExtension, hx]
  rw [← he]
  exact (memLp_indicator_iff_restrict (measurableSet_lt measurable_id measurable_const).nullMeasurableSet).mpr hh

/-- A continuous linear realization of finite-support functions in counting Lp. -/
def initialSegmentCountingLp (n : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    (Fin n → ℝ) →L[ℝ] Lp ℝ r (Measure.count : Measure ℕ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => (initialSegmentExtension_memLp f r).toLp (initialSegmentExtension f)
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [(initialSegmentExtension_memLp (f+g) r).coeFn_toLp,
        Lp.coeFn_add ((initialSegmentExtension_memLp f r).toLp _) ((initialSegmentExtension_memLp g r).toLp _),
        (initialSegmentExtension_memLp f r).coeFn_toLp, (initialSegmentExtension_memLp g r).coeFn_toLp] with x hfg ha hf hg
      rw [hfg, ha]
      simp only [Pi.add_apply, hf, hg]
      unfold initialSegmentExtension
      split <;> simp
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [(initialSegmentExtension_memLp (c • f) r).coeFn_toLp,
        Lp.coeFn_smul c ((initialSegmentExtension_memLp f r).toLp _),
        (initialSegmentExtension_memLp f r).coeFn_toLp] with x hcf hc hf
      simp only [RingHom.id_apply]
      rw [hcf, hc]
      change _ = c * _
      rw [hf]
      unfold initialSegmentExtension
      split <;> simp }

theorem initialSegmentCountingLp_coe {n : ℕ} (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : Fin n → ℝ) :
    (initialSegmentCountingLp n r f : ℕ → ℝ) =ᵐ[Measure.count] initialSegmentExtension f :=
  (initialSegmentExtension_memLp f r).coeFn_toLp

end FormalDP
end

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
/-- The L¹ derivative agrees with any pointwise
scalar derivative of representatives under an arbitrary reference measure.
No domination of difference quotients or finite-measure assumption is needed. -/
theorem l1_derivative_eq_pointwise (F : ℝ → Lp ℝ 1 μ) (D : Lp ℝ 1 μ)
    (f : ℝ → X → ℝ) (g : X → ℝ) (hF : HasDerivAt F D 0)
    (hrep : ∀ t, F t =ᵐ[μ] f t)
    (hf : ∀ᵐ x ∂μ, HasDerivAt (fun t => f t x) (g x) 0) : D =ᵐ[μ] g := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => (by change 1 / ((n : ℝ)+1) ≠ 0; positivity)
  let Q : ℕ → Lp ℝ 1 μ := fun n => (t n)⁻¹ • (F (t n)-F 0)
  have hQ : Tendsto Q atTop (𝓝 D) := by
    simpa only [zero_add, Function.comp_def] using hF.tendsto_slope_zero.comp ht
  have he (n : ℕ) : Q n =ᵐ[μ] fun x => (t n)⁻¹ * (f (t n) x-f 0 x) := by
    filter_upwards [Lp.coeFn_smul ((t n)⁻¹) (F (t n)-F 0),
      Lp.coeFn_sub (F (t n)) (F 0), hrep (t n), hrep 0] with x hs hd hr hz
    change ((t n)⁻¹ • (F (t n)-F 0) : Lp ℝ 1 μ) x = _
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, hd, Pi.sub_apply, hr, hz]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Q n x) atTop (𝓝 (g x)) := by
    filter_upwards [ae_all_iff.mpr he, hf] with x hx hd
    simp_rw [hx]
    simpa only [zero_add, smul_eq_mul, Function.comp_def] using hd.tendsto_slope_zero.comp ht
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae
  filter_upwards [hae, hlim] with x hx hg
  exact tendsto_nhds_unique hx (hg.comp hns.tendsto_atTop)

end FormalDP
end

noncomputable section
open MeasureTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [SFinite μ] in
/-- Fiberwise square integrability and an integrable conditional second moment give joint L². -/
theorem memLp_two_prod_of_fibers (f : X × Y → ℝ)
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hfy : ∀ᵐ x ∂μ, MemLp (fun y => f (x,y)) 2 ν)
    (hi : Integrable (fun x => ∫ y, f (x,y)^2 ∂ν) μ) :
    MemLp f 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq hf).mpr
  apply (integrable_prod_iff (hf.pow 2)).mpr
  refine ⟨hfy.mono (fun _ h => h.integrable_sq), ?_⟩
  simpa only [Pi.pow_apply, norm_pow, Real.norm_eq_abs, sq_abs] using hi

/-- The joint L² norm is the integral of the conditional squared norms. -/
theorem l2_norm_sq_prod (F : Lp ℝ 2 (μ.prod ν))
    (f : X × Y → ℝ) (hf : F =ᵐ[μ.prod ν] f) :
    ‖F‖^2 = ∫ x, ∫ y, f (x,y)^2 ∂ν ∂μ := by
  rw [real_l2_norm_sq]
  have hi := (Lp.memLp F).integrable_sq
  have he : (fun z => F z ^ 2) =ᵐ[μ.prod ν] fun z => f z ^ 2 := hf.fun_comp (· ^ 2)
  rw [integral_congr_ae he, integral_prod _ (hi.congr he)]
end FormalDP

open Filter
open scoped Topology
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p : ℕ}
/-- A conditional L² derivative lifts to the joint L² space when its normalized
remainder has an integrable squared envelope in the design variable. -/
theorem hasFDerivAt_l2_of_fiber_remainders
    (F : E p → Lp ℝ 2 (μ.prod ν)) (D : E p →L[ℝ] Lp ℝ 2 (μ.prod ν)) (θ : E p)
    (f : E p → X → Lp ℝ 2 ν) (d : X → E p →L[ℝ] Lp ℝ 2 ν)
    (hf : ∀ᵐ x ∂μ, HasFDerivAt (fun t => f t x) (d x) θ)
    (he : ∀ h, ‖F (θ+h)-F θ-D h‖^2 = ∫ x, ‖f (θ+h) x-f θ x-d x h‖^2 ∂μ)
    (hm : ∀ h, AEStronglyMeasurable (fun x => ‖f (θ+h) x-f θ x-d x h‖^2) μ)
    (C : X → ℝ) (hC : Integrable C μ)
    (hb : ∀ᶠ h : E p in 𝓝 0, ∀ᵐ x ∂μ,
      ‖f (θ+h) x-f θ x-d x h‖^2 / ‖h‖^2 ≤ C x) :
    HasFDerivAt F D θ := by
  have ht : ∀ᵐ x ∂μ, Tendsto (fun h : E p =>
      ‖f (θ+h) x-f θ x-d x h‖^2 / ‖h‖^2) (𝓝 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [hf] with x hx
    have hh := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hx).norm_left.norm_right.pow (by norm_num : 0 < (2 : ℕ))
    exact hh.tendsto_div_nhds_zero
  have hlim := tendsto_integral_filter_of_dominated_convergence C
    (Eventually.of_forall (fun h => by simpa only [div_eq_mul_inv] using (hm h).mul_const (‖h‖^2)⁻¹))
    (hb.mono fun h hh => hh.mono fun x hx => by
      rwa [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]) hC ht
  simp only [integral_zero, integral_div, ← he] at hlim
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have ho : (fun h => ‖F (θ+h)-F θ-D h‖^2) =o[𝓝 (0 : E p)] (fun h => ‖h‖^2) := by
    apply Asymptotics.isLittleO_of_tendsto _ hlim
    intro h hh
    have hz : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
    simp [hz]
  exact (ho.of_pow (by norm_num : (2 : ℕ) ≠ 0)).of_norm_left.of_norm_right
end FormalDP

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X} {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- Restriction of the reference measure is a linear contraction on Lp. -/
def lpRestrict (s : Set X) : Lp F r μ →L[ℝ] Lp F r (μ.restrict s) :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).restrict s).toLp f
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f+g)).restrict s),
          Lp.coeFn_add (((Lp.memLp f).restrict s).toLp f)
            (((Lp.memLp g).restrict s).toLp g),
          MemLp.coeFn_toLp ((Lp.memLp f).restrict s),
          MemLp.coeFn_toLp ((Lp.memLp g).restrict s),
          ae_restrict_of_ae (Lp.coeFn_add f g)] with x hsum hadd hf hg hfg
        simp only [hsum, hadd, Pi.add_apply, hf, hg, hfg]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).restrict s),
          Lp.coeFn_smul c (((Lp.memLp f).restrict s).toLp f),
          MemLp.coeFn_toLp ((Lp.memLp f).restrict s),
          ae_restrict_of_ae (Lp.coeFn_smul c f)] with x hcf hsm hf hcf'
        simp only [hcf, hsm, Pi.smul_apply, hf, hcf', RingHom.id_apply] }
    1 (fun f => by
      change ‖((Lp.memLp f).restrict s).toLp f‖ ≤ 1 * ‖f‖
      rw [Lp.norm_toLp, one_mul, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure f Measure.restrict_le_self))

theorem lpRestrict_coe (s : Set X) (f : Lp F r μ) :
    lpRestrict s f =ᵐ[μ.restrict s] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).restrict s)

theorem lpRestrict_norm_le (s : Set X) (f : Lp F r μ) :
    ‖lpRestrict s f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).restrict s).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure f Measure.restrict_le_self)
end FormalDP

noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology
namespace FormalDP
variable {X F T : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X} {r : ℝ≥0∞} [Fact (1 ≤ r)]
  [TopologicalSpace T] [SeparableSpace T] [Nonempty T]

/-- A continuous family in finite-exponent Lp, indexed by a nonempty separable
space, has a common sigma-finite reference support. The support is independent
of the parameter, and each original representative vanishes outside it a.e. -/
theorem continuousLpFamily_exists_sigmaFinite_support
    (hr : r ≠ ∞) (f : T → Lp F r μ) (hf : Continuous f) :
    ∃ s : Set X, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧
      ∀ t, f t =ᵐ[μ.restrict sᶜ] 0 := by
  let d := TopologicalSpace.denseSeq T
  have hex (n : ℕ) := ((Lp.memLp (f (d n))).aefinStronglyMeasurable hr).exists_set_sigmaFinite
  choose s hs hz hσ using hex
  letI (n : ℕ) : SigmaFinite (μ.restrict (s n)) := hσ n
  let S : Set X := ⋃ n, s n
  have hS : MeasurableSet S := MeasurableSet.iUnion hs
  have hSσ : SigmaFinite (μ.restrict S) := by
    let a : ℕ × ℕ → Set X := fun ij => Sᶜ ∪
      (spanningSets (μ.restrict (s ij.1)) ij.2 ∩ s ij.1)
    suffices (μ.restrict S).FiniteSpanningSetsIn (Set.range a) from this.sigmaFinite
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    refine ⟨fun n => a (e n), fun _ => by simp, fun n => ?_, ?_⟩
    · simp only [Nat.pairEquiv_symm_apply, measure_union_lt_top_iff, a, e]
      rw [Measure.restrict_apply' hS, Set.compl_inter_self, Measure.restrict_apply' hS]
      simp only [measure_empty, ENNReal.zero_lt_top, true_and]
      refine (measure_mono Set.inter_subset_left).trans_lt ?_
      rw [← Measure.restrict_apply' (hs _)]
      exact measure_spanningSets_lt_top _ _
    · simp only [Nat.pairEquiv_symm_apply, a, e]
      rw [← Set.union_iUnion]
      suffices ⋃ n, (spanningSets (μ.restrict (s (Nat.unpair n).1)) n.unpair.2
          ∩ s n.unpair.1) = S by rw [this, Set.compl_union_self]
      calc
        _ = ⋃ n, ⋃ m, (spanningSets (μ.restrict (s n)) m ∩ s n) :=
          Set.iUnion_unpair (fun n m => spanningSets (μ.restrict (s n)) m ∩ s n)
        _ = S := by
          apply Set.iUnion_congr
          intro n
          rw [← Set.iUnion_inter, iUnion_spanningSets, Set.univ_inter]
  have hd (n : ℕ) : lpRestrict Sᶜ (f (d n)) = 0 := by
    apply Lp.ext
    refine (lpRestrict_coe Sᶜ (f (d n))).trans ?_
    have hsub : μ.restrict Sᶜ ≤ μ.restrict (s n)ᶜ :=
      Measure.restrict_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion s n)) le_rfl
    have hzS : f (d n) =ᵐ[μ.restrict Sᶜ] 0 := ae_mono hsub (hz n)
    exact hzS.trans (Lp.coeFn_zero (E := F) (p := r) (μ := μ.restrict Sᶜ)).symm
  have hall : ∀ t, lpRestrict Sᶜ (f t) = 0 := by
    have he := (TopologicalSpace.denseRange_denseSeq T).equalizer
      ((lpRestrict Sᶜ).continuous.comp hf) continuous_const (funext hd)
    exact congrFun he
  refine ⟨S, hS, hSσ, fun t => ?_⟩
  have he := lpRestrict_coe Sᶜ (f t)
  rw [hall t] at he
  exact he.symm.trans (Lp.coeFn_zero (E := F) (p := r) (μ := μ.restrict Sᶜ))
end FormalDP


noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A differentiable nonnegative L² map has zero derivative where its
whole value is zero. No pointwise parameter derivatives are assumed. -/
theorem l2_hasFDerivAt_eq_zero_of_nonneg
    {F : V → Lp ℝ 2 μ} {A : V →L[ℝ] Lp ℝ 2 μ} {θ : V}
    (hA : HasFDerivAt F A θ) (hz : F θ = 0)
    (hF : ∀ᶠ t in 𝓝 θ, ∀ᵐ x ∂μ, 0 ≤ F t x) : A = 0 := by
  have hpair (g : Lp ℝ 2 μ) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) :
      (innerSL ℝ g).comp A = 0 := by
    have hm : IsLocalMin (fun t => ⟪g, F t⟫) θ := by
      filter_upwards [hF] with t ht
      rw [hz, inner_zero_right]
      rw [L2.inner_def]
      exact integral_nonneg_of_ae (hg.and ht |>.mono fun x hx => by
        simpa only [Real.inner_apply, Pi.zero_apply] using mul_nonneg hx.1 hx.2)
    exact hm.hasFDerivAt_eq_zero ((innerSL ℝ g).hasFDerivAt.comp θ hA)
  apply ContinuousLinearMap.ext
  intro h
  let v := A h
  have hp : ⟪Lp.posPart v, v⟫ = 0 := by
    have he := DFunLike.congr_fun (hpair (Lp.posPart v)
      ((Lp.coeFn_posPart v).mono fun x hx => hx ▸ le_max_right _ _)) h
    exact he
  have hn : ⟪Lp.negPart v, v⟫ = 0 := by
    have he := DFunLike.congr_fun (hpair (Lp.negPart v)
      ((Lp.coeFn_negPart_eq_max v).mono fun x hx => hx ▸ le_max_right _ _)) h
    exact he
  have hv : Lp.posPart v - Lp.negPart v = v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Lp.posPart v) (Lp.negPart v),
      Lp.coeFn_posPart v, Lp.coeFn_negPart_eq_max v] with x hs hp hn
    simp only [hs, Pi.sub_apply, hp, hn]
    by_cases hx : 0 ≤ v x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))]
  have hself : ⟪v, v⟫ = 0 := by
    rw [← hv, inner_sub_left, hv, hp, hn, sub_self]
  exact inner_self_eq_zero.mp hself

/-- On the zero set of a nonnegative L² map, every tangent vanishes a.e.
This derives the support condition needed for score quotients. -/
theorem l2_hasFDerivAt_zero_on_zero
    {F : V → Lp ℝ 2 μ} {A : V →L[ℝ] Lp ℝ 2 μ} {θ : V}
    (hA : HasFDerivAt F A θ)
    (hF : ∀ᶠ t in 𝓝 θ, ∀ᵐ x ∂μ, 0 ≤ F t x) (h : V) :
    ∀ᵐ x ∂μ, F θ x = 0 → A h x = 0 := by
  let S := {x | F θ x = 0}
  have hS : MeasurableSet S := (Lp.stronglyMeasurable (F θ)).measurable (measurableSet_singleton 0)
  have hz : lpRestrict S (F θ) = 0 := by
    apply Lp.ext
    filter_upwards [lpRestrict_coe S (F θ), ae_restrict_mem hS, Lp.coeFn_zero ℝ 2 (μ.restrict S)] with x hx hxs hzero
    exact hx.trans (hxs.trans hzero.symm)
  have hp : ∀ᶠ t in 𝓝 θ, ∀ᵐ x ∂μ.restrict S, 0 ≤ lpRestrict S (F t) x := by
    filter_upwards [hF] with t ht
    filter_upwards [lpRestrict_coe S (F t), ae_restrict_of_ae ht] with x hx hp
    simpa only [hx] using hp
  have he := l2_hasFDerivAt_eq_zero_of_nonneg
    ((lpRestrict S).hasFDerivAt.comp θ hA) hz hp
  have hav : ∀ᵐ x ∂μ.restrict S, A h x = 0 := by
    have hv : lpRestrict S (A h) = 0 := DFunLike.congr_fun he h
    filter_upwards [lpRestrict_coe S (A h), Lp.coeFn_zero ℝ 2 (μ.restrict S)] with x hx hz
    rw [hv] at hx
    exact hx.symm.trans hz
  exact (ae_restrict_iff' hS).mp hav
end FormalDP
