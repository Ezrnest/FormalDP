import FormalDP.Statistics.Scores.TestDerivative
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import FormalDP.Statistics.Scores.Independent

/-!
# Product rule for scores defined by bounded tests

A directional derivative for every bounded measurable test implies
a uniform total variation estimate along that line by uniform boundedness.
This controls the mixed remainder of a product, without differentiating
a density of the product or imposing any local bound on its Fisher matrix.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction
namespace FormalDP
namespace HasTestScoreAt
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {p : ℕ} {θ : E p} {μ : E p → Measure X} {s : Score (μ θ) p}
    [∀ x, IsProbabilityMeasure (μ x)]

private theorem line_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (L : ℝ → V →L[ℝ] ℝ) (hL : ∀ t v, ‖L t v‖ ≤ ‖v‖)
    (hd : ∀ v, ∃ d, HasDerivAt (fun t => L t v) d 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t v, ‖L t v - L 0 v‖ ≤ B * ‖t‖ * ‖v‖ := by
  let T (t : ℝ) : V →L[ℝ] ℝ := t⁻¹ • (L t - L 0)
  have hb (v : V) : ∃ K : ℝ, ∀ t, ‖T t v‖ ≤ K := by
    obtain ⟨_,h⟩ := hd v
    obtain ⟨C,hC⟩ := h.isBigO_sub.bound
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hC
    refine ⟨max C ((‖v‖ + ‖v‖) / r), fun t => ?_⟩
    change ‖t⁻¹ • (L t v - L 0 v)‖ ≤ _
    rw [norm_smul, norm_inv]
    by_cases h : t = 0
    · simp only [h, norm_zero, inv_zero, zero_mul]
      exact le_max_of_le_right (by positivity)
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr h)]
    by_cases htr : ‖t‖ < r
    · have hlocal := hr' (show t ∈ Metric.ball (0 : ℝ) r by simpa using htr)
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg t))
      simpa only [Set.mem_setOf, sub_zero, mul_comm C] using hlocal
    · refine (norm_sub_le _ _).trans ((add_le_add (hL t v) (hL 0 v)).trans ?_)
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg t))
      rw [← mul_div_assoc, le_div_iff₀ hr, mul_comm _ r]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt htr) (by positivity)
  obtain ⟨B,hB⟩ := banach_steinhaus (g := T) hb
  refine ⟨B,(norm_nonneg _).trans (hB 0),?_⟩
  intro t v
  by_cases ht : t = 0
  · simp [ht]
  have hu := (T t).le_of_opNorm_le (hB t) v
  change ‖t⁻¹ • (L t v - L 0 v)‖ ≤ B * ‖v‖ at hu
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr ht)] at hu
  rwa [← mul_assoc, mul_comm ‖t‖] at hu

section Bounded
variable (X) [TopologicalSpace X]

/-- The subspace of measurable bounded continuous tests. We will apply
it with the discrete topology and the original measurable space. -/
private def tests : Submodule ℝ (X →ᵇ ℝ) where
  carrier := {f | Measurable f}
  zero_mem' := measurable_const
  add_mem' := fun {f g} hf hg => Measurable.add (f := f) (g := g) hf hg
  smul_mem' := fun c f hf => Measurable.const_smul (g := f) hf c

private theorem tests_closed : IsClosed (tests X : Set (X →ᵇ ℝ)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u f hu h
  change Measurable f
  apply measurable_of_tendsto_metrizable (f := fun n x => u n x) hu
  exact tendsto_pi_nhds.mpr fun x =>
    ((continuous_eval_const x).tendsto f).comp h

variable {X}

private theorem testIntegrable (ν : Measure X) [IsProbabilityMeasure ν] (f : tests X) :
    Integrable f.val ν :=
  (MemLp.of_bound (p := 2) (show Measurable f.val from f.property).aestronglyMeasurable
    ‖f.val‖ (Eventually.of_forall f.val.norm_coe_le_norm)).integrable (by norm_num)

private theorem testBound (ν : Measure X) [IsProbabilityMeasure ν] (f : tests X) :
    ‖∫ x, f.val x ∂ν‖ ≤ ‖f.val‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall f.val.norm_coe_le_norm)

private def expectation (ν : Measure X) [IsProbabilityMeasure ν] : tests X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f.val x ∂ν
      map_add' := fun f g => integral_add (testIntegrable ν f) (testIntegrable ν g)
      map_smul' := fun c f => integral_smul c f.val } 1
    (by intro f; rw [one_mul]; exact testBound ν f)

end Bounded

/-- Uniform in the bounded test and the step size, for each fixed
direction. The constant may depend on the base point and the direction. -/
theorem variation (hs : HasTestScoreAt μ θ s) (a : E p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ) (f : X → ℝ), Measurable f → ∀ C : ℝ, 0 ≤ C →
      (∀ x, ‖f x‖ ≤ C) →
      ‖(∫ x, f x ∂μ (θ + t • a)) - ∫ x, f x ∂μ θ‖ ≤ B * ‖t‖ * C := by
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  letI : CompleteSpace (tests X) := (tests_closed X).completeSpace_coe
  let L (t : ℝ) := expectation (μ (θ + t • a))
  have hd (f : tests X) : ∃ d, HasDerivAt (fun t => L t f) d 0 :=
    ⟨_, hs f.val f.property ‖f.val‖ f.val.norm_coe_le_norm a⟩
  obtain ⟨B,hn,hB⟩ := line_bound L (fun _ f => testBound _ f) hd
  refine ⟨B,hn,?_⟩
  intro t f hf C hC h
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfDiscrete f (C + C) fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (h x) (h y))
  let v : tests X := ⟨g, hf⟩
  have hv : ‖v‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h
  have hu := (hB t v).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  change ‖(∫ x, f x ∂μ (θ + t • a)) - ∫ x, f x ∂μ (θ + (0 : ℝ) • a)‖ ≤ _ at hu
  rwa [zero_smul, add_zero] at hu

private theorem diagonal_rule (F : E p → E p → ℝ) (a : E p)
    {r t K : ℝ} (h₁ : HasLineDerivAt ℝ (fun x => F x θ) r θ a)
    (h₂ : HasLineDerivAt ℝ (fun y => F θ y) t θ a)
    (he : ∀ u : ℝ, let x := θ + u • a
      ‖F x x - F x θ - (F θ x - F θ θ)‖ ≤ K * ‖u‖^2) :
    HasLineDerivAt ℝ (fun x => F x x) (r + t) θ a := by
  let R (u : ℝ) := let x := θ + u • a; F x x - F x θ - (F θ x - F θ θ)
  have h0 : R 0 = 0 := by simp [R]
  have hr : HasDerivAt R 0 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simp only [zero_add, h0, sub_zero]
    have ht : Tendsto (fun u : ℝ => K * ‖u‖) (𝓝[≠] 0) (𝓝 0) := by
      have hu : Tendsto (fun u : ℝ => u) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hu.norm.const_mul K
    apply squeeze_zero_norm' _ ht
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hu')]
    exact (he u).trans_eq (by ring)
  unfold HasLineDerivAt at h₁ h₂ ⊢
  have h := ((h₁.add h₂).sub_const (F θ θ)).add hr
  rw [add_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [] with u
  simp only [R, Pi.add_apply]
  ring

/-- The sum score on a pair of independent probability spaces. -/
def pairScore {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (s : Score P p) (w : Score Q p) : Score (P.prod Q) p where
  toFun z := s.toFun z.1 + w.toFun z.2
  memLp := (s.memLp.comp_fst Q).add (w.memLp.comp_snd P)
  centered := by
    rw [integral_add ((s.memLp.comp_fst Q).integrable (by norm_num))
      ((w.memLp.comp_snd P).integrable (by norm_num)), integral_fun_fst, integral_fun_snd,
      s.centered, w.centered]
    simp

/-- Product rule for independent experiments defined on arbitrary sample
spaces. The two laws may both depend on all coordinates of the parameter. -/
theorem prod {ν : E p → Measure Y} [∀ x, IsProbabilityMeasure (ν x)]
    {w : Score (ν θ) p} (hs : HasTestScoreAt μ θ s) (hw : HasTestScoreAt ν θ w) :
    HasTestScoreAt (fun x => (μ x).prod (ν x)) θ (pairScore s w) := by
  intro f hf C hC a
  let D := max C 0
  have hD (z : X × Y) : ‖f z‖ ≤ D := (hC z).trans (le_max_left _ _)
  have hd : 0 ≤ D := le_max_right _ _
  let F (x y : E p) := ∫ z, f z ∂(μ x).prod (ν y)
  let g (y : E p) (u : X) := ∫ v, f (u, v) ∂ν y
  let k (v : Y) := ∫ u, f (u, v) ∂μ θ
  have hg (y : E p) : Measurable (g y) := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hk : Measurable k := hf.stronglyMeasurable.integral_prod_left'.measurable
  have hg' (y : E p) (u : X) : ‖g y u‖ ≤ D := by
    simpa [g] using norm_integral_le_of_norm_le_const (μ := ν y)
      (Eventually.of_forall (fun v => hD (u,v)))
  have hk' (v : Y) : ‖k v‖ ≤ D := by
    simpa [k] using norm_integral_le_of_norm_le_const (μ := μ θ)
      (Eventually.of_forall (fun u => hD (u,v)))
  have hi (x y : E p) : MemLp f 2 ((μ x).prod (ν y)) :=
    MemLp.of_bound hf.aestronglyMeasurable D (Eventually.of_forall hD)
  have hm (x y : E p) : F x y = ∫ u, g y u ∂μ x :=
    integral_prod f ((hi x y).integrable (by norm_num))
  have hl (y : E p) : F θ y = ∫ v, k v ∂ν y :=
    integral_prod_symm f ((hi _ _).integrable (by norm_num))
  have hh : (∫ z, f z * ⟪(pairScore s w).toFun z, a⟫ ∂(μ θ).prod (ν θ)) =
      (∫ u, g θ u * ⟪s.toFun u, a⟫ ∂μ θ) + ∫ v, k v * ⟪w.toFun v, a⟫ ∂ν θ := by
    have h₁ := integrable_product_of_memLp_two (hi θ θ) ((s.memLp.inner_const a).comp_fst (ν θ))
    have h₂ := integrable_product_of_memLp_two (hi θ θ) ((w.memLp.inner_const a).comp_snd (μ θ))
    simp only [pairScore, inner_add_left, mul_add]
    rw [integral_add h₁ h₂, integral_prod _ h₁, integral_prod_symm _ h₂]
    simp only [integral_mul_const, g, k]
  rw [hh]
  obtain ⟨B,hB,hb⟩ := hs.variation a
  obtain ⟨A,hA,ha⟩ := hw.variation a
  apply diagonal_rule F a (K := B * A * D)
  · simp_rw [hm]
    exact hs _ (hg θ) _ (hg' θ) a
  · simp_rw [hl]
    exact hw _ hk _ hk' a
  intro t x
  have hgi (z y : E p) : Integrable (g y) (μ z) :=
    (MemLp.of_bound (p := 2) (hg y).aestronglyMeasurable D
      (Eventually.of_forall (hg' y))).integrable (by norm_num)
  have hz (u : X) : ‖g x u - g θ u‖ ≤ A * ‖t‖ * D :=
    ha t (fun v => f (u,v)) (hf.comp measurable_prodMk_left) D hd (fun v => hD (u,v))
  have hx := hb t (fun u => g x u - g θ u) ((hg x).sub (hg θ)) _ (by positivity) hz
  rw [integral_sub (hgi _ _) (hgi _ _), integral_sub (hgi _ _) (hgi _ _)] at hx
  simp only [hm]
  exact hx.trans_eq (by ring)


omit [∀ x, IsProbabilityMeasure (μ x)] in
/-- A fixed measurable equivalence transports a test score exactly. -/
theorem equiv {ν : E p → Measure Y} {w : Score (ν θ) p} (hs : HasTestScoreAt μ θ s)
    (e : X ≃ᵐ Y) (he : ∀ x, MeasurePreserving e (μ x) (ν x))
    (hw : ∀ z, w.toFun (e z) = s.toFun z) : HasTestScoreAt ν θ w := by
  intro f hf C hC a
  have hh (x : E p) := (he x).integral_comp' f
  simp_rw [← hh]
  rw [← (he θ).integral_comp' (fun y => f y * ⟪w.toFun y, a⟫)]
  simp only [hw]
  exact hs (f ∘ e) (hf.comp e.measurable) C (fun x => hC (e x)) a

universe u v

private def IndependentRule (θ : E p) (ι : Type u) [Fintype ι] :=
  ∀ (D : ι → Type v) [∀ i, MeasurableSpace (D i)]
    (P : (i : ι) → E p → Measure (D i)) [∀ i x, IsProbabilityMeasure (P i x)]
    (S : (i : ι) → Score (P i θ) p),
    (∀ i, HasTestScoreAt (P i) θ (S i)) →
      HasTestScoreAt (fun x => Measure.pi (fun i => P i x)) θ
        (independentScore (fun i => P i θ) S)

private theorem independent_rule (θ : E p) (ι : Type u) [Fintype ι] :
    IndependentRule.{u, v} θ ι := by
  refine Fintype.induction_empty_option (P := IndependentRule.{u, v} θ)
    (fun α β _ e ih => ?_) ?_ (fun γ _ ih => ?_) ι
  · letI := Fintype.ofEquiv _ e.symm
    intro D m P h S hS
    have hh := ih (fun i => D (e i)) (fun i => P (e i))
      (fun i => S (e i)) (fun i => hS (e i))
    apply hh.equiv (MeasurableEquiv.piCongrLeft D e)
      (fun x => measurePreserving_piCongrLeft (fun i => P i x) e)
    intro z
    unfold independentScore
    simp only [← e.sum_comp (fun j => (S j).toFun (MeasurableEquiv.piCongrLeft D e z j)),
      MeasurableEquiv.piCongrLeft_apply_apply]
  · intro D m P h S _ f _ C _ a
    let x₀ : ∀ i, D i := fun i => PEmpty.elim i
    have h0 (x : E p) : ∫ z, f z ∂Measure.pi (fun i => P i x) = f x₀ := by
      have he : f = fun _ => f x₀ := funext fun z => congrArg f (Subsingleton.elim _ _)
      calc
        _ = ∫ _, f x₀ ∂Measure.pi (fun i => P i x) := congrArg (integral _) he
        _ = f x₀ := by simp
    simp only [h0, independentScore, Fintype.sum_empty, inner_zero_left, mul_zero, integral_zero]
    exact hasDerivAt_const _ _
  · intro D m P h S hS
    have hh := ih (fun i => D (some i)) (fun i => P (some i))
      (fun i => S (some i)) (fun i => hS (some i))
    apply (hh.prod (hS none)).equiv (MeasurableEquiv.piOptionEquivProd D).symm
    · exact fun x => ⟨(MeasurableEquiv.piOptionEquivProd D).symm.measurable,
        Measure.pi_map_piOptionEquivProd (fun i => P i x)⟩
    · intro z
      simp only [pairScore, independentScore, Fintype.sum_option]
      rw [add_comm]
      rfl

/-- Finite independent observations, possibly nonidentical and on
different sample spaces. The empty product is included. -/
theorem independent {ι : Type u} [Fintype ι] {D : ι → Type v} [∀ i, MeasurableSpace (D i)]
    (P : (i : ι) → E p → Measure (D i)) [∀ i x, IsProbabilityMeasure (P i x)]
    (S : (i : ι) → Score (P i θ) p) (hS : ∀ i, HasTestScoreAt (P i) θ (S i)) :
    HasTestScoreAt (fun x => Measure.pi (fun i => P i x)) θ
      (independentScore (fun i => P i θ) S) :=
  independent_rule θ ι D P S hS


end HasTestScoreAt
end FormalDP
end
