import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectivePartition
import FormalDP.Statistics.Models.Categorical.Gaussian

/-!
# Finite-partition transport, including zero-mass cells

The coarsening maps of `eq:partition-risk-monotonicity` sum cell coordinates.
They are contractions for the half-L¹ profile metric, and transport the score
and Gaussian state using the same map of labels. This permits comparison of
global partition representatives that agree only almost everywhere.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace
namespace FormalDP

variable {d e p m : ℕ}

/-- Sum full cell masses over the fibres of a label map. -/
def dpCellMerge (f : Option (Fin d) → Option (Fin e)) :
    (Option (Fin d) → ℝ) →ₗ[ℝ] (Option (Fin e) → ℝ) where
  toFun x b := ∑ a, if f a = b then x a else 0
  map_add' x y := by
    funext b
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  map_smul' c x := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp

theorem dpCellMerge_sum (f : Option (Fin d) → Option (Fin e)) (x : Option (Fin d) → ℝ) :
    ∑ b, dpCellMerge f x b = ∑ a, x a := by
  change (∑ b, ∑ a, if f a = b then x a else 0) = _
  rw [Finset.sum_comm]
  simp

theorem dpCellMerge_halfNorm_le (f : Option (Fin d) → Option (Fin e))
    (x : Option (Fin d) → ℝ) : dpPartitionCellHalfNorm (dpCellMerge f x) ≤ dpPartitionCellHalfNorm x := by
  unfold dpPartitionCellHalfNorm
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc (∑ b, |dpCellMerge f x b|) ≤ ∑ b, ∑ a, |if f a = b then x a else 0| := by
        apply Finset.sum_le_sum
        intro b _
        change |∑ a, if f a = b then x a else 0| ≤ _
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, |x a| := by
      rw [Finset.sum_comm]
      simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

def dpZeroSumCellMerge (f : Option (Fin d) → Option (Fin e)) :
    dpZeroSumCells d →ₗ[ℝ] dpZeroSumCells e where
  toFun x := ⟨dpCellMerge f x.val, by
    rw [dpZeroSumCells_mem, dpCellMerge_sum]
    exact dpZeroSumCells_mem.mp x.property⟩
  map_add' x y := Subtype.ext ((dpCellMerge f).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((dpCellMerge f).map_smul c x.val)

def dpPartitionCellMapCore (f : Option (Fin d) → Option (Fin e)) :
    dpPartitionProfileSpace d →ₗ[ℝ] dpPartitionProfileSpace e :=
  (dpZeroSumCellsToTangent e).comp ((dpZeroSumCellMerge f).comp (dpPartitionRawCellCoordinate d))

theorem dpPartitionCellMapCore_norm_le (f : Option (Fin d) → Option (Fin e))
    (x : dpPartitionProfileSpace d) : ‖dpPartitionCellMapCore f x‖ ≤ ‖x‖ := by
  change ‖halfTangentCoordinate (dpCellMerge f (dpPartitionRawCellFunction x))
    (dpPartitionIntegrableCount _) (by
      rw [integral_count, dpCellMerge_sum]; exact dpPartitionRawCellFunction_sum_zero x)‖ ≤ _
  rw [dpPartitionHalfTangentCoordinate_norm_count]
  refine (dpCellMerge_halfNorm_le f _).trans_eq ?_
  have hn := dpPartitionHalfTangentCoordinate_norm_count (dpPartitionRawCellFunction x)
    (dpPartitionIntegrableCount _) (by rw [integral_count]; exact dpPartitionRawCellFunction_sum_zero x)
  exact hn.symm.trans (congrArg norm (dpZeroSumCellsToTangent_rawCellCoordinate x))

/-- The profile coarsening map is a contraction for the original half-L¹
metric, regardless of any cell probabilities. -/
def dpPartitionCellMap (f : Option (Fin d) → Option (Fin e)) :
    dpPartitionProfileSpace d →L[ℝ] dpPartitionProfileSpace e :=
  (dpPartitionCellMapCore f).mkContinuous 1 (fun x => by
    simpa only [one_mul] using dpPartitionCellMapCore_norm_le f x)

theorem dpPartitionCellMap_norm_le (f : Option (Fin d) → Option (Fin e))
    (x : dpPartitionProfileSpace d) : ‖dpPartitionCellMap f x‖ ≤ ‖x‖ :=
  dpPartitionCellMapCore_norm_le f x

theorem dpPartitionCellMap_raw (f : Option (Fin d) → Option (Fin e))
    (x : dpPartitionProfileSpace d) :
    dpPartitionRawCellFunction (dpPartitionCellMap f x) = dpCellMerge f (dpPartitionRawCellFunction x) := by
  exact dpPartitionRawCellFunction_halfTangentCoordinate
    (dpCellMerge f (dpPartitionRawCellFunction x)) (dpPartitionIntegrableCount _)
    (by rw [integral_count, dpCellMerge_sum]; exact dpPartitionRawCellFunction_sum_zero x)

theorem dpCellMerge_fullMass_some (f : Option (Fin d) → Option (Fin e)) (v : E d) (j : Fin e) :
    dpCellMerge f (dpPartitionFullMassCoordinate d (fun i => v i)) (some j) = categoricalCellMap f v j := by
  simp only [dpCellMerge, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_option,
    dpPartitionFullMassCoordinate_none, dpPartitionFullMassCoordinate_some,
    categoricalCellMap_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply,
    categoricalIndicatorVector, categoricalIndicator, smul_eq_mul]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  by_cases h : f none = some j
  · simp only [h, if_true]
    ring
  · simp only [h, if_false, Finset.sum_const_zero, sub_zero, zero_add]

theorem dpCellMerge_fullMass (f : Option (Fin d) → Option (Fin e)) (v : E d) :
    dpCellMerge f (dpPartitionFullMassCoordinate d (fun i => v i)) =
      dpPartitionFullMassCoordinate e (fun j => categoricalCellMap f v j) := by
  funext b
  cases b with
  | some j => exact dpCellMerge_fullMass_some f v j
  | none =>
    have hz := dpCellMerge_sum f (dpPartitionFullMassCoordinate d (fun i => v i))
    rw [dpPartitionFullMassCoordinate_sum_zero, Fintype.sum_option] at hz
    simp_rw [dpCellMerge_fullMass_some] at hz
    change _ = -∑ j, categoricalCellMap f v j
    linarith

/-- The full half-L¹ coarsening map agrees with the free Gaussian coordinates. -/
theorem dpPartitionCellMap_gaussianEmbedding (f : Option (Fin d) → Option (Fin e)) (v : E d) :
    dpPartitionCellMap f (dpPartitionGaussianEmbedding d v) =
      dpPartitionGaussianEmbedding e (categoricalCellMap f v) := by
  apply dpPartitionRawCellFunction_injective
  rw [dpPartitionCellMap_raw]
  simp only [dpPartitionGaussianEmbedding_apply, dpPartitionFullMassEmbedding_apply,
    dpPartitionRawCellFunction_halfTangentCoordinate]
  exact dpCellMerge_fullMass f v

section Partitions
variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

/-- Canonical closed-simplex coordinates of any finite measurable partition. -/
def dpPartitionClosedParameter (f : X → Option (Fin d)) (hf : Measurable f) :
    ClosedCategoricalParameter d := by
  letI : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact closedCategoricalParameterOfLaw (P.map f)

theorem dpPartitionClosedParameter_law (f : X → Option (Fin d)) (hf : Measurable f) :
    closedCategoricalLaw (dpPartitionClosedParameter P f hf) = P.map f := by
  letI : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact closedCategoricalLaw_parameterOfLaw (P.map f)

theorem dpPartitionClosedParameter_ae_eq (f g : X → Option (Fin d))
    (hf : Measurable f) (hg : Measurable g) (hfg : f =ᵐ[P] g) :
    dpPartitionClosedParameter P f hf = dpPartitionClosedParameter P g hg := by
  apply Subtype.ext
  change categoricalCoordinates (P.map f) = categoricalCoordinates (P.map g)
  rw [Measure.map_congr hfg]

theorem dpPartitionClosedParameter_of_law (f : X → Option (Fin d)) (hf : Measurable f)
    (q : CategoricalParameter d) (hq : P.map f = categoricalLaw q) :
    dpPartitionClosedParameter P f hf = CategoricalParameter.toClosed q := by
  apply Subtype.ext
  ext i
  change (P.map f {some i}).toReal = q.val i
  rw [hq, categoricalLaw_singleton, ENNReal.toReal_ofReal (categoricalWeight_pos q _).le]
  rfl

/-- The manuscript's finite-partition Gaussian law, defined on all partitions,
including zero-mass cells and unused labels. -/
def dpPartitionGaussianLaw (f : X → Option (Fin d)) (hf : Measurable f) :
    Measure (dpPartitionProfileSpace d) :=
  (closedCategoricalGaussian (dpPartitionClosedParameter P f hf) : Measure (E d)).map
    (dpPartitionGaussianEmbedding d)

instance dpPartitionGaussianLaw_isProbability (f : X → Option (Fin d)) (hf : Measurable f) :
    IsProbabilityMeasure (dpPartitionGaussianLaw P f hf) :=
  (Measure.isProbabilityMeasure_map_iff (dpPartitionGaussianEmbedding d).measurable.aemeasurable).mpr inferInstance

theorem dpPartitionGaussianLaw_of_law (f : X → Option (Fin d)) (hf : Measurable f)
    (q : CategoricalParameter d) (hq : P.map f = categoricalLaw q) :
    dpPartitionGaussianLaw P f hf = dpPartitionStateLaw (dpPartitionGaussianEmbedding d) q := by
  rw [dpPartitionGaussianLaw, dpPartitionClosedParameter_of_law P f hf q hq,
    closedCategoricalGaussian_interior]
  rfl

theorem dpPartitionGaussianLaw_ae_eq (f g : X → Option (Fin d))
    (hf : Measurable f) (hg : Measurable g) (hfg : f =ᵐ[P] g) :
    dpPartitionGaussianLaw P f hf = dpPartitionGaussianLaw P g hg := by
  rw [dpPartitionGaussianLaw, dpPartitionGaussianLaw, dpPartitionClosedParameter_ae_eq P f g hf hg hfg]

theorem dpPartitionGaussianLaw_comp (f : X → Option (Fin d)) (hf : Measurable f)
    (r : Option (Fin d) → Option (Fin e)) :
    (dpPartitionGaussianLaw P f hf).map (dpPartitionCellMap r) =
      dpPartitionGaussianLaw P (r ∘ f) ((measurable_of_finite r).comp hf) := by
  have hprob : (closedCategoricalLaw (dpPartitionClosedParameter P f hf)).map r =
      closedCategoricalLaw (dpPartitionClosedParameter P (r ∘ f) ((measurable_of_finite r).comp hf)) := by
    rw [dpPartitionClosedParameter_law, dpPartitionClosedParameter_law,
      Measure.map_map (measurable_of_finite r) hf]
  have hg := closedCategoricalGaussian_map_cells (dpPartitionClosedParameter P f hf)
    (dpPartitionClosedParameter P (r ∘ f) ((measurable_of_finite r).comp hf)) r hprob
  unfold dpPartitionGaussianLaw
  rw [Measure.map_map (dpPartitionCellMap r).measurable (dpPartitionGaussianEmbedding d).measurable]
  calc
    _ = (closedCategoricalGaussian (dpPartitionClosedParameter P f hf) : Measure (E d)).map
        ((dpPartitionGaussianEmbedding e) ∘ (categoricalCellMap r)) := by
      apply Measure.map_congr
      exact Eventually.of_forall (dpPartitionCellMap_gaussianEmbedding r)
    _ = _ := by
      rw [← Measure.map_map (dpPartitionGaussianEmbedding e).measurable (categoricalCellMap r).measurable, hg]

omit [IsProbabilityMeasure P] in
/-- The full cell integral vector of a zero-mean L¹ class is obtained by
restoring the baseline coordinate of the existing nonbaseline mass operator. -/
theorem dpPartitionFullMassCoordinate_massOperator (f : X → Option (Fin d))
    (hf : Measurable f) (x : TangentL1 P) :
    dpPartitionFullMassCoordinate d (fun i => partitionMassOperator f hf (x : Lp ℝ 1 P) i) =
      fun a => ∫ y in f ⁻¹' {a}, (x : Lp ℝ 1 P) y ∂P := by
  have hi : Integrable (x : Lp ℝ 1 P) P := L1.integrable_coeFn _
  funext a
  cases a with
  | some i =>
    rw [dpPartitionFullMassCoordinate_some, partitionMassOperator_apply,
      cellRestrictionL1_integral]
  | none =>
    have hsum := setIntegral_finite_fibers f hf (x : Lp ℝ 1 P) hi Set.univ
    simp only [Set.preimage_univ, Measure.restrict_univ, Set.mem_univ, Finset.filter_true,
      Fintype.sum_option] at hsum
    have hz : (∫ y, (x : Lp ℝ 1 P) y ∂P) = 0 := by
      rw [← L1.integral_eq_integral, L1.integral_eq]
      exact TangentL1.integral_zero x
    rw [hz] at hsum
    simp only [dpPartitionFullMassCoordinate_none, partitionMassOperator_apply,
      cellRestrictionL1_integral]
    linarith

/-- The manuscript's mass map `T_𝒫 : E₀ → E_k`. Both spaces use half-L¹
coordinates, so the factor two undoes the target embedding's extra half. -/
def dpPartitionMassMap (f : X → Option (Fin d)) (hf : Measurable f) :
    TangentL1 P →L[ℝ] dpPartitionProfileSpace d :=
  (2 : ℝ) • (dpPartitionGaussianEmbedding d).comp
    ((partitionMassOperator f hf).comp (TangentL1 P).subtypeL)

omit [IsProbabilityMeasure P] in
theorem dpPartitionMassMap_raw (f : X → Option (Fin d)) (hf : Measurable f)
    (x : TangentL1 P) :
    dpPartitionRawCellFunction (dpPartitionMassMap P f hf x) =
      fun a => 2 * ∫ y in f ⁻¹' {a}, (x : Lp ℝ 1 P) y ∂P := by
  change dpPartitionRawCellFunction ((2 : ℝ) •
    dpPartitionGaussianEmbedding d (partitionMassOperator f hf (x : Lp ℝ 1 P))) = _
  rw [dpPartitionRawCellFunction_smul]
  simp only [dpPartitionGaussianEmbedding_apply, dpPartitionFullMassEmbedding_apply,
    dpPartitionRawCellFunction_halfTangentCoordinate,
    dpPartitionFullMassCoordinate_massOperator P f hf x]
  rfl

omit [IsProbabilityMeasure P] in
theorem dpPartitionMassMap_norm_le (f : X → Option (Fin d)) (hf : Measurable f)
    (x : TangentL1 P) : ‖dpPartitionMassMap P f hf x‖ ≤ ‖x‖ := by
  have hi : Integrable (x : Lp ℝ 1 P) P := L1.integrable_coeFn _
  have hsum := setIntegral_finite_fibers f hf (fun y => ‖(x : Lp ℝ 1 P) y‖) hi.norm Set.univ
  simp only [Set.preimage_univ, Measure.restrict_univ, Set.mem_univ, Finset.filter_true] at hsum
  have hle : (∑ a, |∫ y in f ⁻¹' {a}, (x : Lp ℝ 1 P) y ∂P|) ≤
      ∫ y, ‖(x : Lp ℝ 1 P) y‖ ∂P := by
    rw [hsum]
    apply Finset.sum_le_sum
    intro a _
    exact norm_integral_le_integral_norm (μ := P.restrict (f ⁻¹' {a})) (x : Lp ℝ 1 P)
  change ‖(2 : ℝ) • dpPartitionGaussianEmbedding d
    (partitionMassOperator f hf (x : Lp ℝ 1 P))‖ ≤ ‖(x : Lp ℝ 1 P)‖
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    dpPartitionGaussianEmbedding_apply, dpPartitionFullMassEmbedding_apply,
    dpPartitionHalfTangentCoordinate_norm_count, dpPartitionCellHalfNorm,
    dpPartitionFullMassCoordinate_massOperator P f hf x, L1.norm_eq_integral_norm]
  linarith

theorem dpPartitionMassMap_score (s : X → E p) (hs : Integrable s P)
    (hc : ∫ x, s x ∂P = 0) (f : X → Option (Fin d)) (hf : Measurable f) (h : E p) :
    dpPartitionMassMap P f hf (dpAmbientScoreMap P s hs hc h) =
      dpPartitionScoreMap P s hs hc f hf h := by
  apply dpPartitionRawCellFunction_injective
  rw [dpPartitionMassMap_raw, dpPartitionEmbeddingAe_rawCellFunction]
  funext a
  have hae := dpPartitionEmbeddingAe_ambientScoreMap_coeFn P s hs hc h
  have hi := integral_congr_ae (ae_restrict_of_ae (s := f ⁻¹' {a}) hae)
  change 2 * ∫ y in f ⁻¹' {a},
    (dpAmbientScoreMap P s hs hc h : Lp ℝ 1 P) y ∂P = ∫ y in f ⁻¹' {a}, ⟪s y, h⟫ ∂P
  rw [hi, integral_const_mul]
  ring

omit [IsProbabilityMeasure P] in
theorem dpPartitionCellScoreFunction_comp (s : X → E p) (hs : Integrable s P)
    (f : X → Option (Fin d)) (hf : Measurable f)
    (r : Option (Fin d) → Option (Fin e)) (h : E p) :
    dpPartitionCellScoreFunction P s (r ∘ f) h =
      dpCellMerge r (dpPartitionCellScoreFunction P s f h) := by
  classical
  funext b
  have hi := setIntegral_finite_fibers f hf (fun x => ⟪s x, h⟫) (hs.inner_const h)
    (r ⁻¹' {b})
  simpa only [dpPartitionCellScoreFunction, dpCellMerge, LinearMap.coe_mk, AddHom.coe_mk,
    Set.preimage_comp, Finset.sum_filter, Set.mem_preimage, Set.mem_singleton_iff] using hi

omit [IsProbabilityMeasure P] in
theorem dpPartitionScoreMap_comp (s : X → E p) (hs : Integrable s P)
    (hc : ∫ x, s x ∂P = 0) (f : X → Option (Fin d)) (hf : Measurable f)
    (r : Option (Fin d) → Option (Fin e)) :
    dpPartitionScoreMap P s hs hc (r ∘ f) ((measurable_of_finite r).comp hf) =
      (dpPartitionCellMap r).comp (dpPartitionScoreMap P s hs hc f hf) := by
  apply ContinuousLinearMap.ext
  intro h
  apply dpPartitionRawCellFunction_injective
  simp only [ContinuousLinearMap.comp_apply, dpPartitionCellMap_raw,
    dpPartitionEmbeddingAe_rawCellFunction, dpPartitionCellScoreFunction_comp P s hs f hf r h]

omit [IsProbabilityMeasure P] in
theorem dpPartitionCellScoreFunction_ae_eq (s : X → E p)
    (f g : X → Option (Fin d)) (hfg : f =ᵐ[P] g) (h : E p) :
    dpPartitionCellScoreFunction P s f h = dpPartitionCellScoreFunction P s g h := by
  funext a
  have hae : f ⁻¹' {a} =ᵐ[P] g ⁻¹' {a} := by
    filter_upwards [hfg] with x hx
    show (f x ∈ ({a} : Set (Option (Fin d)))) ↔ (g x ∈ ({a} : Set (Option (Fin d))))
    simp only [Set.mem_singleton_iff, hx]
  simp only [dpPartitionCellScoreFunction]
  rw [Measure.restrict_congr_set hae]

omit [IsProbabilityMeasure P] in
theorem dpPartitionScoreMap_ae_eq (s : X → E p) (hs : Integrable s P)
    (hc : ∫ x, s x ∂P = 0) (f g : X → Option (Fin d))
    (hf : Measurable f) (hg : Measurable g) (hfg : f =ᵐ[P] g) :
    dpPartitionScoreMap P s hs hc f hf = dpPartitionScoreMap P s hs hc g hg := by
  apply ContinuousLinearMap.ext
  intro h
  apply dpPartitionRawCellFunction_injective
  simp only [dpPartitionEmbeddingAe_rawCellFunction]
  exact dpPartitionCellScoreFunction_ae_eq P s f g hfg h

/-- Every measurable finite partition has an all-positive representative with
label maps in both directions. Both maps are global; their inverse relation
to the original partition is only asserted almost everywhere. -/
theorem dpPartition_exists_positive_equivalent (f : X → Option (Fin d)) (hf : Measurable f) :
    ∃ (e : ℕ) (g : X → Option (Fin e)) (_ : Measurable g),
      (∀ b, P (g ⁻¹' {b}) ≠ 0) ∧
      ∃ (r : Option (Fin d) → Option (Fin e)) (t : Option (Fin e) → Option (Fin d)),
        g =ᵐ[P] r ∘ f ∧ f =ᵐ[P] t ∘ g := by
  classical
  obtain ⟨c, hc⟩ := finitePartition_exists_positive_fiber (P := P) f hf
  let F := mergeNullCells (P := P) f c
  have hF : Measurable F := mergeNullCells_measurable f c hf
  have hFae : F =ᵐ[P] f := mergeNullCells_ae_eq f c
  obtain ⟨e, eqv, g, hg, hFg, _, hp, _, _⟩ :=
    dpPartitionEmbeddingAe_exists_positive_partition P F hF
      (mergeNullCells_positive_range f c hc)
  let r : Option (Fin d) → Option (Fin e) :=
    fun a => if h : a ∈ Set.range F then eqv.symm ⟨a, h⟩ else none
  let t : Option (Fin e) → Option (Fin d) := Subtype.val ∘ eqv
  have hr : ∀ x, r (F x) = g x := by
    intro x
    change (if h : F x ∈ Set.range F then eqv.symm ⟨F x, h⟩ else none) = g x
    rw [dite_eq_left (Set.mem_range_self x)]
    apply eqv.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (hFg x)
  refine ⟨e, g, hg, fun b => ((dpPartitionCellMass_ne_zero_iff P g b).mp (hp b)).2,
    r, t, ?_, ?_⟩
  · filter_upwards [hFae] with x hx
    change g x = r (f x)
    rw [← hx, hr]
  · exact hFae.symm.trans (Eventually.of_forall hFg)

namespace DPFinitePartition

/-- The coarse labels can be recovered from the fine labels almost surely.
This is the manuscript's refinement relation after null cells are discarded. -/
def RefinesAE (fine coarse : DPFinitePartition X) : Prop :=
  ∃ r : Option (Fin fine.d) → Option (Fin coarse.d), coarse.f =ᵐ[P] r ∘ fine.f

omit [IsProbabilityMeasure P] in
theorem refinesAE_refl (par : DPFinitePartition X) : RefinesAE P par par :=
  ⟨id, Eventually.of_forall fun _ => rfl⟩

omit [IsProbabilityMeasure P] in
theorem RefinesAE.trans {fine middle coarse : DPFinitePartition X}
    (hfm : RefinesAE P fine middle) (hmc : RefinesAE P middle coarse) :
    RefinesAE P fine coarse := by
  obtain ⟨r, hr⟩ := hfm
  obtain ⟨t, ht⟩ := hmc
  refine ⟨t ∘ r, ?_⟩
  filter_upwards [hr, ht] with x hx hy
  exact hy.trans (congrArg t hx)

/-- A pair of finite partitions has a common refinement with positive cells.
The product labels are relabeled globally, and both original labels are
recovered almost surely under the central law. -/
theorem exists_positive_common_refinement (left right : DPFinitePartition X) :
    ∃ fine : DPFinitePartition X,
      (∀ b, P (fine.f ⁻¹' {b}) ≠ 0) ∧
      RefinesAE P fine left ∧ RefinesAE P fine right := by
  obtain ⟨d, f, hf, hp, r, t, _, ht⟩ :=
    exists_positive_finite_partition_equivalent (P := P)
      (fun x => (left.f x, right.f x)) (left.measurable_f.prodMk right.measurable_f)
  refine ⟨⟨d, f, hf⟩, hp, ⟨Prod.fst ∘ t, ?_⟩, ⟨Prod.snd ∘ t, ?_⟩⟩
  · filter_upwards [ht] with x hx
    exact congrArg Prod.fst hx
  · filter_upwards [ht] with x hx
    exact congrArg Prod.snd hx

/-- Successive common refinements preserve the positive-cell convention and
refine both each prescribed partition and every earlier selected partition. -/
theorem exists_positive_refining_sequence (par : ℕ → DPFinitePartition X)
    (hp : ∀ j b, P ((par j).f ⁻¹' {b}) ≠ 0) :
    ∃ fine : ℕ → DPFinitePartition X,
      (∀ j b, P ((fine j).f ⁻¹' {b}) ≠ 0) ∧
      (∀ j, RefinesAE P (fine j) (par j)) ∧
      (∀ j k, j ≤ k → RefinesAE P (fine k) (fine j)) := by
  classical
  let Pos := {q : DPFinitePartition X // ∀ b, P (q.f ⁻¹' {b}) ≠ 0}
  have hjoin (left right : Pos) : ∃ q : Pos,
      RefinesAE P q.val left.val ∧ RefinesAE P q.val right.val := by
    obtain ⟨q, hq, hl, hr⟩ := exists_positive_common_refinement P left.val right.val
    exact ⟨⟨q, hq⟩, hl, hr⟩
  choose join hjleft hjright using hjoin
  let seq : ℕ → Pos := fun j => Nat.rec ⟨par 0, hp 0⟩
    (fun n q => join q ⟨par (n + 1), hp (n + 1)⟩) j
  have hstep (j : ℕ) : RefinesAE P (seq (j + 1)).val (seq j).val :=
    hjleft (seq j) ⟨par (j + 1), hp (j + 1)⟩
  refine ⟨fun j => (seq j).val, fun j => (seq j).property, ?_, ?_⟩
  · intro j
    cases j with
    | zero => exact refinesAE_refl P (par 0)
    | succ j => exact hjright (seq j) ⟨par (j + 1), hp (j + 1)⟩
  · intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact refinesAE_refl P (seq j).val
    | succ k hjk ih => exact (hstep k).trans P ih

end DPFinitePartition

variable (s : X → E p) (hs : Integrable s P) (hc : ∫ x, s x ∂P = 0)
  (κ : ℝ) (lam : ℝ≥0)
  {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  (A : E p →L[ℝ] V) (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m)

/-- The finite-window partition constant with its actual score and categorical
Gaussian law, including degenerate or unused cells. -/
def dpCanonicalPartitionConstant (f : X → Option (Fin d)) (hf : Measurable f)
    (R : ℝ≥0) : ℝ≥0∞ :=
  dpPartitionProfileConstant κ lam A (dpPartitionScoreMap P s hs hc f hf)
    (dpPartitionGaussianLaw P f hf) J W R

/-- Refinement monotonicity for actual measurable partitions; refinement only
has to hold almost everywhere under the central law. -/
theorem dpCanonicalPartitionConstant_le_of_coarsening
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (f : X → Option (Fin d)) (hf : Measurable f)
    (g : X → Option (Fin e)) (hg : Measurable g)
    (r : Option (Fin d) → Option (Fin e)) (hgf : g =ᵐ[P] r ∘ f) (R : ℝ≥0) :
    dpCanonicalPartitionConstant P s hs hc κ lam A J W f hf R ≤
      dpCanonicalPartitionConstant P s hs hc κ lam A J W g hg R := by
  have hB := (dpPartitionScoreMap_ae_eq P s hs hc g (r ∘ f) hg
    ((measurable_of_finite r).comp hf) hgf).trans (dpPartitionScoreMap_comp P s hs hc f hf r)
  have hG := (dpPartitionGaussianLaw_ae_eq P g (r ∘ f) hg
    ((measurable_of_finite r).comp hf) hgf).trans (dpPartitionGaussianLaw_comp P f hf r).symm
  exact dpPartitionProfileConstant_le_of_coarsening κ lam hκ hκ1 A (dpPartitionCellMap r)
    (dpPartitionCellMap_norm_le r) _ _ hB _ _ hG J W R

/-- The full profile infimum is invariant under mutually almost-everywhere
coarsening representatives. Kernels remain defined on the entire cell spaces;
the result does not restrict privacy to the Gaussian support. -/
theorem dpCanonicalPartitionConstant_eq_of_equivalent
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (f : X → Option (Fin d)) (hf : Measurable f)
    (g : X → Option (Fin e)) (hg : Measurable g)
    (r : Option (Fin d) → Option (Fin e)) (t : Option (Fin e) → Option (Fin d))
    (hgf : g =ᵐ[P] r ∘ f) (hfg : f =ᵐ[P] t ∘ g) (R : ℝ≥0) :
    dpCanonicalPartitionConstant P s hs hc κ lam A J W f hf R =
      dpCanonicalPartitionConstant P s hs hc κ lam A J W g hg R := by
  exact le_antisymm
    (dpCanonicalPartitionConstant_le_of_coarsening P s hs hc κ lam A J W hκ hκ1 f hf g hg r hgf R)
    (dpCanonicalPartitionConstant_le_of_coarsening P s hs hc κ lam A J W hκ hκ1 g hg f hf t hfg R)

/-- Positive-cell normal forms preserve the finite-window value for every
radius at once, including the privacy endpoint and singular Gaussian laws. -/
theorem dpCanonicalPartitionConstant_exists_positive
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (f : X → Option (Fin d)) (hf : Measurable f) :
    ∃ (e : ℕ) (g : X → Option (Fin e)) (hg : Measurable g),
      (∀ b, P (g ⁻¹' {b}) ≠ 0) ∧
      ∀ R : ℝ≥0, dpCanonicalPartitionConstant P s hs hc κ lam A J W f hf R =
        dpCanonicalPartitionConstant P s hs hc κ lam A J W g hg R := by
  obtain ⟨e, g, hg, hp, r, t, hgf, hfg⟩ := dpPartition_exists_positive_equivalent P f hf
  refine ⟨e, g, hg, hp, ?_⟩
  intro R
  exact dpCanonicalPartitionConstant_eq_of_equivalent
    P s hs hc κ lam A J W hκ hκ1 f hf g hg r t hgf hfg R

/-- The positive-cell convention does not change the partition infimum.
This equality is proved on each fixed window, before taking any supremum. -/
theorem dpCanonicalPartitionConstant_iInf_eq_positive (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (R : ℝ≥0) :
    (⨅ par : DPFinitePartition X,
      dpCanonicalPartitionConstant P s hs hc κ lam A J W par.f par.measurable_f R) =
    ⨅ par : {par : DPFinitePartition X // ∀ b, P (par.f ⁻¹' {b}) ≠ 0},
      dpCanonicalPartitionConstant P s hs hc κ lam A J W par.val.f par.val.measurable_f R := by
  apply le_antisymm
  · exact le_iInf fun par => iInf_le _ par.val
  · refine le_iInf fun par => ?_
    obtain ⟨e, g, hg, hp, hval⟩ := dpCanonicalPartitionConstant_exists_positive
      P s hs hc κ lam A J W hκ hκ1 par.f par.measurable_f
    rw [hval R]
    exact iInf_le (fun par : {par : DPFinitePartition X // ∀ b, P (par.f ⁻¹' {b}) ≠ 0} =>
      dpCanonicalPartitionConstant P s hs hc κ lam A J W par.val.f par.val.measurable_f R)
      ⟨⟨e, g, hg⟩, hp⟩

/-- The projective constant with actual partition score and Gaussian laws,
ranging over every measurable finite partition. -/
def dpCanonicalProjectiveConstant : ℝ≥0∞ :=
  dpProjectiveProfileConstant κ lam A
    (fun par : DPFinitePartition X => dpPartitionScoreMap P s hs hc par.f par.measurable_f)
    (fun par : DPFinitePartition X => dpPartitionGaussianLaw P par.f par.measurable_f) J W

/-- A finite observation that recovers the original record almost surely is
already optimal among all finite partitions on each fixed window. The profile
kernels still obey privacy on their entire input spaces. -/
theorem dpCanonicalPartitionConstant_iInf_eq_of_recoverable
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (f : X → Option (Fin d)) (hf : Measurable f)
    (decode : Option (Fin d) → X) (hdecode : ∀ᵐ x ∂P, decode (f x) = x)
    (R : ℝ≥0) :
    (⨅ par : DPFinitePartition X,
      dpCanonicalPartitionConstant P s hs hc κ lam A J W par.f par.measurable_f R) =
      dpCanonicalPartitionConstant P s hs hc κ lam A J W f hf R := by
  apply le_antisymm
  · exact iInf_le (fun par : DPFinitePartition X =>
      dpCanonicalPartitionConstant P s hs hc κ lam A J W par.f par.measurable_f R) ⟨d, f, hf⟩
  · refine le_iInf fun par => ?_
    apply dpCanonicalPartitionConstant_le_of_coarsening P s hs hc κ lam A J W
      hκ hκ1 f hf par.f par.measurable_f (par.f ∘ decode)
    filter_upwards [hdecode] with x hx
    simp only [Function.comp_apply, hx]

/-- The canonical partition optimization reduces to a single recoverable
finite observation, before the expanding-window supremum is taken. -/
theorem dpCanonicalProjectiveConstant_eq_iSup_of_recoverable
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (f : X → Option (Fin d)) (hf : Measurable f)
    (decode : Option (Fin d) → X) (hdecode : ∀ᵐ x ∂P, decode (f x) = x) :
    dpCanonicalProjectiveConstant P s hs hc κ lam A J W =
      ⨆ R : ℝ≥0, dpCanonicalPartitionConstant P s hs hc κ lam A J W f hf R := by
  unfold dpCanonicalProjectiveConstant dpProjectiveProfileConstant
  apply iSup_congr
  intro R
  exact dpCanonicalPartitionConstant_iInf_eq_of_recoverable
    P s hs hc κ lam A J W hκ hκ1 f hf decode hdecode R

/-- Discarding null cells and relabeling commute with the projective operation
because the finite-window infima agree, in their original quantifier order. -/
theorem dpCanonicalProjectiveConstant_eq_positive (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    dpCanonicalProjectiveConstant P s hs hc κ lam A J W =
      dpProjectiveProfileConstant κ lam A
        (fun par : {par : DPFinitePartition X // ∀ b, P (par.f ⁻¹' {b}) ≠ 0} =>
          dpPartitionScoreMap P s hs hc par.val.f par.val.measurable_f)
        (fun par : {par : DPFinitePartition X // ∀ b, P (par.f ⁻¹' {b}) ≠ 0} =>
          dpPartitionGaussianLaw P par.val.f par.val.measurable_f) J W := by
  unfold dpCanonicalProjectiveConstant dpProjectiveProfileConstant
  apply iSup_congr
  intro R
  exact dpCanonicalPartitionConstant_iInf_eq_positive P s hs hc κ lam A J W hκ hκ1 R


/-- Conditional score approximation controls the actual embedding error already
in L¹; no square-integrability hypothesis is needed at the privacy endpoint. -/
theorem dpPartitionEmbedding_dist_le_L1_residual
    (s : X → E p) (hs : Integrable s P) (hc : ∫ x, s x ∂P = 0)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ a, dpPartitionCellMass P f a ≠ 0) (h : E p) :
    dist (dpPartitionEmbedding P f hf hp (dpPartitionScoreMap P s hs hc f hf h))
      (dpAmbientScoreMap P s hs hc h) ≤
      (‖h‖ / 2) * ∫ x, ‖s x - P[s | MeasurableSpace.comap f inferInstance] x‖ ∂P := by
  rw [dpPartitionEmbeddingAe_dist_ambientScoreMap_eq_half_integral P s hs hc f hf hp h]
  have he := dpPartitionEmbeddingAe_inner_scoreSheet P s hs f h
  have hi : Integrable (fun x => s x - P[s | MeasurableSpace.comap f inferInstance] x) P :=
    hs.sub integrable_condExp
  have hind : Integrable (fun x =>
      P[(fun x => ⟪s x, h⟫) | MeasurableSpace.comap f inferInstance] x - ⟪s x, h⟫) P :=
    integrable_condExp.sub (hs.inner_const h)
  have hb : (∫ x,
      |P[(fun x => ⟪s x, h⟫) | MeasurableSpace.comap f inferInstance] x - ⟪s x, h⟫| ∂P) ≤
      ∫ x, ‖s x - P[s | MeasurableSpace.comap f inferInstance] x‖ * ‖h‖ ∂P := by
    apply integral_mono_ae hind.norm (hi.norm.mul_const ‖h‖)
    filter_upwards [he] with x hx
    change |P[(fun x => ⟪s x, h⟫) | MeasurableSpace.comap f inferInstance] x - ⟪s x, h⟫| ≤ _
    rw [← hx, ← inner_sub_left, ← neg_sub, inner_neg_left, abs_neg]
    exact abs_real_inner_le_norm _ _
  calc
    _ ≤ (1 / 2 : ℝ) * ∫ x, ‖s x - P[s | MeasurableSpace.comap f inferInstance] x‖ * ‖h‖ ∂P :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by rw [integral_mul_const]; ring

end Partitions

end FormalDP

/-! ## Equivalent observation spaces

A measure-preserving measurable bijection that transports the score almost
everywhere preserves the actual cell scores, Gaussian laws and ambient
half-L¹ windows. Thus the original `sup_R inf_partition inf_kernel sup_h`
constant is unchanged. This supplies the translation-invariance step in the
Gaussian application following `thm:compact-regular-main` without changing
privacy to a restricted input support or exchanging extrema.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {p m d : ℕ} (e : X ≃ᵐ Y) (he : MeasurePreserving e P Q)
include he

theorem dpPartitionClosedParameter_recordEquiv (f : Y → Option (Fin d)) (hf : Measurable f) :
    dpPartitionClosedParameter P (f ∘ e) (hf.comp e.measurable) =
      dpPartitionClosedParameter Q f hf := by
  apply Subtype.ext
  change categoricalCoordinates (P.map (f ∘ e)) = categoricalCoordinates (Q.map f)
  rw [← Measure.map_map hf e.measurable, he.map_eq]

theorem dpPartitionGaussianLaw_recordEquiv (f : Y → Option (Fin d)) (hf : Measurable f) :
    dpPartitionGaussianLaw P (f ∘ e) (hf.comp e.measurable) = dpPartitionGaussianLaw Q f hf := by
  simp only [dpPartitionGaussianLaw, dpPartitionClosedParameter_recordEquiv P Q e he f hf]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem dpPartitionCellScoreFunction_recordEquiv (s : X → E p) (t : Y → E p)
    (hst : ∀ᵐ x ∂P, t (e x) = s x) (f : Y → Option (Fin d)) (hf : Measurable f) (h : E p) :
    dpPartitionCellScoreFunction P s (f ∘ e) h = dpPartitionCellScoreFunction Q t f h := by
  classical
  funext a
  unfold dpPartitionCellScoreFunction
  rw [← integral_indicator ((hf.comp e.measurable) (measurableSet_singleton a)),
    ← integral_indicator (hf (measurableSet_singleton a))]
  rw [← he.integral_comp' (fun y => (f ⁻¹' {a}).indicator (fun y => ⟪t y, h⟫) y)]
  apply integral_congr_ae
  filter_upwards [hst] with x hx
  simp only [Set.indicator_apply, mem_preimage, mem_singleton_iff, Function.comp_apply]
  rw [hx]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem dpPartitionScoreMap_recordEquiv (s : X → E p) (hs : Integrable s P)
    (hsc : ∫ x, s x ∂P = 0) (t : Y → E p) (ht : Integrable t Q) (htc : ∫ y, t y ∂Q = 0)
    (hst : ∀ᵐ x ∂P, t (e x) = s x) (f : Y → Option (Fin d)) (hf : Measurable f) :
    dpPartitionScoreMap P s hs hsc (f ∘ e) (hf.comp e.measurable) =
      dpPartitionScoreMap Q t ht htc f hf := by
  apply ContinuousLinearMap.ext
  intro h
  apply dpPartitionRawCellFunction_injective
  simp only [dpPartitionEmbeddingAe_rawCellFunction]
  exact dpPartitionCellScoreFunction_recordEquiv P Q e he s t hst f hf h

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem dpAmbientScoreMap_norm_recordEquiv (s : X → E p) (hs : Integrable s P)
    (hsc : ∫ x, s x ∂P = 0) (t : Y → E p) (ht : Integrable t Q) (htc : ∫ y, t y ∂Q = 0)
    (hst : ∀ᵐ x ∂P, t (e x) = s x) (h : E p) :
    ‖dpAmbientScoreMap P s hs hsc h‖ = ‖dpAmbientScoreMap Q t ht htc h‖ := by
  rw [dpAmbientScoreMap_norm, dpAmbientScoreMap_norm, ambientNorm, ambientNorm]
  congr 1
  rw [← he.integral_comp' (fun y => |⟪t y, h⟫|)]
  apply integral_congr_ae
  filter_upwards [hst] with x hx
  rw [hx]

end FormalDP

namespace FormalDP
variable {p m : ℕ}

theorem dpPartitionProfileConstant_norm_congr (κ : ℝ) (lam : ℝ≥0)
    {V V' : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup V'] [NormedSpace ℝ V']
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (A' : E p →L[ℝ] V') (hA : ∀ h, ‖A h‖ = ‖A' h‖)
    (B : E p →L[ℝ] Ek) (G : Measure Ek) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0) :
    dpPartitionProfileConstant κ lam A B G J W R = dpPartitionProfileConstant κ lam A' B G J W R := by
  unfold dpPartitionProfileConstant dpPartitionWindowRisk
  simp_rw [iSup_subtype, hA]

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  (e : X ≃ᵐ Y) (he : MeasurePreserving e P Q)
  (s : X → E p) (hs : Integrable s P) (hsc : ∫ x, s x ∂P = 0)
  (t : Y → E p) (ht : Integrable t Q) (htc : ∫ y, t y ∂Q = 0)
  (hst : ∀ᵐ x ∂P, t (e x) = s x)
  (κ : ℝ) (lam : ℝ≥0)
  {V V' : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup V'] [NormedSpace ℝ V']
  (A : E p →L[ℝ] V) (A' : E p →L[ℝ] V') (hA : ∀ h, ‖A h‖ = ‖A' h‖)
  (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m)
include he hst hA

theorem dpCanonicalPartitionConstant_recordEquiv {d : ℕ}
    (f : Y → Option (Fin d)) (hf : Measurable f) (R : ℝ≥0) :
    dpCanonicalPartitionConstant P s hs hsc κ lam A J W (f ∘ e) (hf.comp e.measurable) R =
      dpCanonicalPartitionConstant Q t ht htc κ lam A' J W f hf R := by
  unfold dpCanonicalPartitionConstant
  simp only [dpPartitionScoreMap_recordEquiv P Q e he s hs hsc t ht htc hst f hf,
    dpPartitionGaussianLaw_recordEquiv P Q e he f hf]
  exact dpPartitionProfileConstant_norm_congr κ lam A A' hA _ _ J W R

private theorem dpCanonicalProjectiveConstant_le_recordEquiv :
    dpCanonicalProjectiveConstant P s hs hsc κ lam A J W ≤
      dpCanonicalProjectiveConstant Q t ht htc κ lam A' J W := by
  unfold dpCanonicalProjectiveConstant dpProjectiveProfileConstant
  apply iSup_le
  intro R
  apply le_iSup_of_le R
  apply le_iInf
  intro par
  let f : DPFinitePartition X := ⟨par.d, par.f ∘ e, par.measurable_f.comp e.measurable⟩
  apply (iInf_le _ f).trans
  exact (dpCanonicalPartitionConstant_recordEquiv P Q e he s hs hsc t ht htc hst κ lam
    A A' hA J W par.f par.measurable_f R).le

theorem dpCanonicalProjectiveConstant_recordEquiv :
    dpCanonicalProjectiveConstant P s hs hsc κ lam A J W =
      dpCanonicalProjectiveConstant Q t ht htc κ lam A' J W := by
  have hrev : ∀ᵐ y ∂Q, s (e.symm y) = t y := by
    rw [← he.map_eq, e.measurableEmbedding.ae_map_iff]
    filter_upwards [hst] with x hx
    simpa only [e.symm_apply_apply] using hx.symm
  exact le_antisymm
    (dpCanonicalProjectiveConstant_le_recordEquiv P Q e he s hs hsc t ht htc hst κ lam A A' hA J W)
    (dpCanonicalProjectiveConstant_le_recordEquiv Q P e.symm (he.symm e) t ht htc s hs hsc hrev
      κ lam A' A (fun h => (hA h).symm) J W)
end
end FormalDP

namespace FormalDP
/-- The actual ambient half-L¹ window is transported automatically with the score law. -/
theorem dpCanonicalProjectiveConstant_ambient_recordEquiv
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p m : ℕ} (e : X ≃ᵐ Y) (he : MeasurePreserving e P Q)
    (s : X → E p) (hs : Integrable s P) (hsc : ∫ x, s x ∂P = 0)
    (t : Y → E p) (ht : Integrable t Q) (htc : ∫ y, t y ∂Q = 0)
    (hst : ∀ᵐ x ∂P, t (e x) = s x) (κ : ℝ) (lam : ℝ≥0)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    dpCanonicalProjectiveConstant P s hs hsc κ lam (dpAmbientScoreMap P s hs hsc) J W =
      dpCanonicalProjectiveConstant Q t ht htc κ lam (dpAmbientScoreMap Q t ht htc) J W :=
  dpCanonicalProjectiveConstant_recordEquiv P Q e he s hs hsc t ht htc hst κ lam _ _
    (dpAmbientScoreMap_norm_recordEquiv P Q e he s hs hsc t ht htc hst) J W
end FormalDP
