import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FrozenProduct
import FormalDP.Statistics.DQM.Central

/-!
# Frozen conditional laws on the original reference

`eq:frozen-conditional-model`: the finite-cell reconstruction law is represented
by its actual density on μ. Probability normalization, square integrability and
central-root identification require no off-center DQM. The pure density formulas
allow any legal freezing point; derivative statements are in `FrozenComparison`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {d p : ℕ} {μ : Measure X} {U : Set (E p)}

namespace CentralDQMDensityModel

/-- `P_θ(f ⁻¹' {a})`, the mass the parameter-`θ` law puts on the cell labelled `a`. -/
def frozenCellMass (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d)) (θ : U)
    (a : Option (Fin d)) : ℝ≥0 :=
  ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))) (f ⁻¹' {a})).toNNReal

/-- The cell mass is the actual mass of the cell. -/
theorem frozenCellMass_coe (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d)) (θ : U)
    (a : Option (Fin d)) :
    (M.frozenCellMass f θ a : ENNReal)
      = (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) (f ⁻¹' {a}) :=
  ENNReal.coe_toNNReal (measure_ne_top _ _)

/-- A cell mass is nonzero exactly when the cell has nonzero mass. -/
theorem frozenCellMass_ne_zero_iff (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (θ : U) (a : Option (Fin d)) :
    M.frozenCellMass f θ a ≠ 0 ↔
      (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) (f ⁻¹' {a}) ≠ 0 := by
  rw [← ENNReal.coe_ne_zero, frozenCellMass_coe]

/-- A frozen cell law is a probability law as soon as its centre mass is positive. -/
theorem isProbabilityMeasure_cond_of_frozenCellMass_ne_zero (M : CentralDQMDensityModel μ U)
    (f : X → Option (Fin d)) (θ : U) {a : Option (Fin d)}
    (ha : M.frozenCellMass f θ a ≠ 0) :
    IsProbabilityMeasure
      ((μ.withDensity (fun x => (M.density θ.val x : ENNReal)))[|f ⁻¹' {a}]) :=
  cond_isProbabilityMeasure ((M.frozenCellMass_ne_zero_iff f θ a).mp ha)

/-- The frozen density of `lem:frozen-product-transfer`, written against the original
reference `μ`:

  `frozenDensity θ₀ θ x = (P_θ(B_{f x}) / P_{θ₀}(B_{f x})) · p_{θ₀} x`. -/
def frozenDensity (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ θ : U)
    (x : X) : ℝ≥0 :=
  (M.frozenCellMass f θ (f x) / M.frozenCellMass f θ₀ (f x)) * M.density θ₀.val x

/-- The frozen density at the centre is the centre density itself: the coefficient
`P_{θ₀}(B)/P_{θ₀}(B)` is one.  This is what lets the manuscript use a single `p₀` for
both families. -/
theorem frozenDensity_self (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ : U)
    (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    M.frozenDensity f θ₀ θ₀ = M.density θ₀.val := by
  funext x
  rw [frozenDensity, div_self (hpos (f x)), one_mul]

/-- The cell coefficient, with the `ℝ≥0` division made explicit in `ℝ≥0∞`. -/
theorem frozenDensity_coe (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ θ : U)
    (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) (x : X) :
    (M.frozenDensity f θ₀ θ x : ENNReal)
      = (M.frozenCellMass f θ (f x) : ENNReal) * (M.frozenCellMass f θ₀ (f x) : ENNReal)⁻¹
        * (M.density θ₀.val x : ENNReal) := by
  rw [frozenDensity, div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_mul,
    ENNReal.coe_inv (hpos (f x))]

/-- Pointwise form of the frozen density as a sum over the labels: only the cell of `x`
contributes. -/
theorem frozenDensity_coe_eq_sum (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ θ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) (x : X) :
    (M.frozenDensity f θ₀ θ x : ENNReal)
      = ∑ a : Option (Fin d), (M.frozenCellMass f θ a : ENNReal)
          * (M.frozenCellMass f θ₀ a : ENNReal)⁻¹
          * (f ⁻¹' {a}).indicator (fun x => (M.density θ₀.val x : ENNReal)) x := by
  classical
  rw [frozenDensity_coe M f θ₀ θ hpos x, Finset.sum_eq_single (f x)]
  · rw [Set.indicator_of_mem (s := f ⁻¹' {f x}) (a := x)
      (f := fun x => (M.density θ₀.val x : ENNReal)) (Set.mem_preimage.mpr rfl)]
  · intro b _ hb
    rw [Set.indicator_of_notMem (s := f ⁻¹' {b}) (a := x)
      (fun hmem => hb (by simpa [Set.mem_preimage, eq_comm] using hmem)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (f x)) h

/-- **`eq:frozen-conditional-model`, on the original reference.**  Integrating the frozen
density returns the manuscript's frozen law `Σ_a P_θ(B_a) P_{θ₀}(·|B_a)`. -/
theorem withDensity_frozenDensity_eq_frozenLaw (M : CentralDQMDensityModel μ U)
    {f : X → Option (Fin d)} (hf : Measurable f) (θ₀ : U)
    (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) (θ : U) :
    μ.withDensity (fun x => (M.frozenDensity f θ₀ θ x : ENNReal)) =
      frozenLaw
        (μ.withDensity (fun x => (M.density θ.val x : ENNReal)))
        (μ.withDensity (fun x => (M.density θ₀.val x : ENNReal)))
        f (fun a => (μ.withDensity (fun x => (M.density θ₀.val x : ENNReal)))[|f ⁻¹' {a}]) := by
  classical
  haveI : ∀ a, IsProbabilityMeasure
      ((μ.withDensity (fun x => (M.density θ₀.val x : ENNReal)))[|f ⁻¹' {a}]) := fun a =>
    M.isProbabilityMeasure_cond_of_frozenCellMass_ne_zero f θ₀ (hpos a)
  have hpoint : (fun x => (M.frozenDensity f θ₀ θ x : ENNReal)) =
      fun x => ∑ a : Option (Fin d), (M.frozenCellMass f θ a : ENNReal)
        * (M.frozenCellMass f θ₀ a : ENNReal)⁻¹
        * (f ⁻¹' {a}).indicator (fun x => (M.density θ₀.val x : ENNReal)) x :=
    funext fun x => M.frozenDensity_coe_eq_sum f θ₀ θ hpos x
  have hne : ∀ a : Option (Fin d),
      (M.frozenCellMass f θ a : ENNReal) * (M.frozenCellMass f θ₀ a : ENNReal)⁻¹ ≠ ∞ :=
    fun a => ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr (hpos a)))
  have hAEM : ∀ a : Option (Fin d), AEMeasurable (fun x => (M.frozenCellMass f θ a : ENNReal)
      * (M.frozenCellMass f θ₀ a : ENNReal)⁻¹
      * (f ⁻¹' {a}).indicator (fun x => (M.density θ₀.val x : ENNReal)) x) μ :=
    fun a => aemeasurable_const.mul
      (((M.measurable_density θ₀).coe_nnreal_ennreal).indicator
        (hf (measurableSet_singleton a)))
  ext B hB
  rw [withDensity_apply _ hB, frozenLaw_apply _ _ _ _ B hB, hpoint]
  have hcell : ∀ a : Option (Fin d),
      (∫⁻ x in B, (M.frozenCellMass f θ a : ENNReal)
          * (M.frozenCellMass f θ₀ a : ENNReal)⁻¹
          * (f ⁻¹' {a}).indicator (fun x => (M.density θ₀.val x : ENNReal)) x ∂μ)
        = (M.frozenCellMass f θ a : ENNReal) * (M.frozenCellMass f θ₀ a : ENNReal)⁻¹
          * ((μ.withDensity (fun x => (M.density θ₀.val x : ENNReal))) (B ∩ f ⁻¹' {a})) := by
    intro a
    rw [lintegral_const_mul' _ _ (hne a)]
    rw [lintegral_indicator (hf (measurableSet_singleton a))]
    rw [Measure.restrict_restrict (s := f ⁻¹' {a}) (t := B)
      (hf (measurableSet_singleton a))]
    rw [Set.inter_comm (f ⁻¹' {a}) B]
    rw [← withDensity_apply (fun x => (M.density θ₀.val x : ENNReal))
      (hB.inter (hf (measurableSet_singleton a)))]
  rw [lintegral_finsetSum' Finset.univ (fun a _ => (hAEM a).restrict)]
  apply Finset.sum_congr rfl
  intro a _
  rw [hcell a, Measure.map_apply hf (measurableSet_singleton a), ← M.frozenCellMass_coe f θ a,
    cond_apply (hf (measurableSet_singleton a)), ← M.frozenCellMass_coe f θ₀ a,
    Set.inter_comm (f ⁻¹' {a}) B, mul_assoc]

/-- Integrating the frozen density always gives one: the frozen family is a probability
family on the original reference. -/
theorem lintegral_frozenDensity_eq_one (M : CentralDQMDensityModel μ U) {f : X → Option (Fin d)}
    (hf : Measurable f) (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) (θ : U) :
    (∫⁻ x, (M.frozenDensity f θ₀ θ x : ENNReal) ∂μ) = 1 := by
  classical
  haveI : ∀ a, IsProbabilityMeasure
      ((μ.withDensity (fun x => (M.density θ₀.val x : ENNReal)))[|f ⁻¹' {a}]) := fun a =>
    M.isProbabilityMeasure_cond_of_frozenCellMass_ne_zero f θ₀ (hpos a)
  haveI : IsProbabilityMeasure
      (μ.withDensity (fun x => (M.frozenDensity f θ₀ θ x : ENNReal))) := by
    rw [M.withDensity_frozenDensity_eq_frozenLaw hf θ₀ hpos θ]
    exact frozenLaw_isProbability f hf
      (fun a => (μ.withDensity (fun x => (M.density θ₀.val x : ENNReal)))[|f ⁻¹' {a}])
  have h := measure_univ (μ := μ.withDensity (fun x => (M.frozenDensity f θ₀ θ x : ENNReal)))
  rwa [withDensity_apply (fun x => (M.frozenDensity f θ₀ θ x : ENNReal)) MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- The frozen density is a probability density on the original reference. -/
theorem isProbabilityMeasure_withDensity_frozenDensity (M : CentralDQMDensityModel μ U)
    {f : X → Option (Fin d)} (hf : Measurable f) (θ₀ : U)
    (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) (θ : U) :
    IsProbabilityMeasure (μ.withDensity (fun x => (M.frozenDensity f θ₀ θ x : ENNReal))) := by
  classical
  haveI : ∀ a, IsProbabilityMeasure
      ((μ.withDensity (fun x => (M.density θ₀.val x : ENNReal)))[|f ⁻¹' {a}]) := fun a =>
    M.isProbabilityMeasure_cond_of_frozenCellMass_ne_zero f θ₀ (hpos a)
  rw [M.withDensity_frozenDensity_eq_frozenLaw hf θ₀ hpos θ]
  exact frozenLaw_isProbability f hf
    (fun a => (μ.withDensity (fun x => (M.density θ₀.val x : ENNReal)))[|f ⁻¹' {a}])

/-- **The frozen family shares the central square root.**  The square-root density of the
frozen family at `θ₀` is a.e. the original `M.sqrtDensityMap θ₀`, which is precisely the
common-reference hypothesis `hroot` of `frozenProduct_tv_limsup_le`. -/
theorem frozenSqrtDensity_ae_eq_center (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    M.sqrtDensityMap θ₀.val =ᵐ[μ] fun x => Real.sqrt (M.frozenDensity f θ₀ θ₀ x : ℝ) := by
  filter_upwards [M.sqrtDensityMap_eq θ₀] with x hx
  rw [hx, frozenDensity_self M f θ₀ hpos]

/-- The frozen central square root is square-integrable. -/
theorem frozenSqrtDensity_memLp (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    MemLp (fun x => Real.sqrt (M.frozenDensity f θ₀ θ₀ x : ℝ)) 2 μ :=
  (Lp.memLp (M.sqrtDensityMap θ₀.val)).ae_eq (M.frozenSqrtDensity_ae_eq_center f θ₀ hpos)

/-- The frozen family's central square-root density, as an element of `L²(μ)`. -/
noncomputable def frozenSqrtMap (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) : Lp ℝ 2 μ :=
  MemLp.toLp (fun x => Real.sqrt (M.frozenDensity f θ₀ θ₀ x : ℝ))
    (M.frozenSqrtDensity_memLp f θ₀ hpos)

/-- **`hroot` for the frozen family, discharged.**  In the common reference `μ` the frozen
family's central square-root density equals `M.sqrtDensityMap θ₀`. -/
theorem frozenSqrtMap_eq_sqrtDensityMap (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    M.frozenSqrtMap f θ₀ hpos = M.sqrtDensityMap θ₀.val :=
  Lp.ext ((MemLp.coeFn_toLp (M.frozenSqrtDensity_memLp f θ₀ hpos)).trans
    (M.frozenSqrtDensity_ae_eq_center f θ₀ hpos).symm)

/-- The scalar square-root weight of cell `a`: `√(P_θ(B_a) / P_{θ₀}(B_a))`. -/
def frozenCellWeight (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ θ : U)
    (a : Option (Fin d)) : ℝ :=
  Real.sqrt ((M.frozenCellMass f θ a : ℝ) / (M.frozenCellMass f θ₀ a : ℝ))

theorem frozenCellWeight_nonneg (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ θ : U) (a : Option (Fin d)) : 0 ≤ M.frozenCellWeight f θ₀ θ a :=
  Real.sqrt_nonneg _

/-- The frozen square-root density is the cell weight times the central square root.  No
positivity of the cell masses is needed here: the identity is pointwise algebraic. -/
theorem frozenSqrtDensity_eq_cellWeight (M : CentralDQMDensityModel μ U)
    (f : X → Option (Fin d)) (θ₀ θ : U) (x : X) :
    Real.sqrt (M.frozenDensity f θ₀ θ x : ℝ)
      = M.frozenCellWeight f θ₀ θ (f x) * Real.sqrt (M.density θ₀.val x : ℝ) := by
  simp only [frozenDensity, frozenCellWeight, NNReal.coe_mul, NNReal.coe_div]
  exact Real.sqrt_mul (by positivity) _

/-- The weight is a step function of the label, so its total variation over the finite
label set bounds it everywhere. -/
theorem frozenCellWeight_le_sum (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ θ : U) (x : X) :
    ‖M.frozenCellWeight f θ₀ θ (f x)‖
      ≤ ∑ a : Option (Fin d), M.frozenCellWeight f θ₀ θ a := by
  rw [Real.norm_of_nonneg (M.frozenCellWeight_nonneg f θ₀ θ (f x))]
  exact Finset.single_le_sum (fun a _ => M.frozenCellWeight_nonneg f θ₀ θ a)
    (Finset.mem_univ (f x))

/-- The weight, seen as a function of the observation, belongs to `L^∞(μ)`. -/
theorem frozenCellWeight_memLp_top (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ θ : U) :
    MemLp (fun x => M.frozenCellWeight f θ₀ θ (f x)) ⊤ μ :=
  memLp_top_of_bound
    ((measurable_of_finite (M.frozenCellWeight f θ₀ θ)).comp hf).aestronglyMeasurable
    (∑ a : Option (Fin d), M.frozenCellWeight f θ₀ θ a)
    (Filter.Eventually.of_forall fun x => M.frozenCellWeight_le_sum f θ₀ θ x)

/-- The frozen square-root density is square-integrable against the original reference
`μ`, at **every** parameter `θ`. -/
theorem frozenSqrtDensity_memLp_of (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (θ : U) :
    MemLp (fun x => Real.sqrt (M.frozenDensity f θ₀ θ x : ℝ)) 2 μ := by
  have hae : (fun x => M.frozenCellWeight f θ₀ θ (f x) * Real.sqrt (M.density θ₀.val x : ℝ))
      =ᵐ[μ] fun x => Real.sqrt (M.frozenDensity f θ₀ θ x : ℝ) :=
    Filter.Eventually.of_forall fun x => (M.frozenSqrtDensity_eq_cellWeight f θ₀ θ x).symm
  exact (MemLp.mul ((Lp.memLp (M.sqrtDensityMap θ₀.val)).ae_eq (M.sqrtDensityMap_eq θ₀))
      (M.frozenCellWeight_memLp_top f hf θ₀ θ)).ae_eq hae

/-- The frozen family's square-root density at an arbitrary `θ`, as an element of the
original `L²(μ)`. -/
noncomputable def frozenSqrtMapAt (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (θ : U) :
    Lp ℝ 2 μ :=
  MemLp.toLp (fun x => Real.sqrt (M.frozenDensity f θ₀ θ x : ℝ))
    (M.frozenSqrtDensity_memLp_of f hf θ₀ θ)

/-- The defining a.e. property of `frozenSqrtMapAt`. -/
theorem frozenSqrtMapAt_coe (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (θ : U) :
    M.frozenSqrtMapAt f hf θ₀ θ =ᵐ[μ]
      fun x => Real.sqrt (M.frozenDensity f θ₀ θ x : ℝ) :=
  MemLp.coeFn_toLp (M.frozenSqrtDensity_memLp_of f hf θ₀ θ)

/-- The factorized form of `frozenSqrtMapAt`: the `σ(f)`-measurable weight times the
central square root. -/
theorem frozenSqrtMapAt_coe_eq_weight (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (θ : U) :
    M.frozenSqrtMapAt f hf θ₀ θ =ᵐ[μ]
      fun x => M.frozenCellWeight f θ₀ θ (f x) * M.sqrtDensityMap θ₀.val x := by
  filter_upwards [M.frozenSqrtMapAt_coe f hf θ₀ θ, M.sqrtDensityMap_eq θ₀]
    with x hx hs
  rw [hx, M.frozenSqrtDensity_eq_cellWeight f θ₀ θ x, ← hs]

/-- **`hroot` at the level of the shared reference, for every `θ`.**  The frozen family's
square-root density map agrees with `M`'s central square root at `θ₀`.  This is the
`hroot` input of `FrozenProduct.frozenProduct_tv_limsup_le`, now derived rather than
assumed, and it is the general-`θ` version of `frozenSqrtMap_eq_sqrtDensityMap`. -/
theorem frozenSqrtMapAt_center (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    M.frozenSqrtMapAt f hf θ₀ θ₀ = M.sqrtDensityMap θ₀.val :=
  Lp.ext ((M.frozenSqrtMapAt_coe f hf θ₀ θ₀).trans
    (M.frozenSqrtDensity_ae_eq_center f θ₀ hpos).symm)

end CentralDQMDensityModel

namespace DQMDensityModel

/-- `P_θ(f ⁻¹' {a})`, the mass the parameter-`θ` law puts on the cell labelled `a`. -/
def frozenCellMass (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ : U)
    (a : Option (Fin d)) : ℝ≥0 :=
  ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))) (f ⁻¹' {a})).toNNReal

/-- The cell mass is the actual mass of the cell. -/
theorem frozenCellMass_coe (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ : U)
    (a : Option (Fin d)) :
    (M.frozenCellMass f θ a : ENNReal)
      = (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) (f ⁻¹' {a}) := by
  exact CentralDQMDensityModel.frozenCellMass_coe
    (M := M.toCentralDQM θ) (f := f) (θ := θ) (a := a)

/-- A cell mass is nonzero exactly when the cell has nonzero mass. -/
theorem frozenCellMass_ne_zero_iff (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (θ : U) (a : Option (Fin d)) :
    M.frozenCellMass f θ a ≠ 0 ↔
      (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) (f ⁻¹' {a}) ≠ 0 := by
  exact CentralDQMDensityModel.frozenCellMass_ne_zero_iff
    (M := M.toCentralDQM θ) (f := f) (θ := θ) (a := a)

/-- A frozen cell law is a probability law as soon as its centre mass is positive. -/
theorem isProbabilityMeasure_cond_of_frozenCellMass_ne_zero (M : DQMDensityModel μ U)
    (f : X → Option (Fin d)) (θ : U) {a : Option (Fin d)}
    (ha : M.frozenCellMass f θ a ≠ 0) :
    IsProbabilityMeasure
      ((μ.withDensity (fun x => (M.density θ.val x : ENNReal)))[|f ⁻¹' {a}]) := by
  exact CentralDQMDensityModel.isProbabilityMeasure_cond_of_frozenCellMass_ne_zero
    (M := M.toCentralDQM θ) (f := f) (θ := θ) (a := a) (ha := ha)

/-- The frozen density of `lem:frozen-product-transfer`, written against the original
reference `μ`:

  `frozenDensity θ₀ θ x = (P_θ(B_{f x}) / P_{θ₀}(B_{f x})) · p_{θ₀} x`. -/
def frozenDensity (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ θ : U)
    (x : X) : ℝ≥0 :=
  (M.frozenCellMass f θ (f x) / M.frozenCellMass f θ₀ (f x)) * M.density θ₀.val x

/-- The frozen density at the centre is the centre density itself: the coefficient
`P_{θ₀}(B)/P_{θ₀}(B)` is one.  This is what lets the manuscript use a single `p₀` for
both families. -/
theorem frozenDensity_self (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ : U)
    (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    M.frozenDensity f θ₀ θ₀ = M.density θ₀.val := by
  exact CentralDQMDensityModel.frozenDensity_self
    (M := M.toCentralDQM θ₀) (f := f) (θ₀ := θ₀) (hpos := hpos)

/-- The cell coefficient, with the `ℝ≥0` division made explicit in `ℝ≥0∞`. -/
theorem frozenDensity_coe (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ θ : U)
    (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) (x : X) :
    (M.frozenDensity f θ₀ θ x : ENNReal)
      = (M.frozenCellMass f θ (f x) : ENNReal) * (M.frozenCellMass f θ₀ (f x) : ENNReal)⁻¹
        * (M.density θ₀.val x : ENNReal) := by
  exact CentralDQMDensityModel.frozenDensity_coe
    (M := M.toCentralDQM θ₀) (f := f) (θ₀ := θ₀) (θ := θ) (hpos := hpos) (x := x)

/-- Pointwise form of the frozen density as a sum over the labels: only the cell of `x`
contributes. -/
theorem frozenDensity_coe_eq_sum (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ θ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) (x : X) :
    (M.frozenDensity f θ₀ θ x : ENNReal)
      = ∑ a : Option (Fin d), (M.frozenCellMass f θ a : ENNReal)
          * (M.frozenCellMass f θ₀ a : ENNReal)⁻¹
          * (f ⁻¹' {a}).indicator (fun x => (M.density θ₀.val x : ENNReal)) x := by
  exact CentralDQMDensityModel.frozenDensity_coe_eq_sum
    (M := M.toCentralDQM θ₀) (f := f) (θ₀ := θ₀) (θ := θ) (hpos := hpos) (x := x)

/-- **`eq:frozen-conditional-model`, on the original reference.**  Integrating the frozen
density returns the manuscript's frozen law `Σ_a P_θ(B_a) P_{θ₀}(·|B_a)`. -/
theorem withDensity_frozenDensity_eq_frozenLaw (M : DQMDensityModel μ U)
    {f : X → Option (Fin d)} (hf : Measurable f) (θ₀ : U)
    (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) (θ : U) :
    μ.withDensity (fun x => (M.frozenDensity f θ₀ θ x : ENNReal)) =
      frozenLaw
        (μ.withDensity (fun x => (M.density θ.val x : ENNReal)))
        (μ.withDensity (fun x => (M.density θ₀.val x : ENNReal)))
        f (fun a => (μ.withDensity (fun x => (M.density θ₀.val x : ENNReal)))[|f ⁻¹' {a}]) := by
  exact CentralDQMDensityModel.withDensity_frozenDensity_eq_frozenLaw
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ₀ := θ₀) (hpos := hpos) (θ := θ)

/-- Integrating the frozen density always gives one: the frozen family is a probability
family on the original reference. -/
theorem lintegral_frozenDensity_eq_one (M : DQMDensityModel μ U) {f : X → Option (Fin d)}
    (hf : Measurable f) (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) (θ : U) :
    (∫⁻ x, (M.frozenDensity f θ₀ θ x : ENNReal) ∂μ) = 1 := by
  exact CentralDQMDensityModel.lintegral_frozenDensity_eq_one
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ₀ := θ₀) (hpos := hpos) (θ := θ)

/-- The frozen density is a probability density on the original reference. -/
theorem isProbabilityMeasure_withDensity_frozenDensity (M : DQMDensityModel μ U)
    {f : X → Option (Fin d)} (hf : Measurable f) (θ₀ : U)
    (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) (θ : U) :
    IsProbabilityMeasure (μ.withDensity (fun x => (M.frozenDensity f θ₀ θ x : ENNReal))) := by
  exact CentralDQMDensityModel.isProbabilityMeasure_withDensity_frozenDensity
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ₀ := θ₀) (hpos := hpos) (θ := θ)

/-- **The frozen family shares the central square root.**  The square-root density of the
frozen family at `θ₀` is a.e. the original `M.sqrtDensityMap θ₀`, which is precisely the
common-reference hypothesis `hroot` of `frozenProduct_tv_limsup_le`. -/
theorem frozenSqrtDensity_ae_eq_center (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    M.sqrtDensityMap θ₀.val =ᵐ[μ] fun x => Real.sqrt (M.frozenDensity f θ₀ θ₀ x : ℝ) := by
  exact CentralDQMDensityModel.frozenSqrtDensity_ae_eq_center
    (M := M.toCentralDQM θ₀) (f := f) (θ₀ := θ₀) (hpos := hpos)

/-- The frozen central square root is square-integrable. -/
theorem frozenSqrtDensity_memLp (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    MemLp (fun x => Real.sqrt (M.frozenDensity f θ₀ θ₀ x : ℝ)) 2 μ := by
  exact CentralDQMDensityModel.frozenSqrtDensity_memLp
    (M := M.toCentralDQM θ₀) (f := f) (θ₀ := θ₀) (hpos := hpos)

/-- The frozen family's central square-root density, as an element of `L²(μ)`. -/
noncomputable def frozenSqrtMap (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) : Lp ℝ 2 μ :=
  MemLp.toLp (fun x => Real.sqrt (M.frozenDensity f θ₀ θ₀ x : ℝ))
    (M.frozenSqrtDensity_memLp f θ₀ hpos)

/-- **`hroot` for the frozen family, discharged.**  In the common reference `μ` the frozen
family's central square-root density equals `M.sqrtDensityMap θ₀`. -/
theorem frozenSqrtMap_eq_sqrtDensityMap (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    M.frozenSqrtMap f θ₀ hpos = M.sqrtDensityMap θ₀.val := by
  exact CentralDQMDensityModel.frozenSqrtMap_eq_sqrtDensityMap
    (M := M.toCentralDQM θ₀) (f := f) (θ₀ := θ₀) (hpos := hpos)

/-- The frozen score at the centre, on the frozen density layer: because
`frozenDensity θ₀ θ₀ = p_{θ₀}`, the centre law of the frozen family *is* `P_{θ₀}`, so the
manuscript's `s_𝒫 = E_{θ₀}(s₀ | 𝓕_f)` is already a legitimate score for it. -/
def frozenScoreAtCentre (M : DQMDensityModel μ U) {f : X → Option (Fin d)}
    (hf : Measurable f) (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    Score (μ.withDensity (fun x => (M.frozenDensity f θ₀ θ₀ x : ENNReal))) p := by
  rw [M.frozenDensity_self f θ₀ hpos]
  exact M.partitionScore hf θ₀

/-- The scalar square-root weight of cell `a`: `√(P_θ(B_a) / P_{θ₀}(B_a))`. -/
def frozenCellWeight (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ θ : U)
    (a : Option (Fin d)) : ℝ :=
  Real.sqrt ((M.frozenCellMass f θ a : ℝ) / (M.frozenCellMass f θ₀ a : ℝ))

theorem frozenCellWeight_nonneg (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ θ : U) (a : Option (Fin d)) : 0 ≤ M.frozenCellWeight f θ₀ θ a := by
  exact CentralDQMDensityModel.frozenCellWeight_nonneg
    (M := M.toCentralDQM θ₀) (f := f) (θ₀ := θ₀) (θ := θ) (a := a)

/-- The frozen square-root density is the cell weight times the central square root.  No
positivity of the cell masses is needed here: the identity is pointwise algebraic. -/
theorem frozenSqrtDensity_eq_cellWeight (M : DQMDensityModel μ U)
    (f : X → Option (Fin d)) (θ₀ θ : U) (x : X) :
    Real.sqrt (M.frozenDensity f θ₀ θ x : ℝ)
      = M.frozenCellWeight f θ₀ θ (f x) * Real.sqrt (M.density θ₀.val x : ℝ) := by
  exact CentralDQMDensityModel.frozenSqrtDensity_eq_cellWeight
    (M := M.toCentralDQM θ₀) (f := f) (θ₀ := θ₀) (θ := θ) (x := x)

/-- The weight is a step function of the label, so its total variation over the finite
label set bounds it everywhere. -/
theorem frozenCellWeight_le_sum (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ θ : U) (x : X) :
    ‖M.frozenCellWeight f θ₀ θ (f x)‖
      ≤ ∑ a : Option (Fin d), M.frozenCellWeight f θ₀ θ a := by
  exact CentralDQMDensityModel.frozenCellWeight_le_sum
    (M := M.toCentralDQM θ₀) (f := f) (θ₀ := θ₀) (θ := θ) (x := x)

/-- The weight, seen as a function of the observation, belongs to `L^∞(μ)`. -/
theorem frozenCellWeight_memLp_top (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ θ : U) :
    MemLp (fun x => M.frozenCellWeight f θ₀ θ (f x)) ⊤ μ := by
  exact CentralDQMDensityModel.frozenCellWeight_memLp_top
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ₀ := θ₀) (θ := θ)

/-- The frozen square-root density is square-integrable against the original reference
`μ`, at **every** parameter `θ`. -/
theorem frozenSqrtDensity_memLp_of (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (θ : U) :
    MemLp (fun x => Real.sqrt (M.frozenDensity f θ₀ θ x : ℝ)) 2 μ := by
  exact CentralDQMDensityModel.frozenSqrtDensity_memLp_of
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ₀ := θ₀) (θ := θ)

/-- The frozen family's square-root density at an arbitrary `θ`, as an element of the
original `L²(μ)`. -/
noncomputable def frozenSqrtMapAt (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (θ : U) :
    Lp ℝ 2 μ :=
  MemLp.toLp (fun x => Real.sqrt (M.frozenDensity f θ₀ θ x : ℝ))
    (M.frozenSqrtDensity_memLp_of f hf θ₀ θ)

/-- The defining a.e. property of `frozenSqrtMapAt`. -/
theorem frozenSqrtMapAt_coe (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (θ : U) :
    M.frozenSqrtMapAt f hf θ₀ θ =ᵐ[μ]
      fun x => Real.sqrt (M.frozenDensity f θ₀ θ x : ℝ) := by
  exact CentralDQMDensityModel.frozenSqrtMapAt_coe
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ₀ := θ₀) (θ := θ)

/-- The factorized form of `frozenSqrtMapAt`: the `σ(f)`-measurable weight times the
central square root. -/
theorem frozenSqrtMapAt_coe_eq_weight (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (θ : U) :
    M.frozenSqrtMapAt f hf θ₀ θ =ᵐ[μ]
      fun x => M.frozenCellWeight f θ₀ θ (f x) * M.sqrtDensityMap θ₀.val x := by
  exact CentralDQMDensityModel.frozenSqrtMapAt_coe_eq_weight
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ₀ := θ₀) (θ := θ)

/-- **`hroot` at the level of the shared reference, for every `θ`.**  The frozen family's
square-root density map agrees with `M`'s central square root at `θ₀`.  This is the
`hroot` input of `FrozenProduct.frozenProduct_tv_limsup_le`, now derived rather than
assumed, and it is the general-`θ` version of `frozenSqrtMap_eq_sqrtDensityMap`. -/
theorem frozenSqrtMapAt_center (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (hpos : ∀ a, M.frozenCellMass f θ₀ a ≠ 0) :
    M.frozenSqrtMapAt f hf θ₀ θ₀ = M.sqrtDensityMap θ₀.val := by
  exact CentralDQMDensityModel.frozenSqrtMapAt_center
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ₀ := θ₀) (hpos := hpos)

end DQMDensityModel
end FormalDP
