import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FrozenReferenceBridge

/-!
# Frozen-product comparison at a single DQM center

`lem:frozen-product-transfer`: the actual cell probabilities determine the
frozen law on the original reference. Its square-root derivative is the finite
sum of central cell-score tangents; no off-center derivative is required.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {d p : ℕ} {μ : Measure X} {U : Set (E p)}

/-- The data of a dominated experiment that the frozen-product comparison actually
consumes: a density family on the common reference `μ`, its square-root map, and the
square-root density tangent at the **single** point `θ₀`.  This is the density half of
`DQMDensityModel` plus one Fréchet derivative at the centre. -/
structure DQMComparisonData (μ : Measure X) (U : Set (E p)) (θ₀ : U) where
  /-- The density of the family at each parameter, against the common reference `μ`.  Only the
  parameters in `U` are needed: `sqrtMap` and `tangent` are the sole fields that have to be
  total on `E p`, because that is what `HasFDerivAt` at `θ₀` requires. -/
  density : U → X → ℝ≥0
  measurable_density : ∀ θ : U, AEMeasurable (density θ) μ
  probability : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ x)
  /-- The square-root density map, as an `L²(μ)` element.  This is an *extension*: it has to
  be a literal function `E p → Lp ℝ 2 μ` for the derivative at `θ₀` to be stated. -/
  sqrtMap : E p → Lp ℝ 2 μ
  sqrtMap_eq : ∀ θ : U, sqrtMap θ.val =ᵐ[μ] fun x => Real.sqrt (density θ x : ℝ)
  /-- The square-root density tangent, at the centre only. -/
  tangent : E p →L[ℝ] Lp ℝ 2 μ
  hasFDerivAt : HasFDerivAt sqrtMap tangent θ₀.val

namespace DQMComparisonData

variable {θ₀ : U} (C D : DQMComparisonData μ U θ₀)

instance probabilityAt (θ : U) :
    IsProbabilityMeasure (μ.withDensity fun x => C.density θ x) := C.probability θ

/-- The law of the family at `θ`, on the common reference.  It is a `def` rather than a
field of `DQMComparisonData` so that it cannot drift out of sync with `density`. -/
def law (θ : U) : Measure X := μ.withDensity fun x => C.density θ x

theorem law_def (θ : U) : C.law θ = μ.withDensity fun x => C.density θ x := rfl

instance law_isProbability (θ : U) : IsProbabilityMeasure (C.law θ) :=
  show IsProbabilityMeasure (μ.withDensity fun x => C.density θ x) from C.probability θ

/-- Every `DQMDensityModel` gives comparison data at any centre, by discarding the
score family and the derivative family away from `θ₀`. -/
def ofModel (M : DQMDensityModel μ U) (θ₀ : U) : DQMComparisonData μ U θ₀ where
  density := fun θ => M.density θ.val
  measurable_density := fun θ => M.measurable_density θ
  probability := fun θ => M.probability θ
  sqrtMap := M.sqrtDensityMap
  sqrtMap_eq := M.sqrtDensityMap_eq
  tangent := M.derivative θ₀
  hasFDerivAt := M.dqm θ₀

/-- Comparison data retain only the single actual central derivative. -/
def ofCentralModel (M : CentralDQMDensityModel μ U) :
    DQMComparisonData μ U M.centerPoint where
  density := fun θ => M.density θ.val
  measurable_density := M.measurable_density
  probability := M.probability
  sqrtMap := M.sqrtDensityMap
  sqrtMap_eq := M.sqrtDensityMap_eq
  tangent := M.derivative
  hasFDerivAt := M.dqm

/-- Narrowed `difference_remainder_isLittleO`: two families with the same central square
root have a difference whose remainder is `o(‖h‖)`.  Only the single-point tangents enter. -/
theorem remainder_isLittleO (hroot : C.sqrtMap θ₀.val = D.sqrtMap θ₀.val) :
    (fun h => C.sqrtMap (θ₀.val + h) - D.sqrtMap (θ₀.val + h) - (C.tangent - D.tangent) h)
      =o[𝓝 0] (fun h : E p => h) := by
  have h := (hasFDerivAt_iff_isLittleO_nhds_zero.mp C.hasFDerivAt).sub
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp D.hasFDerivAt)
  exact h.congr_left fun h => by rw [hroot]; simp only [sub_apply]; abel

/-- Narrowed `sqrtDensity_diff_eventually_le`. -/
theorem sqrtMap_diff_eventually_le (hroot : C.sqrtMap θ₀.val = D.sqrtMap θ₀.val)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝 (0 : E p),
      ‖C.sqrtMap (θ₀.val + t) - D.sqrtMap (θ₀.val + t)‖ ≤
        (‖C.tangent - D.tangent‖ + η) * ‖t‖ := by
  have hb := (C.remainder_isLittleO D hroot).bound (half_pos hη)
  filter_upwards [hb] with t ht
  have hD := (C.tangent - D.tangent).le_opNorm t
  calc
    ‖C.sqrtMap (θ₀.val + t) - D.sqrtMap (θ₀.val + t)‖
        ≤ ‖C.sqrtMap (θ₀.val + t) - D.sqrtMap (θ₀.val + t) -
            (C.tangent - D.tangent) t‖ + ‖(C.tangent - D.tangent) t‖ :=
          norm_le_norm_sub_add _ _
    _ ≤ η / 2 * ‖t‖ + ‖C.tangent - D.tangent‖ * ‖t‖ := add_le_add ht hD
    _ = (‖C.tangent - D.tangent‖ + η / 2) * ‖t‖ := by ring
    _ ≤ (‖C.tangent - D.tangent‖ + η) * ‖t‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg t)

/-- Narrowed `sqrtDensity_diff_uniform_directions`: the bound is uniform over a bounded
direction set. -/
theorem sqrtMap_diff_uniform_directions (hroot : C.sqrtMap θ₀.val = D.sqrtMap θ₀.val)
    (K : Set (E p)) (hK : ∀ h ∈ K, ‖h‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → ∀ h ∈ K,
      ‖C.sqrtMap (θ₀.val + r • h) - D.sqrtMap (θ₀.val + r • h)‖ ≤
        (‖C.tangent - D.tangent‖ + η) * r := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
    (C.sqrtMap_diff_eventually_le D hroot hη)
  refine ⟨ρ, hρ, fun r hr hrρ h hh => ?_⟩
  have hr' : (0 : ℝ) ≤ r := hr.le
  have hnorm : ‖r • h‖ = r * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg hr']
  have hmem : r • h ∈ Metric.ball (0 : E p) ρ := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    calc r * ‖h‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hK h hh) hr'
      _ = r := mul_one r
      _ < ρ := hrρ
  have hb := hball hmem
  rw [hnorm] at hb
  calc
    ‖C.sqrtMap (θ₀.val + r • h) - D.sqrtMap (θ₀.val + r • h)‖
        ≤ (‖C.tangent - D.tangent‖ + η) * (r * ‖h‖) := hb
    _ ≤ (‖C.tangent - D.tangent‖ + η) * r :=
      mul_le_mul_of_nonneg_left (by nlinarith [hK h hh, hr'])
        (add_nonneg (norm_nonneg _) hη.le)

/-- The `L¹` density obtained by squaring the square-root map. -/
def densityL1Map (θ : E p) : Lp ℝ 1 μ := l2MultiplyL1 (C.sqrtMap θ) (C.sqrtMap θ)

/-- The squared square-root map really is the density. -/
theorem densityL1Map_coe (θ : U) :
    C.densityL1Map θ.val =ᵐ[μ] fun x => (C.density θ x : ℝ) := by
  filter_upwards [l2MultiplyL1_coe (C.sqrtMap θ.val) (C.sqrtMap θ.val),
    C.sqrtMap_eq θ] with x hx hs
  change l2MultiplyL1 (C.sqrtMap θ.val) (C.sqrtMap θ.val) x = _
  rw [hx, hs, ← pow_two, Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- Probability normalization puts the square-root map on the `L²` unit sphere; only the
density half of the model is used. -/
theorem sqrtMap_norm_sq (θ : U) : ‖C.sqrtMap θ.val‖ ^ 2 = 1 := by
  have hlin : (∫⁻ x, (C.density θ x : ENNReal) ∂μ) = 1 := by
    haveI := C.probability θ
    have h := measure_univ (μ := μ.withDensity fun x => (C.density θ x : ENNReal))
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hmass : (∫ x, (C.density θ x : ℝ) ∂μ) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => NNReal.coe_nonneg _)
      (C.measurable_density θ).coe_nnreal_real.aestronglyMeasurable]
    rw [show (fun x => ENNReal.ofReal (C.density θ x : ℝ))
        = fun x => (C.density θ x : ENNReal) from
      funext fun x => ENNReal.ofReal_coe_nnreal]
    rw [hlin, ENNReal.toReal_one]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hmass]
  apply integral_congr_ae
  filter_upwards [C.sqrtMap_eq θ] with x hx
  rw [hx]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (NNReal.coe_nonneg _)

/-- The same normalization without the square, matching `l2Square_unit_distance_le`. -/
theorem sqrtMap_norm (θ : U) : ‖C.sqrtMap θ.val‖ = 1 := by
  nlinarith [C.sqrtMap_norm_sq θ, norm_nonneg (C.sqrtMap θ.val)]

/-- Narrowed `probabilityTV_le_sqrtDensity_distance`: probability total variation is
bounded by the `L²(μ)` distance of the square roots. -/
theorem probabilityTV_le_sqrtMap_distance (θ η : U) :
    probabilityTV (C.law θ) (D.law η) ≤
      ENNReal.ofReal ‖C.sqrtMap θ.val - D.sqrtMap η.val‖ := by
  have he (A : DQMComparisonData μ U θ₀) (t : U) :
      (probabilityDensity_integrable _ (A.measurable_density t)).toL1
        (fun x => (A.density t x : ℝ)) = A.densityL1Map t.val := by
    apply Lp.ext
    exact (probabilityDensity_integrable _ (A.measurable_density t)).coeFn_toL1.trans
      (A.densityL1Map_coe t).symm
  haveI := C.probability θ
  haveI := D.probability η
  show probabilityTV (μ.withDensity fun x => (C.density θ x : ENNReal))
      (μ.withDensity fun x => (D.density η x : ENNReal)) ≤ _
  rw [probabilityTV_withDensity_eq _ _ (C.measurable_density θ) (D.measurable_density η)]
  apply ENNReal.ofReal_le_ofReal
  rw [densityHalfL1_eq_norm _ _ (probabilityDensity_integrable _ (C.measurable_density θ))
    (probabilityDensity_integrable _ (D.measurable_density η)), he C θ, he D η]
  have hb := l2Square_unit_distance_le (C.sqrtMap θ.val) (D.sqrtMap η.val)
    (C.sqrtMap_norm θ) (D.sqrtMap_norm η)
  change ‖l2MultiplyL1 _ _ - l2MultiplyL1 _ _‖ / 2 ≤ _
  linarith

end DQMComparisonData

namespace CentralDQMDensityModel

/-- The real-valued mass `P_θ(f ⁻¹' {a})` of a cell, for **every** `θ : E p` (not only
`θ ∈ U`).  Totality is what lets `frozenSqrtExtension` below be a genuine `E p → Lp ℝ 2 μ`
map, so that `HasFDerivAt` at `M.centerPoint` can even be *stated*. -/
def cellMassReal (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d)) (θ : E p)
    (a : Option (Fin d)) : ℝ :=
  (μ.withDensity (fun x => (M.density θ x : ENNReal))).real (f ⁻¹' {a})

/-- On the parameter domain the total cell mass is the `ℝ≥0` cell mass of
`FrozenReferenceBridge`. -/
theorem cellMassReal_coe (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d)) (θ : U)
    (a : Option (Fin d)) :
    M.cellMassReal f θ.val a = (M.frozenCellMass f θ a : ℝ) := by
  rw [cellMassReal, Measure.real_def, ← M.frozenCellMass_coe f θ a, ENNReal.coe_toReal]

/-- At the centre, nonvanishing of the total cell mass is nonvanishing of the cell's
`ℝ≥0` centre mass. -/
theorem cellMassReal_ne_zero_iff (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (θ : U) (a : Option (Fin d)) :
    M.cellMassReal f θ.val a ≠ 0 ↔ M.frozenCellMass f θ a ≠ 0 := by
  rw [M.cellMassReal_coe f θ a, NNReal.coe_ne_zero]

/-- The scalar square-root weight `√(P_θ(B_a)/P₀(B_a))`, total in `θ`.  The inverse is
written multiplicatively so that the derivative below matches `HasFDerivAt.mul_const`
syntactically. -/
def cellWeightReal (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d)) (θ : E p)
    (a : Option (Fin d)) : ℝ :=
  Real.sqrt (M.cellMassReal f θ a * (M.cellMassReal f M.center a)⁻¹)

/-- On the parameter domain the total weight is the `FrozenReferenceBridge` weight. -/
theorem cellWeightReal_coe (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d)) (θ : U)
    (a : Option (Fin d)) :
    M.cellWeightReal f θ.val a = M.frozenCellWeight f M.centerPoint θ a := by
  rw [cellWeightReal, frozenCellWeight, M.cellMassReal_coe f θ a, M.cellMassReal_coe f M.centerPoint a,
    div_eq_mul_inv]

/-- The fixed `L²(μ)` vector `1_{B_a} √p₀`. -/
theorem cellVector_memLp (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (a : Option (Fin d)) :
    MemLp ((f ⁻¹' {a}).indicator fun x => Real.sqrt (M.density M.center x : ℝ)) 2 μ :=
  ((Lp.memLp (M.sqrtDensityMap M.center)).ae_eq (M.sqrtDensityMap_eq M.centerPoint)).indicator
    (hf (measurableSet_singleton a)).nullMeasurableSet

/-- The fixed `L²(μ)` vector `1_{B_a} √p₀`, i.e. the indicator of the cell times the
central square root. -/
noncomputable def cellVector (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (a : Option (Fin d)) : Lp ℝ 2 μ :=
  MemLp.toLp _ (M.cellVector_memLp f hf a)

theorem cellVector_coe (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (a : Option (Fin d)) :
    M.cellVector f hf a =ᵐ[μ]
      fun x => (f ⁻¹' {a}).indicator (fun x => Real.sqrt (M.density M.center x : ℝ)) x :=
  MemLp.coeFn_toLp (M.cellVector_memLp f hf a)

/-- The cell mean of the central score: the manuscript's `E₀(s₀ | B_a)`. -/
def scoreCellMean (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (a : Option (Fin d)) : E p :=
  finiteCellMean (μ.withDensity fun x => (M.density M.center x : ENNReal)) f
    M.score.toFun a

/-- The frozen square-root map, written as a finite sum over cells and hence defined on all
of `E p`.  On `U` it agrees with `frozenSqrtMapAt` of `FrozenReferenceBridge`
(`frozenSqrtExtension_coe`). -/
noncomputable def frozenSqrtExtension (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ : E p) : Lp ℝ 2 μ :=
  ∑ a : Option (Fin d), M.cellWeightReal f θ a • M.cellVector f hf a

/-- The frozen square-root density tangent at the centre, `t ↦ ½ ⟪s_𝒫, t⟫ √p₀`, as a finite sum
over cells. It is the derivative computed in `frozenSqrtExtension_hasFDerivAt`. -/
noncomputable def frozenTangent (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) : E p →L[ℝ] Lp ℝ 2 μ :=
  ∑ a : Option (Fin d),
    (((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f a)).smulRight
      (M.cellVector f hf a))

/-- On `U` the finite-sum extension is the frozen square-root density of
`FrozenReferenceBridge`. -/
theorem frozenSqrtExtension_coe (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ : U) :
    M.frozenSqrtExtension f hf θ.val =ᵐ[μ]
      fun x => Real.sqrt (M.frozenDensity f M.centerPoint θ x : ℝ) := by
  simp only [frozenSqrtExtension]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun a : Option (Fin d) => M.cellWeightReal f θ.val a • M.cellVector f hf a),
    Filter.eventually_all.mpr (fun a : Option (Fin d) =>
      Lp.coeFn_smul (M.cellWeightReal f θ.val a) (M.cellVector f hf a)),
    Filter.eventually_all.mpr (fun a : Option (Fin d) => M.cellVector_coe f hf a),
    M.sqrtDensityMap_eq M.centerPoint] with x hsum hsmul hv hs
  rw [hsum, Finset.sum_apply]
  rw [Finset.sum_eq_single (f x)]
  · rw [hsmul (f x), Pi.smul_apply, smul_eq_mul, hv (f x),
      Set.indicator_of_mem (s := f ⁻¹' {f x}) (a := x)
        (f := fun x => Real.sqrt (M.density M.center x : ℝ)) (Set.mem_preimage.mpr rfl),
      M.cellWeightReal_coe f θ (f x), M.frozenSqrtDensity_eq_cellWeight f M.centerPoint θ x, ← hs]
  · intro b _ hb
    rw [hsmul b, Pi.smul_apply, smul_eq_mul, hv b,
      Set.indicator_of_notMem (s := f ⁻¹' {b}) (a := x)
        (fun hmem => hb (by simpa [Set.mem_preimage, eq_comm] using hmem)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (f x)) h

/-- The derivative of the cell mass is the centre mass times the cell-mean score pairing.
This is `boundedExpectation_hasFDerivAt` applied to `1_{B_a}`, with the cell mean extracted
by `finiteCellMean`. No positivity is needed for the *first-order* identity; it is only the
chain rule below that needs the centre mass to be invertible. -/
theorem cellMassReal_hasFDerivAt (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (a : Option (Fin d))
    (hpos : M.cellMassReal f M.center a ≠ 0) :
    HasFDerivAt (fun θ : E p => M.cellMassReal f θ a)
      (M.cellMassReal f M.center a • innerSL ℝ (M.scoreCellMean f a)) M.center := by
  set φ : X → ℝ := (f ⁻¹' {a}).indicator (1 : X → ℝ) with hφ_def
  have hφm : Measurable φ := measurable_const.indicator (hf (measurableSet_singleton a))
  have hφ : AEStronglyMeasurable φ μ := hφm.aestronglyMeasurable
  have hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    by_cases hx : x ∈ f ⁻¹' {a}
    · rw [hφ_def, Set.indicator_of_mem hx]; norm_num
    · rw [hφ_def, Set.indicator_of_notMem hx]; norm_num
  have hd := M.boundedExpectation_hasFDerivAt φ hφ (1 : ℝ) hC
  have hmap : (boundedTestL1 φ hφ (1 : ℝ) hC).comp (M.densityL1Derivative)
      = M.cellMassReal f M.center a • innerSL ℝ (M.scoreCellMean f a) := by
    ext h
    rw [M.boundedTest_derivative_eq φ hφ (1 : ℝ) hC h,
      smul_apply, innerSL_apply_apply]
    have hJ : (∫ x in f ⁻¹' {a}, M.score.toFun x
        ∂(μ.withDensity fun x => (M.density M.center x : ENNReal)))
        = M.cellMassReal f M.center a • M.scoreCellMean f a := by
      rw [scoreCellMean, finiteCellMean, cellMassReal]
      exact (smul_inv_smul₀ hpos _).symm
    have hint : Integrable M.score.toFun
        ((μ.withDensity fun x => (M.density M.center x : ENNReal)).restrict (f ⁻¹' {a})) :=
      (M.score.memLp.integrable (by norm_num)).mono_measure Measure.restrict_le_self
    calc (∫ x, φ x * ⟪M.score.toFun x, h⟫ ∂(μ.withDensity fun x =>
            (M.density M.center x : ENNReal)))
        = ∫ x, (f ⁻¹' {a}).indicator (fun x => ⟪M.score.toFun x, h⟫) x
            ∂(μ.withDensity fun x => (M.density M.center x : ENNReal)) := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [hφ_def]
          by_cases hx : x ∈ f ⁻¹' {a}
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]
      _ = ∫ x in f ⁻¹' {a}, ⟪M.score.toFun x, h⟫
            ∂(μ.withDensity fun x => (M.density M.center x : ENNReal)) :=
          integral_indicator (hf (measurableSet_singleton a))
      _ = (∫ x in f ⁻¹' {a}, ⟪h, M.score.toFun x⟫
            ∂(μ.withDensity fun x => (M.density M.center x : ENNReal))) := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [real_inner_comm]
      _ = ⟪h, ∫ x in f ⁻¹' {a}, M.score.toFun x
            ∂(μ.withDensity fun x => (M.density M.center x : ENNReal))⟫ := integral_inner hint h
      _ = ⟪∫ x in f ⁻¹' {a}, M.score.toFun x
            ∂(μ.withDensity fun x => (M.density M.center x : ENNReal)), h⟫ := real_inner_comm _ _
      _ = ⟪M.cellMassReal f M.center a • M.scoreCellMean f a, h⟫ := by rw [hJ]
      _ = M.cellMassReal f M.center a * ⟪M.scoreCellMean f a, h⟫ :=
          real_inner_smul_left _ _ _
      _ = M.cellMassReal f M.center a • ⟪M.scoreCellMean f a, h⟫ := (smul_eq_mul _ _).symm
  rw [hmap] at hd
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [cellMassReal]
  rw [← integral_indicator_one (hf (measurableSet_singleton a)), hφ_def]

/-- The scalar chain rule: `θ ↦ √(u_a(θ)/u_a(θ₀))` has derivative `½ ⟪c_a, ·⟫` at `M.centerPoint`.
This is exactly where the centre cell mass must be invertible. -/
theorem cellWeightReal_hasFDerivAt (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (a : Option (Fin d))
    (hpos : M.cellMassReal f M.center a ≠ 0) :
    HasFDerivAt (fun θ : E p => M.cellWeightReal f θ a)
      ((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f a)) M.center := by
  have hu := M.cellMassReal_hasFDerivAt f hf a hpos
  have hL : (M.cellMassReal f M.center a)⁻¹
      • (M.cellMassReal f M.center a • innerSL ℝ (M.scoreCellMean f a))
      = innerSL ℝ (M.scoreCellMean f a) := by
    rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]
  have hraw := hu.mul_const (M.cellMassReal f M.center a)⁻¹
  rw [hL] at hraw
  have hval : (fun θ : E p => M.cellMassReal f θ a * (M.cellMassReal f M.center a)⁻¹) M.center
      = 1 := mul_inv_cancel₀ hpos
  have hx : (fun θ : E p => M.cellMassReal f θ a * (M.cellMassReal f M.center a)⁻¹) M.center
      ≠ 0 := by
    rw [hval]
    norm_num
  have hs := hraw.sqrt hx
  have hcoef : (1 / (2 * Real.sqrt ((fun θ : E p =>
      M.cellMassReal f θ a * (M.cellMassReal f M.center a)⁻¹) M.center))) = (1 / 2 : ℝ) := by
    rw [hval, Real.sqrt_one, mul_one]
  rw [hcoef] at hs
  simpa only [cellWeightReal] using hs

/-- Term-by-term differentiation of the frozen sum, on a cell the partition actually uses. -/
theorem cellTerm_hasFDerivAt (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (a : Option (Fin d))
    (hpos : M.frozenCellMass f M.centerPoint a ≠ 0) :
    HasFDerivAt (fun θ : E p => M.cellWeightReal f θ a • M.cellVector f hf a)
      (((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f a)).smulRight
        (M.cellVector f hf a)) M.center :=
  (M.cellWeightReal_hasFDerivAt f hf a
    ((M.cellMassReal_ne_zero_iff f M.centerPoint a).mpr hpos)).smul_const _

/-- Unused labels contribute nothing to either side: the cell is empty, so its weight and
its cell vector both vanish identically.  No positivity hypothesis is needed here. -/
theorem cellTerm_hasFDerivAt_of_not_mem_range (M : CentralDQMDensityModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) (a : Option (Fin d))
    (ha : a ∉ Set.range f) :
    HasFDerivAt (fun θ : E p => M.cellWeightReal f θ a • M.cellVector f hf a)
      (((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f a)).smulRight
        (M.cellVector f hf a)) M.center := by
  have hemp : f ⁻¹' {a} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hx => ha ⟨x, hx⟩
  have hv : M.cellVector f hf a = 0 := by
    apply Lp.ext
    filter_upwards [M.cellVector_coe f hf a, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)]
      with x hv hz
    rw [hv, hz, hemp, Set.indicator_empty]
    simp
  have hw : ∀ θ : E p, M.cellWeightReal f θ a = 0 := by
    intro θ
    simp only [cellWeightReal, cellMassReal, hemp, Measure.real_def, measure_empty,
      ENNReal.toReal_zero, zero_mul, inv_zero, Real.sqrt_zero]
  have hfun : (fun θ : E p => M.cellWeightReal f θ a • M.cellVector f hf a)
      = fun _ => (0 : Lp ℝ 2 μ) := by
    funext θ
    rw [hw θ, zero_smul]
  rw [hfun, hv]
  simpa using hasFDerivAt_const (0 : Lp ℝ 2 μ) M.center

/-- **The single-point Fréchet derivative of the frozen family.**  The manuscript's
`√p̄_{t,𝒫} = √p₀ + ½ tᵀs_𝒫√p₀ + r̄` at the centre, with the only hypothesis being that the
centre loads every used cell. -/
theorem frozenSqrtExtension_hasFDerivAt (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f)
    (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f M.centerPoint a ≠ 0) :
    HasFDerivAt (M.frozenSqrtExtension f hf ) (M.frozenTangent f hf ) M.center := by
  have hterm : ∀ a : Option (Fin d),
      HasFDerivAt (fun θ : E p => M.cellWeightReal f θ a • M.cellVector f hf a)
        (((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f a)).smulRight
          (M.cellVector f hf a)) M.center := by
    intro a
    by_cases ha : a ∈ Set.range f
    · exact M.cellTerm_hasFDerivAt f hf a (hpos a ha)
    · exact M.cellTerm_hasFDerivAt_of_not_mem_range f hf a ha
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun a _ => hterm a)
  have hfun : (∑ i : Option (Fin d), fun θ : E p =>
        M.cellWeightReal f θ i • M.cellVector f hf i)
      = M.frozenSqrtExtension f hf := by
    funext θ
    simp only [frozenSqrtExtension, Finset.sum_apply]
  rw [hfun] at hsum
  simpa only [frozenTangent] using hsum

/-- **The frozen tangent, pointwise.**  Only the cell of `x` contributes, so the finite sum
collapses to the cell mean of `f x`. -/
theorem frozenTangent_apply_coe (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (h : E p) :
    M.frozenTangent f hf h =ᵐ[μ] fun x =>
      (1 / 2 : ℝ) * ⟪M.scoreCellMean f (f x), h⟫ * Real.sqrt (M.density M.center x : ℝ) := by
  classical
  have hterm : ∀ a : Option (Fin d),
      (((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f a)).smulRight
          (M.cellVector f hf a)) h =ᵐ[μ] fun x =>
        ((1 / 2 : ℝ) * ⟪M.scoreCellMean f a, h⟫)
          * (f ⁻¹' {a}).indicator (fun x => Real.sqrt (M.density M.center x : ℝ)) x := by
    intro a
    filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) * ⟪M.scoreCellMean f a, h⟫)
        (M.cellVector f hf a), M.cellVector_coe f hf a] with x hs hv
    rw [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      hs, Pi.smul_apply, smul_eq_mul, hv]
  have hsum : M.frozenTangent f hf h =ᵐ[μ] fun x =>
      ∑ a : Option (Fin d), ((1 / 2 : ℝ) * ⟪M.scoreCellMean f a, h⟫)
        * (f ⁻¹' {a}).indicator (fun x => Real.sqrt (M.density M.center x : ℝ)) x := by
    have h1 : M.frozenTangent f hf h
        = ∑ a : Option (Fin d),
            (((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f a)).smulRight
              (M.cellVector f hf a)) h := by
      simp only [frozenTangent, sum_apply]
    rw [h1]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun a : Option (Fin d) =>
      (((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f a)).smulRight
        (M.cellVector f hf a)) h),
      Filter.eventually_all.mpr (fun a : Option (Fin d) => hterm a)] with x hx ht
    rw [hx, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => ht a
  filter_upwards [hsum] with x hx
  rw [hx, Finset.sum_eq_single (f x)]
  · rw [Set.indicator_of_mem (s := f ⁻¹' {f x}) (a := x)
      (f := fun x => Real.sqrt (M.density M.center x : ℝ)) (Set.mem_preimage.mpr rfl)]
  · intro b _ hb
    rw [Set.indicator_of_notMem (s := f ⁻¹' {b}) (a := x)
      (fun hmem => hb (by simpa [Set.mem_preimage, eq_comm] using hmem)), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ (f x)) hmem

/-- **`FrozenReferenceBridge.lintegral_frozenDensity_eq_one` under the positive-range
hypothesis.**  Only the cells the partition actually uses need positive centre mass. -/
theorem lintegral_frozenDensity_eq_one_of_range (M : CentralDQMDensityModel μ U)
    {f : X → Option (Fin d)} (hf : Measurable f)
    (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f M.centerPoint a ≠ 0) (θ : U) :
    (∫⁻ x, (M.frozenDensity f M.centerPoint θ x : ENNReal) ∂μ) = 1 := by
  classical
  have hcoe (x : X) : (M.frozenDensity f M.centerPoint θ x : ENNReal)
      = (M.frozenCellMass f θ (f x) : ENNReal)
        * (M.frozenCellMass f M.centerPoint (f x) : ENNReal)⁻¹
        * (M.density M.center x : ENNReal) := by
    rw [frozenDensity, div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_inv (hpos (f x) ⟨x, rfl⟩)]
  have hpoint : (fun x => (M.frozenDensity f M.centerPoint θ x : ENNReal)) =
      fun x => ∑ a : Option (Fin d), (M.frozenCellMass f θ a : ENNReal)
        * (M.frozenCellMass f M.centerPoint a : ENNReal)⁻¹
        * (f ⁻¹' {a}).indicator (fun x => (M.density M.center x : ENNReal)) x := by
    funext x
    rw [hcoe x, Finset.sum_eq_single (f x)]
    · rw [Set.indicator_of_mem (s := f ⁻¹' {f x}) (a := x)
        (f := fun x => (M.density M.center x : ENNReal)) (Set.mem_preimage.mpr rfl)]
    · intro b _ hb
      rw [Set.indicator_of_notMem (s := f ⁻¹' {b}) (a := x)
        (fun hmem => hb (by simpa [Set.mem_preimage, eq_comm] using hmem)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ (f x)) h
  have hcell (a : Option (Fin d)) :
      (∫⁻ x, (M.frozenCellMass f θ a : ENNReal) * (M.frozenCellMass f M.centerPoint a : ENNReal)⁻¹
          * (f ⁻¹' {a}).indicator (fun x => (M.density M.center x : ENNReal)) x ∂μ)
        = (M.frozenCellMass f θ a : ENNReal) := by
    by_cases ha : a ∈ Set.range f
    · rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr (hpos a ha)))),
        lintegral_indicator (hf (measurableSet_singleton a)),
        ← withDensity_apply (fun x => (M.density M.center x : ENNReal))
          (hf (measurableSet_singleton a)),
        ← M.frozenCellMass_coe f M.centerPoint a,
        mul_assoc, ← ENNReal.coe_inv (hpos a ha), ← ENNReal.coe_mul,
        inv_mul_cancel₀ (hpos a ha), ENNReal.coe_one, mul_one]
    · have hemp : f ⁻¹' {a} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun hx => ha ⟨x, hx⟩
      have hz : M.frozenCellMass f θ a = 0 := by
        rw [← not_ne_iff, M.frozenCellMass_ne_zero_iff f θ a, not_not, hemp, measure_empty]
      rw [hz]
      simp
  have hfin : (∑ a : Option (Fin d), (M.frozenCellMass f θ a : ENNReal)) = 1 := by
    rw [Finset.sum_congr rfl fun a _ => M.frozenCellMass_coe f θ a]
    have hdisj : Pairwise fun a b : Option (Fin d) => Disjoint (f ⁻¹' {a}) (f ⁻¹' {b}) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hx hx'
      exact hab (by simpa [Set.mem_preimage] using hx.symm.trans hx')
    have hmu := measure_iUnion (μ := μ.withDensity (fun x => (M.density θ.val x : ENNReal)))
      (f := fun a : Option (Fin d) => f ⁻¹' {a}) hdisj
      (fun a => hf (measurableSet_singleton a))
    have hcov : (⋃ a : Option (Fin d), f ⁻¹' {a}) = Set.univ := by
      ext x; simp
    rw [hcov, measure_univ] at hmu
    rw [hmu]
    exact (tsum_fintype (L := SummationFilter.unconditional (Option (Fin d))) _).symm
  calc (∫⁻ x, (M.frozenDensity f M.centerPoint θ x : ENNReal) ∂μ)
      = ∫⁻ x, ∑ a : Option (Fin d), (M.frozenCellMass f θ a : ENNReal)
          * (M.frozenCellMass f M.centerPoint a : ENNReal)⁻¹
          * (f ⁻¹' {a}).indicator (fun x => (M.density M.center x : ENNReal)) x ∂μ := by
        rw [hpoint]
    _ = ∑ a : Option (Fin d), ∫⁻ x, (M.frozenCellMass f θ a : ENNReal)
          * (M.frozenCellMass f M.centerPoint a : ENNReal)⁻¹
          * (f ⁻¹' {a}).indicator (fun x => (M.density M.center x : ENNReal)) x ∂μ :=
        lintegral_finsetSum' Finset.univ (fun a _ =>
          aemeasurable_const.mul (((M.measurable_density M.centerPoint).coe_nnreal_ennreal.indicator
            (hf (measurableSet_singleton a)))))
    _ = ∑ a : Option (Fin d), (M.frozenCellMass f θ a : ENNReal) :=
        Finset.sum_congr rfl fun a _ => hcell a
    _ = 1 := hfin

/-- The frozen family is a probability family on the shared reference, under the
positive-range hypothesis. -/
theorem isProbabilityMeasure_withDensity_frozenDensity_of_range (M : CentralDQMDensityModel μ U)
    {f : X → Option (Fin d)} (hf : Measurable f)
    (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f M.centerPoint a ≠ 0) (θ : U) :
    IsProbabilityMeasure (μ.withDensity fun x => M.frozenDensity f M.centerPoint θ x) :=
  ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact M.lintegral_frozenDensity_eq_one_of_range hf hpos θ⟩

/-- The frozen density is measurable: pointwise it is `c(f x) · p₀(x)` with `c` a
function on the finite label set. -/
theorem aemeasurable_frozenDensity (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ : U) :
    AEMeasurable (fun x => M.frozenDensity f M.centerPoint θ x) μ := by
  show AEMeasurable (fun x => M.frozenCellMass f θ (f x) / M.frozenCellMass f M.centerPoint (f x)
    * M.density M.center x) μ
  exact ((measurable_of_finite (fun a : Option (Fin d) =>
    M.frozenCellMass f θ a / M.frozenCellMass f M.centerPoint a)).comp hf).aemeasurable.mul
    (M.measurable_density M.centerPoint)

/-- Same centre computation as `FrozenReferenceBridge.frozenDensity_self`, but under the
positive-range hypothesis only: `f x` is always a used label, so the pointwise division
`u_a(θ₀)/u_a(θ₀) = 1` is available without loading every label. -/
theorem frozenDensity_self_of_range (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
     (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f M.centerPoint a ≠ 0) :
    M.frozenDensity f M.centerPoint M.centerPoint = M.density M.center := by
  funext x
  rw [frozenDensity, div_self (hpos (f x) ⟨x, rfl⟩), one_mul]

/-- On `U` the finite-sum extension is the bridge file's `frozenSqrtMapAt`: the two are the
same `L²(μ)` element, so the derivative computed for `frozenSqrtExtension` is a derivative
for the frozen family of `FrozenReferenceBridge`. -/
theorem frozenSqrtExtension_eq_frozenSqrtMapAt (M : CentralDQMDensityModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) (θ : U) :
    M.frozenSqrtExtension f hf θ.val = M.frozenSqrtMapAt f hf M.centerPoint θ :=
  Lp.ext ((M.frozenSqrtExtension_coe f hf θ).trans
    (M.frozenSqrtMapAt_coe f hf M.centerPoint θ).symm)

/-- **The frozen family of `FrozenReferenceBridge`, as comparison data on `μ`.**  Every
field is one of the declarations above; the only hypothesis is the positive-range
convention, which is what the single-point `HasFDerivAt` needs. -/
noncomputable def frozenComparisonData (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f)
    (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f M.centerPoint a ≠ 0) :
    DQMComparisonData μ U M.centerPoint where
  density := fun θ => M.frozenDensity f M.centerPoint θ
  measurable_density := fun θ => M.aemeasurable_frozenDensity f hf θ
  probability := fun θ => M.isProbabilityMeasure_withDensity_frozenDensity_of_range hf hpos θ
  sqrtMap := M.frozenSqrtExtension f hf
  sqrtMap_eq := fun θ => M.frozenSqrtExtension_coe f hf θ
  tangent := M.frozenTangent f hf
  hasFDerivAt := M.frozenSqrtExtension_hasFDerivAt f hf hpos

/-- **`hroot` for the frozen comparison data, discharged.**  The frozen data's central
square root is the model's own `M.sqrtDensityMap M.centerPoint`, so comparing `M` with its frozen
version needs no common-reference hypothesis. -/
theorem frozenComparisonData_sqrtMap_center (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f M.centerPoint a ≠ 0) :
    (M.frozenComparisonData f hf hpos).sqrtMap M.center = M.sqrtDensityMap M.center := by
  refine Lp.ext (((M.frozenComparisonData f hf hpos).sqrtMap_eq M.centerPoint).trans ?_)
  filter_upwards [M.sqrtDensityMap_eq M.centerPoint] with x hx
  rw [hx]
  change Real.sqrt ((M.frozenDensity f M.centerPoint M.centerPoint) x : ℝ)
    = Real.sqrt (M.density M.center x : ℝ)
  rw [M.frozenDensity_self_of_range f hpos]

/-- **The gap that enters the comparison chain.**  Comparing the model with its frozen
version, the scalar of `frozenProduct_tv_limsup_le`'s `hgap` is
`‖M.derivative − M.frozenTangent f hf‖`, i.e. the distance from the model's tangent to
`t ↦ ½ ⟪s_𝒫, t⟫ √p₀`; the manuscript bounds it by `‖s₀ − s_𝒫‖`. -/
theorem tangent_gap_eq (M : CentralDQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f M.centerPoint a ≠ 0) :
    ‖(DQMComparisonData.ofCentralModel M).tangent
        - (M.frozenComparisonData f hf hpos).tangent‖
      = ‖M.derivative - M.frozenTangent f hf‖ := rfl

variable (M : CentralDQMDensityModel μ U)

/-- **The `L²(μ) → L²(P₀)` conversion (`∫√p₀`).**  Squaring and multiplying by the density
turns the `L²(μ)` integral of `u√p₀` into the `L²(P₀)` integral of `u`; the identity is
`dP₀ = p₀ dμ` with `p₀ = M.density M.center` and `(√p₀)² = p₀`.  It is what lets the
`L²(μ)`-norm of `M.derivative − M.frozenTangent f hf ` — whose pointwise form is
`½⟪s₀ − s_𝒫, h⟫ √p₀` — be read as the `L²(P₀)` norm of `½⟪s₀ − s_𝒫, h⟫`. -/
theorem frozenComparison_integral_sq_mul_sqrtDensity_eq  (u : X → ℝ) :
    (∫ x, (u x * Real.sqrt (M.density M.center x : ℝ)) ^ 2 ∂μ) =
      ∫ x, u x ^ 2 ∂(μ.withDensity fun x => (M.density M.center x : ENNReal)) := by
  rw [integral_withDensity_eq_integral_smul₀ (M.measurable_density M.centerPoint)]
  apply integral_congr_ae
  filter_upwards with x
  rw [NNReal.smul_def, smul_eq_mul, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
  ring

/-- **The `hgap` operator-norm bound.**  The frozen tangent is at distance at most `½‖s₀ − s_𝒫‖_{L²(P₀)}`
from the model's own tangent, uniformly over directions:
`‖M.derivative − M.frozenTangent f hf‖ ≤ ½√(∫ x, ‖s₀ x − c_{f x}‖² ∂P₀)`.

The proof is bookkeeping on the two pointwise forms (`frozenTangent_apply_coe` and
`M.derivative_eq`), the `L²` inner product (`L2.inner_def`, `real_inner_self_eq_norm_sq`),
the conversion above, `abs_real_inner_le_norm`, and `opNorm_le_bound`.  The only side
condition is that the residual `s₀ − c_{f·}` lies in `L²(P₀)`: `M.score.memLp` gives
`s₀ ∈ L²(P₀)` and `memLp_top_of_bound` plus `measurable_of_finite` gives the bounded cell-mean
field `x ↦ c_{f x} ∈ L²(P₀)` (the same pattern as `frozenCellWeight_memLp_top`).  No
positivity of cell masses is needed. -/
theorem frozenComparison_derivative_sub_frozenTangent_opNorm_le
    (f : X → Option (Fin d)) (hf : Measurable f) :
    ‖M.derivative - M.frozenTangent f hf‖ ≤
      (1 / 2) * Real.sqrt (∫ x, ‖M.score.toFun x - M.scoreCellMean f (f x)‖ ^ 2
        ∂(μ.withDensity fun x => (M.density M.center x : ENNReal))) := by
  set P₀ : Measure X := μ.withDensity fun x => (M.density M.center x : ENNReal) with hP₀
  haveI hP₀prob : IsProbabilityMeasure P₀ := hP₀ ▸ M.probability M.centerPoint
  set g : X → E p := fun x => M.score.toFun x - M.scoreCellMean f (f x) with hgdef
  have hc_asm : AEStronglyMeasurable (fun x => M.scoreCellMean f (f x)) P₀ :=
    (((measurable_of_finite (M.scoreCellMean f )).comp hf).aestronglyMeasurable)
  have hc_memLp : MemLp (fun x => M.scoreCellMean f (f x)) 2 P₀ :=
    MemLp.of_bound hc_asm
      (∑ a : Option (Fin d), ‖M.scoreCellMean f a‖)
      (Filter.Eventually.of_forall fun x =>
        Finset.single_le_sum (fun a _ => norm_nonneg _) (Finset.mem_univ (f x)))
  have hg_asm : AEStronglyMeasurable g P₀ := by
    rw [hgdef]
    exact M.score.memLp.aestronglyMeasurable.sub hc_asm
  have hg_memLp : MemLp g 2 P₀ := by
    rw [hgdef]
    exact M.score.memLp.sub hc_memLp
  have hg_int : Integrable (fun x => ‖g x‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq_norm hg_asm).mp hg_memLp
  have hT : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂P₀ := integral_nonneg fun x => sq_nonneg _
  have hCS : ∀ h : E p, (∫ x, ⟪g x, h⟫ ^ 2 ∂P₀) ≤ ‖h‖ ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂P₀ := by
    intro h
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (hg_int.const_mul (‖h‖ ^ 2)) ?_
    filter_upwards with x
    have h1 : |⟪g x, h⟫| ≤ ‖g x‖ * ‖h‖ := abs_real_inner_le_norm _ _
    nlinarith [h1, abs_nonneg ⟪g x, h⟫, norm_nonneg (g x), norm_nonneg h,
      sq_abs ⟪g x, h⟫, mul_nonneg (norm_nonneg (g x)) (norm_nonneg h)]
  have hnorm : ∀ h : E p, ‖(M.derivative - M.frozenTangent f hf ) h‖ ^ 2
      = (1 / 4 : ℝ) * ∫ x, ⟪g x, h⟫ ^ 2 ∂P₀ := by
    intro h
    have hae : (M.derivative - M.frozenTangent f hf ) h =ᵐ[μ]
        fun x => (1 / 2 : ℝ) * ⟪g x, h⟫ * Real.sqrt (M.density M.center x : ℝ) := by
      rw [sub_apply]
      filter_upwards [Lp.coeFn_sub (M.derivative h) (M.frozenTangent f hf h),
        M.derivative_eq h, M.frozenTangent_apply_coe f hf h] with x hsub hd hft
      rw [hsub, Pi.sub_apply, hd, hft]
      simp only [hgdef]
      rw [inner_sub_left]
      ring
    have htoP : (∫ x, ⟪g x, h⟫ ^ 2 * (M.density M.center x : ℝ) ∂μ)
        = ∫ x, ⟪g x, h⟫ ^ 2 ∂P₀ := by
      rw [hP₀, integral_withDensity_eq_integral_smul₀ (M.measurable_density M.centerPoint)]
      apply integral_congr_ae
      filter_upwards with x
      rw [NNReal.smul_def, smul_eq_mul, mul_comm]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    trans (1 / 4 : ℝ) * ∫ x, ⟪g x, h⟫ ^ 2 * (M.density M.center x : ℝ) ∂μ
    · rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hp : Real.sqrt (M.density M.center x : ℝ) ^ 2 = (M.density M.center x : ℝ) :=
        Real.sq_sqrt (NNReal.coe_nonneg _)
      calc ((1 / 2 : ℝ) * ⟪g x, h⟫ * Real.sqrt (M.density M.center x : ℝ)) ^ 2
          = ((1 / 2 : ℝ) * ⟪g x, h⟫) ^ 2 * Real.sqrt (M.density M.center x : ℝ) ^ 2 := by
            rw [mul_pow]
        _ = ((1 / 2 : ℝ) * ⟪g x, h⟫) ^ 2 * (M.density M.center x : ℝ) := by rw [hp]
        _ = (1 / 4 : ℝ) * (⟪g x, h⟫ ^ 2 * (M.density M.center x : ℝ)) := by ring
    · rw [htoP]
  have hS : 0 ≤ Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂P₀) := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hS) fun h => ?_
  have hstep : ‖(M.derivative - M.frozenTangent f hf ) h‖ ^ 2
      ≤ ((1 / 2) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂P₀) * ‖h‖) ^ 2 := by
    rw [hnorm h]
    have hsq : Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂P₀) ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂P₀ := Real.sq_sqrt hT
    calc (1 / 4 : ℝ) * ∫ x, ⟪g x, h⟫ ^ 2 ∂P₀
        ≤ (1 / 4 : ℝ) * (‖h‖ ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂P₀) := by linarith [hCS h]
      _ = ((1 / 2) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂P₀) * ‖h‖) ^ 2 := by
            rw [mul_pow, mul_pow, hsq]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hstep

end CentralDQMDensityModel

namespace DQMDensityModel

/-- The real-valued mass `P_θ(f ⁻¹' {a})` of a cell, for **every** `θ : E p` (not only
`θ ∈ U`).  Totality is what lets `frozenSqrtExtension` below be a genuine `E p → Lp ℝ 2 μ`
map, so that `HasFDerivAt` at `θ₀` can even be *stated*. -/
def cellMassReal (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ : E p)
    (a : Option (Fin d)) : ℝ :=
  (μ.withDensity (fun x => (M.density θ x : ENNReal))).real (f ⁻¹' {a})

/-- On the parameter domain the total cell mass is the `ℝ≥0` cell mass of
`FrozenReferenceBridge`. -/
theorem cellMassReal_coe (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ : U)
    (a : Option (Fin d)) :
    M.cellMassReal f θ.val a = (M.frozenCellMass f θ a : ℝ) := by
  exact CentralDQMDensityModel.cellMassReal_coe
    (M := M.toCentralDQM θ) (f := f) (θ := θ) (a := a)

/-- At the centre, nonvanishing of the total cell mass is nonvanishing of the cell's
`ℝ≥0` centre mass. -/
theorem cellMassReal_ne_zero_iff (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (θ : U) (a : Option (Fin d)) :
    M.cellMassReal f θ.val a ≠ 0 ↔ M.frozenCellMass f θ a ≠ 0 := by
  exact CentralDQMDensityModel.cellMassReal_ne_zero_iff
    (M := M.toCentralDQM θ) (f := f) (θ := θ) (a := a)

/-- The scalar square-root weight `√(P_θ(B_a)/P_{θ₀}(B_a))`, total in `θ`.  The inverse is
written multiplicatively so that the derivative below matches `HasFDerivAt.mul_const`
syntactically. -/
def cellWeightReal (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ : U) (θ : E p)
    (a : Option (Fin d)) : ℝ :=
  Real.sqrt (M.cellMassReal f θ a * (M.cellMassReal f θ₀.val a)⁻¹)

/-- On the parameter domain the total weight is the `FrozenReferenceBridge` weight. -/
theorem cellWeightReal_coe (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ θ : U)
    (a : Option (Fin d)) :
    M.cellWeightReal f θ₀ θ.val a = M.frozenCellWeight f θ₀ θ a := by
  exact CentralDQMDensityModel.cellWeightReal_coe
    (M := M.toCentralDQM θ₀) (f := f) (θ := θ) (a := a)

/-- The fixed `L²(μ)` vector `1_{B_a} √p₀`. -/
theorem cellVector_memLp (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (a : Option (Fin d)) :
    MemLp ((f ⁻¹' {a}).indicator fun x => Real.sqrt (M.density θ₀.val x : ℝ)) 2 μ := by
  exact CentralDQMDensityModel.cellVector_memLp
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (a := a)

/-- The fixed `L²(μ)` vector `1_{B_a} √p₀`, i.e. the indicator of the cell times the
central square root. -/
noncomputable def cellVector (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (a : Option (Fin d)) : Lp ℝ 2 μ :=
  MemLp.toLp _ (M.cellVector_memLp f hf θ₀ a)

theorem cellVector_coe (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (a : Option (Fin d)) :
    M.cellVector f hf θ₀ a =ᵐ[μ]
      fun x => (f ⁻¹' {a}).indicator (fun x => Real.sqrt (M.density θ₀.val x : ℝ)) x := by
  exact CentralDQMDensityModel.cellVector_coe
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (a := a)

/-- The cell mean of the central score: the manuscript's `E_{θ₀}(s₀ | B_a)`. -/
def scoreCellMean (M : DQMDensityModel μ U) (f : X → Option (Fin d)) (θ₀ : U)
    (a : Option (Fin d)) : E p :=
  finiteCellMean (μ.withDensity fun x => (M.density θ₀.val x : ENNReal)) f
    (M.score θ₀).toFun a

/-- The frozen square-root map, written as a finite sum over cells and hence defined on all
of `E p`.  On `U` it agrees with `frozenSqrtMapAt` of `FrozenReferenceBridge`
(`frozenSqrtExtension_coe`). -/
noncomputable def frozenSqrtExtension (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (θ : E p) : Lp ℝ 2 μ :=
  ∑ a : Option (Fin d), M.cellWeightReal f θ₀ θ a • M.cellVector f hf θ₀ a

/-- The frozen square-root density tangent at the centre, `t ↦ ½ ⟪s_𝒫, t⟫ √p₀`, as a finite sum
over cells. It is the derivative computed in `frozenSqrtExtension_hasFDerivAt`. -/
noncomputable def frozenTangent (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) : E p →L[ℝ] Lp ℝ 2 μ :=
  ∑ a : Option (Fin d),
    (((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f θ₀ a)).smulRight
      (M.cellVector f hf θ₀ a))

/-- On `U` the finite-sum extension is the frozen square-root density of
`FrozenReferenceBridge`. -/
theorem frozenSqrtExtension_coe (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (θ : U) :
    M.frozenSqrtExtension f hf θ₀ θ.val =ᵐ[μ]
      fun x => Real.sqrt (M.frozenDensity f θ₀ θ x : ℝ) := by
  exact CentralDQMDensityModel.frozenSqrtExtension_coe
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ := θ)

/-- The derivative of the cell mass is the centre mass times the cell-mean score pairing.
This is `boundedExpectation_hasFDerivAt` applied to `1_{B_a}`, with the cell mean extracted
by `finiteCellMean`. No positivity is needed for the *first-order* identity; it is only the
chain rule below that needs the centre mass to be invertible. -/
theorem cellMassReal_hasFDerivAt (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (a : Option (Fin d))
    (hpos : M.cellMassReal f θ₀.val a ≠ 0) :
    HasFDerivAt (fun θ : E p => M.cellMassReal f θ a)
      (M.cellMassReal f θ₀.val a • innerSL ℝ (M.scoreCellMean f θ₀ a)) θ₀.val := by
  exact CentralDQMDensityModel.cellMassReal_hasFDerivAt
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (a := a) (hpos := hpos)

/-- The scalar chain rule: `θ ↦ √(u_a(θ)/u_a(θ₀))` has derivative `½ ⟪c_a, ·⟫` at `θ₀`.
This is exactly where the centre cell mass must be invertible. -/
theorem cellWeightReal_hasFDerivAt (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (a : Option (Fin d))
    (hpos : M.cellMassReal f θ₀.val a ≠ 0) :
    HasFDerivAt (fun θ : E p => M.cellWeightReal f θ₀ θ a)
      ((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f θ₀ a)) θ₀.val := by
  exact CentralDQMDensityModel.cellWeightReal_hasFDerivAt
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (a := a) (hpos := hpos)

/-- Term-by-term differentiation of the frozen sum, on a cell the partition actually uses. -/
theorem cellTerm_hasFDerivAt (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (a : Option (Fin d))
    (hpos : M.frozenCellMass f θ₀ a ≠ 0) :
    HasFDerivAt (fun θ : E p => M.cellWeightReal f θ₀ θ a • M.cellVector f hf θ₀ a)
      (((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f θ₀ a)).smulRight
        (M.cellVector f hf θ₀ a)) θ₀.val := by
  exact CentralDQMDensityModel.cellTerm_hasFDerivAt
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (a := a) (hpos := hpos)

/-- Unused labels contribute nothing to either side: the cell is empty, so its weight and
its cell vector both vanish identically.  No positivity hypothesis is needed here. -/
theorem cellTerm_hasFDerivAt_of_not_mem_range (M : DQMDensityModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) (θ₀ : U) (a : Option (Fin d))
    (ha : a ∉ Set.range f) :
    HasFDerivAt (fun θ : E p => M.cellWeightReal f θ₀ θ a • M.cellVector f hf θ₀ a)
      (((1 / 2 : ℝ) • innerSL ℝ (M.scoreCellMean f θ₀ a)).smulRight
        (M.cellVector f hf θ₀ a)) θ₀.val := by
  exact CentralDQMDensityModel.cellTerm_hasFDerivAt_of_not_mem_range
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (a := a) (ha := ha)

/-- **The single-point Fréchet derivative of the frozen family.**  The manuscript's
`√p̄_{t,𝒫} = √p₀ + ½ tᵀs_𝒫√p₀ + r̄` at the centre, with the only hypothesis being that the
centre loads every used cell. -/
theorem frozenSqrtExtension_hasFDerivAt (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U)
    (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f θ₀ a ≠ 0) :
    HasFDerivAt (M.frozenSqrtExtension f hf θ₀) (M.frozenTangent f hf θ₀) θ₀.val := by
  exact CentralDQMDensityModel.frozenSqrtExtension_hasFDerivAt
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (hpos := hpos)

/-- **The frozen tangent, pointwise.**  Only the cell of `x` contributes, so the finite sum
collapses to the cell mean of `f x`. -/
theorem frozenTangent_apply_coe (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (h : E p) :
    M.frozenTangent f hf θ₀ h =ᵐ[μ] fun x =>
      (1 / 2 : ℝ) * ⟪M.scoreCellMean f θ₀ (f x), h⟫ * Real.sqrt (M.density θ₀.val x : ℝ) := by
  exact CentralDQMDensityModel.frozenTangent_apply_coe
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (h := h)

/-- **`FrozenReferenceBridge.lintegral_frozenDensity_eq_one` under the positive-range
hypothesis.**  Only the cells the partition actually uses need positive centre mass. -/
theorem lintegral_frozenDensity_eq_one_of_range (M : DQMDensityModel μ U)
    {f : X → Option (Fin d)} (hf : Measurable f) (θ₀ : U)
    (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f θ₀ a ≠ 0) (θ : U) :
    (∫⁻ x, (M.frozenDensity f θ₀ θ x : ENNReal) ∂μ) = 1 := by
  exact CentralDQMDensityModel.lintegral_frozenDensity_eq_one_of_range
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (hpos := hpos) (θ := θ)

/-- The frozen family is a probability family on the shared reference, under the
positive-range hypothesis. -/
theorem isProbabilityMeasure_withDensity_frozenDensity_of_range (M : DQMDensityModel μ U)
    {f : X → Option (Fin d)} (hf : Measurable f) (θ₀ : U)
    (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f θ₀ a ≠ 0) (θ : U) :
    IsProbabilityMeasure (μ.withDensity fun x => M.frozenDensity f θ₀ θ x) := by
  exact CentralDQMDensityModel.isProbabilityMeasure_withDensity_frozenDensity_of_range
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (hpos := hpos) (θ := θ)

/-- The frozen density is measurable: pointwise it is `c(f x) · p_{θ₀}(x)` with `c` a
function on the finite label set. -/
theorem aemeasurable_frozenDensity (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ θ : U) :
    AEMeasurable (fun x => M.frozenDensity f θ₀ θ x) μ := by
  exact CentralDQMDensityModel.aemeasurable_frozenDensity
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ := θ)

/-- Same centre computation as `FrozenReferenceBridge.frozenDensity_self`, but under the
positive-range hypothesis only: `f x` is always a used label, so the pointwise division
`u_a(θ₀)/u_a(θ₀) = 1` is available without loading every label. -/
theorem frozenDensity_self_of_range (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (θ₀ : U) (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f θ₀ a ≠ 0) :
    M.frozenDensity f θ₀ θ₀ = M.density θ₀.val := by
  exact CentralDQMDensityModel.frozenDensity_self_of_range
    (M := M.toCentralDQM θ₀) (f := f) (hpos := hpos)

/-- On `U` the finite-sum extension is the bridge file's `frozenSqrtMapAt`: the two are the
same `L²(μ)` element, so the derivative computed for `frozenSqrtExtension` is a derivative
for the frozen family of `FrozenReferenceBridge`. -/
theorem frozenSqrtExtension_eq_frozenSqrtMapAt (M : DQMDensityModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) (θ₀ θ : U) :
    M.frozenSqrtExtension f hf θ₀ θ.val = M.frozenSqrtMapAt f hf θ₀ θ := by
  exact CentralDQMDensityModel.frozenSqrtExtension_eq_frozenSqrtMapAt
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (θ := θ)

/-- **The frozen family of `FrozenReferenceBridge`, as comparison data on `μ`.**  Every
field is one of the declarations above; the only hypothesis is the positive-range
convention, which is what the single-point `HasFDerivAt` needs. -/
noncomputable def frozenComparisonData (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U)
    (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f θ₀ a ≠ 0) :
    DQMComparisonData μ U θ₀ where
  density := fun θ => M.frozenDensity f θ₀ θ
  measurable_density := fun θ => M.aemeasurable_frozenDensity f hf θ₀ θ
  probability := fun θ => M.isProbabilityMeasure_withDensity_frozenDensity_of_range hf θ₀ hpos θ
  sqrtMap := M.frozenSqrtExtension f hf θ₀
  sqrtMap_eq := fun θ => M.frozenSqrtExtension_coe f hf θ₀ θ
  tangent := M.frozenTangent f hf θ₀
  hasFDerivAt := M.frozenSqrtExtension_hasFDerivAt f hf θ₀ hpos

/-- **`hroot` for the frozen comparison data, discharged.**  The frozen data's central
square root is the model's own `M.sqrtDensityMap θ₀`, so comparing `M` with its frozen
version needs no common-reference hypothesis. -/
theorem frozenComparisonData_sqrtMap_center (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f θ₀ a ≠ 0) :
    (M.frozenComparisonData f hf θ₀ hpos).sqrtMap θ₀.val = M.sqrtDensityMap θ₀.val := by
  exact CentralDQMDensityModel.frozenComparisonData_sqrtMap_center
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (hpos := hpos)

/-- **The gap that enters the comparison chain.**  Comparing the model with its frozen
version, the scalar of `frozenProduct_tv_limsup_le`'s `hgap` is
`‖M.derivative θ₀ − M.frozenTangent f hf θ₀‖`, i.e. the distance from the model's tangent to
`t ↦ ½ ⟪s_𝒫, t⟫ √p₀`; the manuscript bounds it by `‖s₀ − s_𝒫‖`. -/
theorem tangent_gap_eq (M : DQMDensityModel μ U) (f : X → Option (Fin d))
    (hf : Measurable f) (θ₀ : U) (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f θ₀ a ≠ 0) :
    ‖(DQMComparisonData.ofModel M θ₀).tangent
        - (M.frozenComparisonData f hf θ₀ hpos).tangent‖
      = ‖M.derivative θ₀ - M.frozenTangent f hf θ₀‖ := by
  exact CentralDQMDensityModel.tangent_gap_eq
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (hpos := hpos)

variable (M : DQMDensityModel μ U)

/-- **The `L²(μ) → L²(P₀)` conversion (`∫√p₀`).**  Squaring and multiplying by the density
turns the `L²(μ)` integral of `u√p₀` into the `L²(P₀)` integral of `u`; the identity is
`dP₀ = p₀ dμ` with `p₀ = M.density θ₀.val` and `(√p₀)² = p₀`.  It is what lets the
`L²(μ)`-norm of `M.derivative θ₀ − M.frozenTangent f hf θ₀` — whose pointwise form is
`½⟪s₀ − s_𝒫, h⟫ √p₀` — be read as the `L²(P₀)` norm of `½⟪s₀ − s_𝒫, h⟫`. -/
theorem frozenComparison_integral_sq_mul_sqrtDensity_eq (θ₀ : U) (u : X → ℝ) :
    (∫ x, (u x * Real.sqrt (M.density θ₀.val x : ℝ)) ^ 2 ∂μ) =
      ∫ x, u x ^ 2 ∂(μ.withDensity fun x => (M.density θ₀.val x : ENNReal)) := by
  exact CentralDQMDensityModel.frozenComparison_integral_sq_mul_sqrtDensity_eq
    (M := M.toCentralDQM θ₀) (u := u)

/-- **The `hgap` operator-norm bound.**  The frozen tangent is at distance at most `½‖s₀ − s_𝒫‖_{L²(P₀)}`
from the model's own tangent, uniformly over directions:
`‖M.derivative θ₀ − M.frozenTangent f hf θ₀‖ ≤ ½√(∫ x, ‖s₀ x − c_{f x}‖² ∂P₀)`.

The proof is bookkeeping on the two pointwise forms (`frozenTangent_apply_coe` and
`M.derivative_eq`), the `L²` inner product (`L2.inner_def`, `real_inner_self_eq_norm_sq`),
the conversion above, `abs_real_inner_le_norm`, and `opNorm_le_bound`.  The only side
condition is that the residual `s₀ − c_{f·}` lies in `L²(P₀)`: `(M.score θ₀).memLp` gives
`s₀ ∈ L²(P₀)` and `memLp_top_of_bound` plus `measurable_of_finite` gives the bounded cell-mean
field `x ↦ c_{f x} ∈ L²(P₀)` (the same pattern as `frozenCellWeight_memLp_top`).  No
positivity of cell masses is needed. -/
theorem frozenComparison_derivative_sub_frozenTangent_opNorm_le
    (f : X → Option (Fin d)) (hf : Measurable f) (θ₀ : U) :
    ‖M.derivative θ₀ - M.frozenTangent f hf θ₀‖ ≤
      (1 / 2) * Real.sqrt (∫ x, ‖(M.score θ₀).toFun x - M.scoreCellMean f θ₀ (f x)‖ ^ 2
        ∂(μ.withDensity fun x => (M.density θ₀.val x : ENNReal))) := by
  exact CentralDQMDensityModel.frozenComparison_derivative_sub_frozenTangent_opNorm_le
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf)

end DQMDensityModel
end FormalDP
