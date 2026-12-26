import FormalDP.Probability.ConditionalRoot
import Mathlib.MeasureTheory.Function.FactorsThrough
import FormalDP.Statistics.DQM.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import FormalDP.Statistics.DQM.ConditionalDerivative
import FormalDP.Analysis.Lp

/-!
# Statistics / DQM / ObservedScore

Pullback along the observation map identifies derivatives and scores on the output space.
-/

section

/-! Output-space L² realizations of conditional square roots and tangent candidates. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Pullback along a measurable observation is a linear isometry for its output law. -/
def observationPullback {T : X → Y} (hT : Measurable T) :
    Lp ℝ 2 (μ.map T) →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ T ⟨hT, rfl⟩

omit [IsProbabilityMeasure μ] in
/-- A comap-measurable L² representative descends to the output L² space. -/
theorem exists_observationL2 {T : X → Y} (hT : Measurable T) {f : X → ℝ}
    (hf : StronglyMeasurable[mY.comap T] f) (hLp : MemLp f 2 μ) :
    ∃ g : Lp ℝ 2 (μ.map T), observationPullback hT g = hLp.toLp f := by
  obtain ⟨g, hg, he⟩ := hf.exists_eq_measurable_comp
  have hgm : MemLp g 2 (μ.map T) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hT.aemeasurable).mpr (he ▸ hLp)
  refine ⟨hgm.toLp g, ?_⟩
  apply Lp.ext
  have hmp : MeasurePreserving T μ (μ.map T) := ⟨hT, rfl⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving (hgm.toLp g) hmp,
    hmp.quasiMeasurePreserving.ae hgm.coeFn_toLp, hLp.coeFn_toLp] with x h1 h2 h3
  change (Lp.compMeasurePreserving T hmp (hgm.toLp g)) x = _
  simpa only [h1, Function.comp_apply, h2, h3] using
    (congrFun he x).symm

omit [IsProbabilityMeasure μ] in
/-- Conditional square roots have an output L² realization. -/
theorem exists_observedRoot {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) :
    ∃ g : Lp ℝ 2 (μ.map T), observationPullback hT g = conditionalRootLp hT.comap_le f := by
  apply exists_observationL2 hT
  exact Real.continuous_sqrt.comp_stronglyMeasurable stronglyMeasurable_condExp

/-- The output root is characterized uniquely by its pullback. -/
def observedRoot {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) : Lp ℝ 2 (μ.map T) :=
  (exists_observedRoot hT f).choose

omit [IsProbabilityMeasure μ] in
theorem observedRoot_pullback {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) :
    observationPullback hT (observedRoot hT f) = conditionalRootLp hT.comap_le f :=
  (exists_observedRoot hT f).choose_spec

theorem observedRoot_norm {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) :
    ‖observedRoot hT f‖ = ‖f‖ := by
  rw [← (observationPullback hT).norm_map, observedRoot_pullback, conditionalRootLp_norm]

/-- The sharp conditional-root contraction holds on the actual output distribution. -/
theorem observedRoot_norm_sub_le {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) :
    ‖observedRoot hT f - observedRoot hT g‖ ≤ ‖f - g‖ := by
  rw [← (observationPullback hT).norm_map, map_sub, observedRoot_pullback, observedRoot_pullback]
  exact conditionalRootLp_norm_sub_le hT.comap_le f g

/-- Tangent candidates likewise lie in the image of output pullback. -/
theorem exists_observedRootTangent {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) :
    ∃ k : Lp ℝ 2 (μ.map T), observationPullback hT k =
      conditionalRootTangentCLM hT.comap_le f g := by
  change ∃ k, observationPullback hT k =
    (conditionalRootTangent_memLp hT.comap_le (Lp.memLp f) (Lp.memLp g)).toLp _
  apply exists_observationL2 hT
  exact (stronglyMeasurable_condExp.measurable.div
    (Real.continuous_sqrt.comp_stronglyMeasurable stronglyMeasurable_condExp).measurable).stronglyMeasurable

/-- The uniquely characterized output tangent. -/
def observedRootTangent {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) :
    Lp ℝ 2 (μ.map T) := (exists_observedRootTangent hT f g).choose

theorem observedRootTangent_pullback {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) :
    observationPullback hT (observedRootTangent hT f g) = conditionalRootTangentCLM hT.comap_le f g :=
  (exists_observedRootTangent hT f g).choose_spec

theorem observedRootTangent_add {T : X → Y} (hT : Measurable T) (f g k : Lp ℝ 2 μ) :
    observedRootTangent hT f (g + k) = observedRootTangent hT f g + observedRootTangent hT f k := by
  apply (observationPullback hT).injective
  simp only [map_add, observedRootTangent_pullback]

theorem observedRootTangent_smul {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) (r : ℝ) :
    observedRootTangent hT f (r • g) = r • observedRootTangent hT f g := by
  apply (observationPullback hT).injective
  simp only [map_smul, observedRootTangent_pullback]

theorem observedRootTangent_norm_le {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) :
    ‖observedRootTangent hT f g‖ ≤ ‖g‖ := by
  rw [← (observationPullback hT).norm_map, observedRootTangent_pullback]
  exact conditionalRootTangentLp_norm_le hT.comap_le f g

/-- The tangent now maps to the actual output L² space. -/
def observedRootTangentCLM {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.map T) :=
  ({ toFun := observedRootTangent hT f
     map_add' := observedRootTangent_add hT f
     map_smul' := fun r g => by simpa using observedRootTangent_smul hT f g r } :
       Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 (μ.map T)).mkContinuous 1
    (fun g => by simpa using observedRootTangent_norm_le hT f g)

theorem observedRootTangentCLM_pullback {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) :
    observationPullback hT (observedRootTangentCLM hT f g) = conditionalRootTangentCLM hT.comap_le f g :=
  observedRootTangent_pullback hT f g

end FormalDP
end

end

section

/-! Eventwise energy identities linking output square roots to pushed-forward densities. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The chosen output L² representative pulls back to the conditional root almost everywhere. -/
theorem observedRoot_coe_comp {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) :
    (fun x => observedRoot hT f (T x)) =ᵐ[μ] conditionalRoot f (mY.comap T) μ := by
  have hmp : MeasurePreserving T μ (μ.map T) := ⟨hT, rfl⟩
  have he := Lp.coeFn_compMeasurePreserving (observedRoot hT f) hmp
  change observationPullback hT (observedRoot hT f) =ᵐ[μ]
    (fun x => observedRoot hT f (T x)) at he
  rw [observedRoot_pullback] at he
  exact he.symm.trans (conditionalRootLp_coe hT.comap_le f)

omit [IsProbabilityMeasure μ] in
/-- The output root is nonnegative almost everywhere, independently of its representative. -/
theorem observedRoot_nonneg {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) :
    ∀ᵐ y ∂μ.map T, 0 ≤ observedRoot hT f y := by
  apply (ae_map_iff hT.aemeasurable ?_).mpr
  · filter_upwards [observedRoot_coe_comp hT f] with x hx
    rw [hx]
    exact conditionalRoot_nonneg f x
  · exact measurableSet_le measurable_const (Lp.stronglyMeasurable _).measurable

/-- Output squared-root energy on an event equals input energy on its preimage. -/
theorem observedRoot_setIntegral_sq {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ)
    {s : Set Y} (hs : MeasurableSet s) :
    (∫ y in s, observedRoot hT f y ^ 2 ∂μ.map T) = ∫ x in T ⁻¹' s, f x ^ 2 ∂μ := by
  have hmeas : AEStronglyMeasurable (fun y => observedRoot hT f y ^ 2) (μ.map T) :=
    (Lp.memLp (observedRoot hT f)).integrable_sq.aestronglyMeasurable
  rw [setIntegral_map hs hmeas hT.aemeasurable]
  calc
    _ = ∫ x in T ⁻¹' s, μ[(fun x => f x ^ 2) | mY.comap T] x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (observedRoot_coe_comp hT f),
        ae_restrict_of_ae (conditionalRoot_sq (m := mY.comap T) f)] with x h1 h2
      rw [h1, h2]
    _ = _ := setIntegral_condExp hT.comap_le (Lp.memLp f).integrable_sq ⟨s, hs, rfl⟩

/-- Squaring the output root yields exactly the pushforward of the input squared-density measure. -/
theorem observedRoot_squared_density_law {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) :
    (μ.map T).withDensity (fun y => ENNReal.ofReal (observedRoot hT f y ^ 2)) =
      (μ.withDensity (fun x => ENNReal.ofReal (f x ^ 2))).map T := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ hs,
    withDensity_apply _ (hT hs)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Lp.memLp (observedRoot hT f)).integrable_sq.integrableOn
    (Filter.Eventually.of_forall fun y => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).integrable_sq.integrableOn
      (Filter.Eventually.of_forall fun x => sq_nonneg _), observedRoot_setIntegral_sq hT f hs]

/-- For a DQM model, the output squared root is a density of the actual observed probability law. -/
theorem DQMDensityModel.observed_squared_density_law {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) :
    (μ.map T).withDensity (fun y => ENNReal.ofReal (observedRoot hT (M.sqrtDensityMap θ.val) y ^ 2)) =
      (μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T := by
  rw [observedRoot_squared_density_law]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [M.sqrtDensityMap_eq θ] with x hx
  rw [hx, Real.sq_sqrt (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_coe_nnreal

end FormalDP
end

end

section

/-! Zero-density support and directional-score algebra on the observation space. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- The output tangent representative pulls back to the conditional tangent. -/
theorem observedRootTangent_coe_comp {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) :
    (fun x => observedRootTangent hT f g (T x)) =ᵐ[μ]
      conditionalRootTangent f g (mY.comap T) μ := by
  have hmp : MeasurePreserving T μ (μ.map T) := ⟨hT, rfl⟩
  have he := Lp.coeFn_compMeasurePreserving (observedRootTangent hT f g) hmp
  change observationPullback hT (observedRootTangent hT f g) =ᵐ[μ]
    (fun x => observedRootTangent hT f g (T x)) at he
  rw [observedRootTangent_pullback] at he
  exact he.symm.trans (conditionalRootTangentLp_coe hT.comap_le f g)

/-- The output tangent is zero on the zero output-density set, almost everywhere. -/
theorem observedRootTangent_zero_on_root_zero {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) :
    ∀ᵐ y ∂μ.map T, observedRoot hT f y = 0 → observedRootTangent hT f g y = 0 := by
  apply (ae_map_iff hT.aemeasurable ?_).mpr
  · filter_upwards [observedRoot_coe_comp hT f, observedRootTangent_coe_comp hT f g]
      with x hr ht hz
    rw [ht]
    exact conditionalRootTangent_zero f g x (hr.symm.trans hz)
  · simpa only [Set.compl_setOf, ← Set.setOf_or, imp_iff_not_or] using
      (measurableSet_eq_fun (Lp.stronglyMeasurable (observedRoot hT f)).measurable
        (measurable_const (a := (0 : ℝ)))).compl.union
      (measurableSet_eq_fun (Lp.stronglyMeasurable (observedRootTangent hT f g)).measurable
        (measurable_const (a := (0 : ℝ))))

/-- Directional-score candidate, with the total quotient convention at zero density. -/
def observedDirectionalScore {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) : Y → ℝ :=
  fun y => 2 * observedRootTangent hT f g y / observedRoot hT f y

theorem observedDirectionalScore_measurable {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) : Measurable (observedDirectionalScore hT f g) :=
  (measurable_const.mul (Lp.stronglyMeasurable _).measurable).div
    (Lp.stronglyMeasurable _).measurable

/-- Multiplying the score candidate by half the output root recovers the derivative. -/
theorem observedDirectionalScore_mul_root {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) :
    ∀ᵐ y ∂μ.map T, (1 / 2 : ℝ) * observedDirectionalScore hT f g y * observedRoot hT f y =
      observedRootTangent hT f g y := by
  filter_upwards [observedRootTangent_zero_on_root_zero hT f g] with y hy
  by_cases hz : observedRoot hT f y = 0
  · simp [observedDirectionalScore, hz, hy hz]
  · simp only [observedDirectionalScore]
    field_simp

/-- Weighted score energy equals four times tangent energy, including the zero-density region. -/
theorem observedDirectionalScore_energy {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) :
    ∀ᵐ y ∂μ.map T, observedDirectionalScore hT f g y ^ 2 * observedRoot hT f y ^ 2 =
      4 * observedRootTangent hT f g y ^ 2 := by
  filter_upwards [observedDirectionalScore_mul_root hT f g] with y hy
  have he := congrArg (fun z : ℝ => z ^ 2) hy
  nlinarith [he]

/-- The score candidate has integrable energy weighted by the output squared root. -/
theorem observedDirectionalScore_weighted_integrable {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) :
    Integrable (fun y => observedDirectionalScore hT f g y ^ 2 * observedRoot hT f y ^ 2)
      (μ.map T) :=
  ((Lp.memLp (observedRootTangent hT f g)).integrable_sq.const_mul 4).congr
    (by
      filter_upwards [observedDirectionalScore_energy hT f g] with y hy
      exact hy.symm)

/-- Weighted directional-score energy is at most four times input tangent energy. -/
theorem observedDirectionalScore_integral_energy_le {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) :
    (∫ y, observedDirectionalScore hT f g y ^ 2 * observedRoot hT f y ^ 2 ∂μ.map T) ≤
      4 * ‖g‖ ^ 2 := by
  rw [integral_congr_ae (observedDirectionalScore_energy hT f g), integral_const_mul,
    ← real_l2_norm_sq]
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (observedRootTangent_norm_le hT f g))
    (by norm_num)

end FormalDP
end

end

section

/-! Pairing preservation and centering of output directional-score candidates. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Multiplication by the conditional root cancels the tangent quotient, even at zero roots. -/
theorem conditionalRoot_mul_tangent {f g : X → ℝ} {m : MeasurableSpace X}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∀ᵐ x ∂μ, conditionalRoot f m μ x * conditionalRootTangent f g m μ x =
      μ[(fun x => f x * g x) | m] x := by
  filter_upwards [conditional_cross_zero_of_root_zero (m := m) hf hg] with x hx
  by_cases hz : conditionalRoot f m μ x = 0
  · simp [hz, hx hz]
  · simp only [conditionalRootTangent]
    exact mul_div_cancel₀ _ hz

/-- Root-tangent pairing on the output equals the original L² pairing. -/
theorem observedRoot_integral_pairing {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) :
    (∫ y, observedRoot hT f y * observedRootTangent hT f g y ∂μ.map T) =
      ∫ x, f x * g x ∂μ := by
  rw [integral_map hT.aemeasurable
    (integrable_product_of_memLp_two (Lp.memLp (observedRoot hT f))
      (Lp.memLp (observedRootTangent hT f g))).aestronglyMeasurable]
  calc
    _ = ∫ x, μ[(fun x => f x * g x) | mY.comap T] x ∂μ := by
      apply integral_congr_ae
      filter_upwards [observedRoot_coe_comp hT f, observedRootTangent_coe_comp hT f g,
        conditionalRoot_mul_tangent (m := mY.comap T) (Lp.memLp f) (Lp.memLp g)]
        with x h1 h2 h3
      rw [h1, h2, h3]
    _ = _ := integral_condExp hT.comap_le

/-- Weighted candidate score equals twice the root-tangent product. -/
theorem observedDirectionalScore_weighted_eq {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) :
    ∀ᵐ y ∂μ.map T, observedDirectionalScore hT f g y * observedRoot hT f y ^ 2 =
      2 * (observedRoot hT f y * observedRootTangent hT f g y) := by
  filter_upwards [observedDirectionalScore_mul_root hT f g] with y hy
  nlinarith [congrArg (fun z : ℝ => z * observedRoot hT f y) hy]

/-- The weighted candidate score has an integrable first moment. -/
theorem observedDirectionalScore_weighted_first_integrable {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) :
    Integrable (fun y => observedDirectionalScore hT f g y * observedRoot hT f y ^ 2)
      (μ.map T) := by
  apply ((integrable_product_of_memLp_two (Lp.memLp (observedRoot hT f))
    (Lp.memLp (observedRootTangent hT f g))).const_mul 2).congr
  filter_upwards [observedDirectionalScore_weighted_eq hT f g] with y hy
  exact hy.symm

/-- The weighted mean of the score candidate is twice the input root-tangent pairing. -/
theorem observedDirectionalScore_integral_weighted {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) :
    (∫ y, observedDirectionalScore hT f g y * observedRoot hT f y ^ 2 ∂μ.map T) =
      2 * ∫ x, f x * g x ∂μ := by
  rw [integral_congr_ae (observedDirectionalScore_weighted_eq hT f g), integral_const_mul,
    observedRoot_integral_pairing]

/-- DQM orthogonality centers the output directional-score candidate under squared-density weight. -/
theorem DQMDensityModel.observedDirectionalScore_weighted_centered {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) (h : E p) :
    (∫ y, observedDirectionalScore hT (M.sqrtDensityMap θ.val) (M.derivative θ h) y *
      observedRoot hT (M.sqrtDensityMap θ.val) y ^ 2 ∂μ.map T) = 0 := by
  rw [observedDirectionalScore_integral_weighted]
  have ho := M.derivative_orthogonal θ h
  rw [L2.inner_def] at ho
  have he : (∫ x, M.sqrtDensityMap θ.val x * M.derivative θ h x ∂μ) = 0 := by
    simpa only [Real.inner_apply, mul_comm] using ho
  rw [he, mul_zero]

/-- The same centering is expressed under the actual observed model probability law. -/
theorem DQMDensityModel.observedDirectionalScore_centered {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) (h : E p) :
    (∫ y, observedDirectionalScore hT (M.sqrtDensityMap θ.val) (M.derivative θ h) y
      ∂(μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T) = 0 := by
  rw [← M.observed_squared_density_law hT θ]
  rw [integral_withDensity_eq_integral_toReal_smul
    (((Lp.stronglyMeasurable (observedRoot hT (M.sqrtDensityMap θ.val))).measurable.pow_const 2).ennreal_ofReal)
    (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  simpa only [mul_comm] using M.observedDirectionalScore_weighted_centered hT θ h

end FormalDP
end

end

section

/-! Eventwise score identities for conditional-expectation identification. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- The output root-tangent pairing preserves integrals on every observation event. -/
theorem observedRoot_setIntegral_pairing {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ)
    {s : Set Y} (hs : MeasurableSet s) :
    (∫ y in s, observedRoot hT f y * observedRootTangent hT f g y ∂μ.map T) =
      ∫ x in T ⁻¹' s, f x * g x ∂μ := by
  rw [setIntegral_map hs
    (integrable_product_of_memLp_two (Lp.memLp (observedRoot hT f))
      (Lp.memLp (observedRootTangent hT f g))).aestronglyMeasurable hT.aemeasurable]
  calc
    _ = ∫ x in T ⁻¹' s, μ[(fun x => f x * g x) | mY.comap T] x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (observedRoot_coe_comp hT f),
        ae_restrict_of_ae (observedRootTangent_coe_comp hT f g),
        ae_restrict_of_ae (conditionalRoot_mul_tangent (m := mY.comap T) (Lp.memLp f) (Lp.memLp g))]
        with x h1 h2 h3
      rw [h1, h2, h3]
    _ = _ := setIntegral_condExp hT.comap_le (integrable_product_of_memLp_two (Lp.memLp f) (Lp.memLp g))
      ⟨s, hs, rfl⟩

/-- The weighted directional-score event integral is twice the original event pairing. -/
theorem observedDirectionalScore_setIntegral_weighted {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) {s : Set Y} (hs : MeasurableSet s) :
    (∫ y in s, observedDirectionalScore hT f g y * observedRoot hT f y ^ 2 ∂μ.map T) =
      2 * ∫ x in T ⁻¹' s, f x * g x ∂μ := by
  rw [integral_congr_ae (ae_restrict_of_ae (observedDirectionalScore_weighted_eq hT f g)),
    integral_const_mul, observedRoot_setIntegral_pairing hT f g hs]

/-- Eventwise score identity expressed under the output squared-density law. -/
theorem observedDirectionalScore_setIntegral_density {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) {s : Set Y} (hs : MeasurableSet s) :
    (∫ y in s, observedDirectionalScore hT f g y
      ∂(μ.map T).withDensity (fun y => ENNReal.ofReal (observedRoot hT f y ^ 2))) =
      2 * ∫ x in T ⁻¹' s, f x * g x ∂μ := by
  rw [restrict_withDensity hs]
  rw [integral_withDensity_eq_integral_toReal_smul
    (((Lp.stronglyMeasurable (observedRoot hT f)).measurable.pow_const 2).ennreal_ofReal)
    (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm] using
    observedDirectionalScore_setIntegral_weighted hT f g hs

/-- The actual observed score has the same event integrals as the input directional score. -/
theorem DQMDensityModel.observedDirectionalScore_setIntegral {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) (h : E p)
    {s : Set Y} (hs : MeasurableSet s) :
    (∫ y in s, observedDirectionalScore hT (M.sqrtDensityMap θ.val) (M.derivative θ h) y
      ∂(μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T) =
      ∫ x in T ⁻¹' s, ⟪(M.score θ).toFun x, h⟫
        ∂μ.withDensity (fun x => (M.density θ.val x : ENNReal)) := by
  rw [← M.observed_squared_density_law hT θ, observedDirectionalScore_setIntegral_density hT _ _ hs]
  rw [restrict_withDensity (hT hs), integral_withDensity_eq_integral_smul₀
    ((M.measurable_density θ).mono_measure Measure.restrict_le_self)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (M.derivative_eq θ h),
    ae_restrict_of_ae (M.sqrtDensityMap_eq θ)] with x hd hr
  rw [hd, hr]
  simp only [NNReal.smul_def, smul_eq_mul]
  have hsq := Real.sq_sqrt (NNReal.coe_nonneg (M.density θ.val x))
  calc
    _ = Real.sqrt (M.density θ.val x : ℝ) ^ 2 * ⟪(M.score θ).toFun x, h⟫ := by ring
    _ = _ := by rw [hsq]

end FormalDP
end

end

section

/-! Directional-score L² bounds under actual observed probability laws. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Weighted square integrability is L² integrability for the squared-root density measure. -/
theorem observedDirectionalScore_memLp {T : X → Y} (hT : Measurable T) (f g : Lp ℝ 2 μ) :
    MemLp (observedDirectionalScore hT f g) 2
      ((μ.map T).withDensity (fun y => ENNReal.ofReal (observedRoot hT f y ^ 2))) := by
  apply (memLp_two_iff_integrable_sq
    (observedDirectionalScore_measurable hT f g).aestronglyMeasurable).mpr
  rw [integrable_withDensity_iff_integrable_smul'
    (((Lp.stronglyMeasurable (observedRoot hT f)).measurable.pow_const 2).ennreal_ofReal)
    (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm] using
    observedDirectionalScore_weighted_integrable hT f g

/-- The squared-density law has a directional-score second moment bounded by input tangent energy. -/
theorem observedDirectionalScore_second_moment_le {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) :
    (∫ y, observedDirectionalScore hT f g y ^ 2
      ∂(μ.map T).withDensity (fun y => ENNReal.ofReal (observedRoot hT f y ^ 2))) ≤
      4 * ‖g‖ ^ 2 := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (((Lp.stronglyMeasurable (observedRoot hT f)).measurable.pow_const 2).ennreal_ofReal)
    (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm] using
    observedDirectionalScore_integral_energy_le hT f g

/-- DQM directional-score candidates belong to L² under the actual observed model law. -/
theorem DQMDensityModel.observedDirectionalScore_memLp {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) (h : E p) :
    MemLp (observedDirectionalScore hT (M.sqrtDensityMap θ.val) (M.derivative θ h)) 2
      ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T) := by
  rw [← M.observed_squared_density_law hT θ]
  exact FormalDP.observedDirectionalScore_memLp hT _ _

/-- DQM directional-score second moments contract relative to input Fisher information. -/
theorem DQMDensityModel.observedDirectionalScore_second_moment_le {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) (h : E p) :
    (∫ y, observedDirectionalScore hT (M.sqrtDensityMap θ.val) (M.derivative θ h) y ^ 2
      ∂(μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T) ≤
      inner ℝ h (fisherInformation (M.score θ) h) := by
  rw [← M.observed_squared_density_law hT θ]
  have hb := FormalDP.observedDirectionalScore_second_moment_le hT (M.sqrtDensityMap θ.val) (M.derivative θ h)
  rw [M.derivative_norm_sq θ h] at hb
  nlinarith

/-- Direction addition is respected almost everywhere by the score candidate. -/
theorem observedDirectionalScore_add {T : X → Y} (hT : Measurable T)
    (f g k : Lp ℝ 2 μ) :
    observedDirectionalScore hT f (g + k) =ᵐ[μ.map T]
      observedDirectionalScore hT f g + observedDirectionalScore hT f k := by
  have he := Lp.coeFn_add (observedRootTangent hT f g) (observedRootTangent hT f k)
  rw [← observedRootTangent_add] at he
  filter_upwards [he] with y hy
  simp only [observedDirectionalScore, Pi.add_apply, hy]
  ring

/-- Scalar multiplication is respected almost everywhere by the score candidate. -/
theorem observedDirectionalScore_smul {T : X → Y} (hT : Measurable T)
    (f g : Lp ℝ 2 μ) (r : ℝ) :
    observedDirectionalScore hT f (r • g) =ᵐ[μ.map T] r • observedDirectionalScore hT f g := by
  have he := Lp.coeFn_smul r (observedRootTangent hT f g)
  rw [← observedRootTangent_smul] at he
  filter_upwards [he] with y hy
  simp only [observedDirectionalScore, Pi.smul_apply, smul_eq_mul, hy]
  ring

end FormalDP
end

end

section

/-! Finite-coordinate reconstruction of the observed model's vector score. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {p : ℕ}

/-- A finite family of centered L² coordinates defines a centered Euclidean score. -/
def scoreFromCoordinates (c : Fin p → Y → ℝ) (hc : ∀ i, MemLp (c i) 2 ν)
    (hzero : ∀ i, ∫ y, c i y ∂ν = 0) : Score ν p where
  toFun y := ∑ i : Fin p, c i y • EuclideanSpace.basisFun (Fin p) ℝ i
  memLp := memLp_finsetSum _ (fun i _ => (hc i).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin p) ℝ i)))
  centered := by
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i hi
      rw [integral_smul_const, hzero i, zero_smul]
    · intro i hi
      exact ((hc i).integrable (by norm_num)).smul_const _

/-- The reconstruction has exactly the prescribed scalar coordinates. -/
theorem scoreFromCoordinates_apply (c : Fin p → Y → ℝ) (hc : ∀ i, MemLp (c i) 2 ν)
    (hzero : ∀ i, ∫ y, c i y ∂ν = 0) (y : Y) (j : Fin p) :
    (scoreFromCoordinates c hc hzero).toFun y j = c j y := by
  simp [scoreFromCoordinates, EuclideanSpace.basisFun_apply, Pi.single_apply]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Reconstruct the observed DQM score from the canonical coordinate directions. -/
def DQMDensityModel.observedVectorScore {U : Set (E p)} (M : DQMDensityModel μ U)
    {T : X → Y} (hT : Measurable T) (θ : U) :
    Score ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T) p := by
  letI : IsProbabilityMeasure ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  exact scoreFromCoordinates
    (fun i => observedDirectionalScore hT (M.sqrtDensityMap θ.val)
      (M.derivative θ (EuclideanSpace.basisFun (Fin p) ℝ i)))
    (fun i => M.observedDirectionalScore_memLp hT θ _)
    (fun i => M.observedDirectionalScore_centered hT θ _)

/-- Each coordinate is the already validated directional-score candidate. -/
theorem DQMDensityModel.observedVectorScore_apply {U : Set (E p)} (M : DQMDensityModel μ U)
    {T : X → Y} (hT : Measurable T) (θ : U) (y : Y) (i : Fin p) :
    (M.observedVectorScore hT θ).toFun y i =
      observedDirectionalScore hT (M.sqrtDensityMap θ.val)
        (M.derivative θ (EuclideanSpace.basisFun (Fin p) ℝ i)) y := by
  letI : IsProbabilityMeasure ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  apply scoreFromCoordinates_apply

/-- Each reconstructed score coordinate recovers the output derivative in its basis direction. -/
theorem DQMDensityModel.observedVectorScore_coordinate_tangent {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) (i : Fin p) :
    ∀ᵐ y ∂μ.map T, (1 / 2 : ℝ) * (M.observedVectorScore hT θ).toFun y i *
      observedRoot hT (M.sqrtDensityMap θ.val) y =
      observedRootTangent hT (M.sqrtDensityMap θ.val)
        (M.derivative θ (EuclideanSpace.basisFun (Fin p) ℝ i)) y := by
  simp only [M.observedVectorScore_apply]
  exact observedDirectionalScore_mul_root hT _ _

end FormalDP
end

end

section

/-! Full output-space differentiation, transported through observation pullback. -/
noncomputable section
open MeasureTheory
namespace FormalDP

/-- An isometric linear embedding detects the full derivative without being surjective. -/
theorem hasFDerivAt_comp_linearIsometry_iff
    {V W Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : W →ₗᵢ[ℝ] Y) {F : V → W} {A : V →L[ℝ] W} {θ : V} :
    HasFDerivAt (fun v => J (F v)) (J.toContinuousLinearMap.comp A) θ ↔
      HasFDerivAt F A θ := by
  simp only [hasFDerivAt_iff_tendsto, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  have he : (fun v => ‖v - θ‖⁻¹ * ‖J (F v) - J (F θ) - J (A (v - θ))‖) =
      (fun v => ‖v - θ‖⁻¹ * ‖F v - F θ - A (v - θ)‖) := by
    funext v
    rw [← map_sub, ← map_sub, J.norm_map]
  rw [he]

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- The output derivative pulls back exactly to the conditional derivative as an operator. -/
theorem observedRootTangentCLM_comp_pullback {T : X → Y} (hT : Measurable T)
    (f : Lp ℝ 2 μ) :
    (observationPullback hT).toContinuousLinearMap.comp (observedRootTangentCLM hT f) =
      conditionalRootTangentCLM hT.comap_le f := by
  apply ContinuousLinearMap.ext
  intro g
  exact observedRootTangentCLM_pullback hT f g

/-- Supported finite-dimensional L² maps descend with their full derivative to output space. -/
theorem observedRoot_hasFDerivAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {T : X → Y} (hT : Measurable T) {F : V → Lp ℝ 2 μ} {A : V →L[ℝ] Lp ℝ 2 μ}
    {θ : V} (hF : HasFDerivAt F A θ)
    (hs : ∀ v, ∀ᵐ x ∂μ, F θ x = 0 → A v x = 0) :
    HasFDerivAt (fun v => observedRoot hT (F v))
      ((observedRootTangentCLM hT (F θ)).comp A) θ := by
  apply (hasFDerivAt_comp_linearIsometry_iff (observationPullback hT)).mp
  simp only [observedRoot_pullback, ← ContinuousLinearMap.comp_assoc,
    observedRootTangentCLM_comp_pullback]
  exact conditionalRootLp_hasFDerivAt hT.comap_le hF hs

/-- The actual output L² square-root map of a DQM family has a full Fréchet derivative. -/
theorem DQMDensityModel.observed_hasFDerivAt {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) :
    HasFDerivAt (fun v => observedRoot hT (M.sqrtDensityMap v))
      ((observedRootTangentCLM hT (M.sqrtDensityMap θ.val)).comp (M.derivative θ)) θ.val :=
  observedRoot_hasFDerivAt hT (M.dqm θ) (M.derivative_zero_on_sqrtDensity_zero θ)

end FormalDP
end

end

section

/-! Arbitrary-direction identification of the observed DQM derivative. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℕ}


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The output derivative is half the score pairing times the output square root in every direction. -/
theorem DQMDensityModel.observed_derivative_eq {U : Set (E p)} (M : DQMDensityModel μ U)
    {T : X → Y} (hT : Measurable T) (θ : U) (h : E p) :
    ((observedRootTangentCLM hT (M.sqrtDensityMap θ.val)).comp (M.derivative θ)) h =ᵐ[μ.map T]
      fun y => (1 / 2 : ℝ) * ⟪(M.observedVectorScore hT θ).toFun y, h⟫ *
        observedRoot hT (M.sqrtDensityMap θ.val) y := by
  have hc : ∀ i : Fin p,
      ((observedRootTangentCLM hT (M.sqrtDensityMap θ.val)).comp (M.derivative θ))
        (EuclideanSpace.basisFun (Fin p) ℝ i) =ᵐ[μ.map T]
      fun y => (((1 / 2 : ℝ) * observedRoot hT (M.sqrtDensityMap θ.val) y) •
        (M.observedVectorScore hT θ).toFun y) i := by
    intro i
    filter_upwards [M.observedVectorScore_coordinate_tangent hT θ i] with y hy
    change observedRootTangent hT (M.sqrtDensityMap θ.val)
      (M.derivative θ (EuclideanSpace.basisFun (Fin p) ℝ i)) y = _
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← hy]
    ring
  have he := lpDerivative_apply_ae _ _ hc h
  filter_upwards [he] with y hy
  rw [hy]
  simp only [real_inner_smul_left]
  ring

end FormalDP
end

end
