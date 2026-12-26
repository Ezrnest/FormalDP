import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectivePartition.Coordinates

/-!
# Embedding finite profiles into the tangent space

The finite-dimensional isometry realizes the conditional expectation of the score.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace Matrix

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {p m : ℕ}

/-! ## §11 The isometric embedding `I_𝒫 : E_k ↪ E₀` -/

section Step1

theorem dpPartitionAeCountIff {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (q : A → Prop) : (∀ᵐ a ∂(Measure.count : Measure A), q a) ↔ ∀ a, q a := by
  rw [MeasureTheory.ae_iff]
  constructor
  · intro h a
    by_contra ha
    have hle : (Measure.count : Measure A) {a} ≤ (Measure.count : Measure A) {a | ¬ q a} :=
      measure_mono (Set.singleton_subset_iff.mpr ha)
    rw [Measure.count_singleton, h] at hle
    exact one_ne_zero (le_antisymm hle (by simp))
  · intro h
    have hset : {a : A | ¬ q a} = ∅ := by
      ext a
      simp [h a]
    rw [hset]
    simp

@[simp] theorem dpPartitionCoeFn_add {d : ℕ}
    (x y : Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) (a : Option (Fin d)) :
    (x + y) a = x a + y a :=
  (dpPartitionAeCountIff _).mp (Lp.coeFn_add x y) a

@[simp] theorem dpPartitionCoeFn_smul {d : ℕ} (c : ℝ)
    (x : Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) (a : Option (Fin d)) :
    (c • x) a = c * x a := by
  have h := (dpPartitionAeCountIff _).mp (Lp.coeFn_smul c x) a
  simpa only [Pi.smul_apply, smul_eq_mul] using h

@[simp] theorem dpPartitionCoeFn_zero {d : ℕ} (a : Option (Fin d)) :
    ((0 : Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) a) = 0 :=
  (dpPartitionAeCountIff _).mp (Lp.coeFn_zero ℝ 1
    (Measure.count : Measure (Option (Fin d)))) a

/-- The raw (manuscript-coordinate) cell coordinates of an element of the
half-scaled profile space `E_k`. -/
noncomputable def dpPartitionRawCellFunction {d : ℕ} (v : dpPartitionProfileSpace d) :
    Option (Fin d) → ℝ :=
  fun a => 2 * ((v : Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) a)

@[simp] theorem dpPartitionRawCellFunction_apply {d : ℕ} (v : dpPartitionProfileSpace d)
    (a : Option (Fin d)) :
    dpPartitionRawCellFunction v a =
      2 * ((v : Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) a) := rfl

theorem dpPartitionLpIntegral_eq_zero {d : ℕ} (v : dpPartitionProfileSpace d) :
    (∫ a, ((v : Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) :
      Option (Fin d) → ℝ) a ∂(Measure.count : Measure (Option (Fin d)))) = 0 := by
  rw [← L1.integral_eq_integral, L1.integral_eq]
  exact TangentL1.integral_zero v

theorem dpPartitionRawCellFunction_sum_zero {d : ℕ} (v : dpPartitionProfileSpace d) :
    (∑ a, dpPartitionRawCellFunction v a) = 0 := by
  simp only [dpPartitionRawCellFunction]
  rw [← Finset.mul_sum, ← integral_count, dpPartitionLpIntegral_eq_zero, mul_zero]

theorem dpPartitionRawCellFunction_mem {d : ℕ} (v : dpPartitionProfileSpace d) :
    dpPartitionRawCellFunction v ∈ dpZeroSumCells d := by
  rw [dpZeroSumCells_mem]
  exact dpPartitionRawCellFunction_sum_zero v

theorem dpPartitionRawCellFunction_add {d : ℕ} (v w : dpPartitionProfileSpace d) :
    dpPartitionRawCellFunction (v + w) =
      dpPartitionRawCellFunction v + dpPartitionRawCellFunction w := by
  funext a
  simp only [dpPartitionRawCellFunction, Pi.add_apply, Submodule.coe_add, dpPartitionCoeFn_add]
  ring

theorem dpPartitionRawCellFunction_smul {d : ℕ} (c : ℝ) (v : dpPartitionProfileSpace d) :
    dpPartitionRawCellFunction (c • v) = c • dpPartitionRawCellFunction v := by
  funext a
  simp only [dpPartitionRawCellFunction, Pi.smul_apply, Submodule.coe_smul, dpPartitionCoeFn_smul,
    smul_eq_mul]
  ring

theorem dpPartitionRawCellFunction_zero {d : ℕ} :
    dpPartitionRawCellFunction (0 : dpPartitionProfileSpace d) = 0 := by
  funext a
  simp only [dpPartitionRawCellFunction, Submodule.coe_zero, dpPartitionCoeFn_zero, mul_zero,
    Pi.zero_apply]

theorem dpPartitionRawCellFunction_injective {d : ℕ} :
    Function.Injective (dpPartitionRawCellFunction (d := d)) := by
  intro v w h
  refine Subtype.ext (Lp.ext ?_)
  exact (dpPartitionAeCountIff (fun a : Option (Fin d) =>
    ((v : Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) : Option (Fin d) → ℝ) a =
      ((w : Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) : Option (Fin d) → ℝ) a)).mpr
    (fun a => by
      have ha := congrFun h a
      simp only [dpPartitionRawCellFunction] at ha
      linarith)

/-- The raw cell-coordinate linear map `E_k → ℝ^k`; its image is `dpZeroSumCells d`
(the manuscript's `1ᵀx = 0`). -/
noncomputable def dpPartitionRawCellCoordinate (d : ℕ) :
    dpPartitionProfileSpace d →ₗ[ℝ] dpZeroSumCells d where
  toFun v := ⟨dpPartitionRawCellFunction v, dpPartitionRawCellFunction_mem v⟩
  map_add' v w := Subtype.ext (dpPartitionRawCellFunction_add v w)
  map_smul' c v := Subtype.ext (dpPartitionRawCellFunction_smul c v)

@[simp] theorem dpPartitionRawCellCoordinate_apply (d : ℕ) (v : dpPartitionProfileSpace d) :
    (dpPartitionRawCellCoordinate d v).1 = dpPartitionRawCellFunction v := rfl

theorem dpPartitionRawCellFunction_halfTangentCoordinate {d : ℕ} (g : Option (Fin d) → ℝ)
    (hg : Integrable g (Measure.count : Measure (Option (Fin d))))
    (hm : ∫ a, g a ∂(Measure.count : Measure (Option (Fin d))) = 0) :
    dpPartitionRawCellFunction (halfTangentCoordinate g hg hm) = g := by
  have hcoe : ((halfTangentCoordinate g hg hm :
      TangentL1 (Measure.count : Measure (Option (Fin d)))) :
      Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) = (1 / 2 : ℝ) • hg.toL1 g := by
    rw [halfTangentCoordinate]
    rfl
  have hae : ((halfTangentCoordinate g hg hm :
      TangentL1 (Measure.count : Measure (Option (Fin d)))) :
      Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) =ᵐ[Measure.count]
      fun b => (1 / 2 : ℝ) * g b := by
    rw [hcoe]
    refine (Lp.coeFn_smul (1 / 2 : ℝ) (hg.toL1 g)).trans ?_
    filter_upwards [Integrable.coeFn_toL1 hg] with b hb
    rw [Pi.smul_apply, smul_eq_mul, hb]
  funext a
  simp only [dpPartitionRawCellFunction]
  rw [(dpPartitionAeCountIff _).mp hae a]
  ring

theorem dpZeroSumCellsToTangent_rawCellCoordinate {d : ℕ} (v : dpPartitionProfileSpace d) :
    dpZeroSumCellsToTangent d (dpPartitionRawCellCoordinate d v) = v := by
  refine Subtype.ext ?_
  have hcoe : ((dpZeroSumCellsToTangent d (dpPartitionRawCellCoordinate d v) :
      TangentL1 (Measure.count : Measure (Option (Fin d)))) :
      Lp ℝ 1 (Measure.count : Measure (Option (Fin d)))) =
      (1 / 2 : ℝ) • (Integrable.toL1 (dpPartitionRawCellFunction v)
        (dpPartitionIntegrableCount (dpPartitionRawCellFunction v))) := by
    rw [dpZeroSumCellsToTangent]
    rfl
  rw [hcoe, Lp.ext_iff]
  refine (Lp.coeFn_smul (1 / 2 : ℝ) _).trans ?_
  filter_upwards [Integrable.coeFn_toL1
    (dpPartitionIntegrableCount (dpPartitionRawCellFunction v))] with a ha
  rw [Pi.smul_apply, smul_eq_mul, ha, dpPartitionRawCellFunction]
  ring

end Step1

section Step2

/-- The cell masses `π_{𝒫,a} = P₀(B_a)` of the finite measurable partition `f`,
as a function of the label.  This is the function the manuscript's
`I_𝒫 x = Σ_a (x_a/π_{𝒫,a}) 1_{B_a}` divides by. -/
def dpPartitionCellMass (P₀ : Measure X) {d : ℕ} (f : X → Option (Fin d)) :
    Option (Fin d) → ℝ :=
  fun a => (P₀ (f ⁻¹' {a})).toReal

theorem dpPartitionCellMass_nonneg (P₀ : Measure X) {d : ℕ} (f : X → Option (Fin d))
    (a : Option (Fin d)) : 0 ≤ dpPartitionCellMass P₀ f a := ENNReal.toReal_nonneg

theorem dpPartitionCellMass_eq_zero_iff (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (a : Option (Fin d)) :
    dpPartitionCellMass P₀ f a = 0 ↔ P₀ (f ⁻¹' {a}) = 0 := by
  rw [dpPartitionCellMass, ENNReal.toReal_eq_zero_iff]
  exact ⟨fun h => h.elim id (fun h => absurd h (measure_ne_top _ _)), Or.inl⟩

theorem dpPartitionCellMass_eq_zero_of_notMem_range (P₀ : Measure X) {d : ℕ}
    (f : X → Option (Fin d)) (a : Option (Fin d)) (ha : a ∉ Set.range f) :
    dpPartitionCellMass P₀ f a = 0 := by
  have hpre : f ⁻¹' {a} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun h => ha (h ▸ Set.mem_range_self x)
  rw [dpPartitionCellMass, hpre, measure_empty, ENNReal.toReal_zero]

/-- **`∀ a, π_{𝒫,a} ≠ 0`** is exactly "every label is used and every used cell has
positive `P₀`-mass".  This is the form of positivity that the embedding `I_𝒫` needs
(a null cell cannot carry a coordinate), and it is what the relabeling of `§10`
(`dpPartitionLabelEquiv` inside `dpPartition_exists_categoricalParameter_range`)
supplies for the effective alphabet. -/
theorem dpPartitionCellMass_ne_zero_iff (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (a : Option (Fin d)) :
    dpPartitionCellMass P₀ f a ≠ 0 ↔ a ∈ Set.range f ∧ P₀ (f ⁻¹' {a}) ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, fun h0 => h (by rw [dpPartitionCellMass, h0, ENNReal.toReal_zero])⟩
    by_contra ha
    exact h (dpPartitionCellMass_eq_zero_of_notMem_range P₀ f a ha)
  · rintro ⟨-, h0⟩ h
    rw [dpPartitionCellMass] at h
    rw [ENNReal.toReal_eq_zero_iff] at h
    rcases h with h1 | h1
    · exact h0 h1
    · exact absurd h1 (measure_ne_top _ _)

theorem dpPartitionCellMass_ne_zero_of_mem_range (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d))
    (hpos : ∀ a ∈ Set.range f, P₀ (f ⁻¹' {a}) ≠ 0) (a : Option (Fin d))
    (ha : a ∈ Set.range f) : dpPartitionCellMass P₀ f a ≠ 0 :=
  (ENNReal.toReal_ne_zero.mpr ⟨hpos a ha, measure_ne_top _ _⟩)

/-- **The cell-mass function agrees with the packaged categorical law.**  If
`P₀.map f = categoricalLaw q` then `π_{𝒫,a}` is the categorical weight of `a`. -/
theorem dpPartitionCellMass_eq_categoricalWeight (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f) (q : CategoricalParameter d)
    (hq : P₀.map f = categoricalLaw q) (a : Option (Fin d)) :
    dpPartitionCellMass P₀ f a = categoricalWeight (q : E d).ofLp a := by
  have hmap : P₀ (f ⁻¹' {a}) = categoricalLaw q {a} := by
    rw [← hq, Measure.map_apply hf (measurableSet_singleton a)]
  rw [dpPartitionCellMass, hmap, categoricalLaw_singleton,
    ENNReal.toReal_ofReal (le_of_lt (categoricalWeight_pos q a))]

/-- `ℝ≥0∞`-level form of the same agreement. -/
theorem dpPartitionCellMass_eq_categoricalLaw_apply (P₀ : Measure X)
    [IsProbabilityMeasure P₀] {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (q : CategoricalParameter d) (hq : P₀.map f = categoricalLaw q) (a : Option (Fin d)) :
    ENNReal.ofReal (dpPartitionCellMass P₀ f a) = categoricalLaw q {a} := by
  rw [dpPartitionCellMass, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← Measure.map_apply hf (measurableSet_singleton a), hq]

theorem dpPartitionCellMass_sum (P₀ : Measure X) [IsProbabilityMeasure P₀] {d : ℕ}
    (f : X → Option (Fin d)) (hf : Measurable f) :
    (∑ a, dpPartitionCellMass P₀ f a) = 1 := by
  have h := integral_comp_finite_fibers (P := P₀) f hf (fun _ : Option (Fin d) => (1 : ℝ))
  simp only [one_mul] at h
  change (∑ a, (P₀ (f ⁻¹' {a})).toReal) = 1
  rw [← h]
  simp

end Step2

section Step3

/-- The manuscript's `I_𝒫 g = Σ_a (g_a/π_{𝒫,a})·1_{B_a}` on raw cell coordinates
`g : ℝ^k`. -/
def dpPartitionCellFunction (P₀ : Measure X) {d : ℕ} (f : X → Option (Fin d))
    (g : Option (Fin d) → ℝ) : X → ℝ :=
  fun x => g (f x) / dpPartitionCellMass P₀ f (f x)

theorem dpPartitionCellFunction_eq_sum (P₀ : Measure X) {d : ℕ} (f : X → Option (Fin d))
    (g : Option (Fin d) → ℝ) :
    dpPartitionCellFunction P₀ f g =
      fun x => ∑ a, (g a / dpPartitionCellMass P₀ f a) *
        Set.indicator (f ⁻¹' {a}) (fun _ => (1 : ℝ)) x := by
  funext x
  simp only [dpPartitionCellFunction]
  rw [eq_comm]
  refine (Finset.sum_eq_single (f x) ?_ ?_).trans ?_
  · intro b _ hb
    have hx : x ∉ f ⁻¹' {b} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact fun h => hb h.symm
    rw [Set.indicator_of_notMem hx (fun _ => (1 : ℝ)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · rw [show (f ⁻¹' {f x}).indicator (fun _ => (1 : ℝ)) x = (fun _ => (1 : ℝ)) x from
      Set.indicator_of_mem (Set.mem_preimage.mpr rfl) (fun _ => (1 : ℝ)), mul_one]

theorem dpPartitionCellFunction_add (P₀ : Measure X) {d : ℕ} (f : X → Option (Fin d))
    (g k : Option (Fin d) → ℝ) :
    dpPartitionCellFunction P₀ f (g + k) =
      dpPartitionCellFunction P₀ f g + dpPartitionCellFunction P₀ f k := by
  funext x
  simp only [dpPartitionCellFunction, Pi.add_apply, add_div]

theorem dpPartitionCellFunction_smul (P₀ : Measure X) {d : ℕ} (f : X → Option (Fin d))
    (c : ℝ) (g : Option (Fin d) → ℝ) :
    dpPartitionCellFunction P₀ f (c • g) = c • dpPartitionCellFunction P₀ f g := by
  funext x
  simp only [dpPartitionCellFunction, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem dpPartitionCellFunction_zero (P₀ : Measure X) {d : ℕ} (f : X → Option (Fin d)) :
    dpPartitionCellFunction P₀ f (0 : Option (Fin d) → ℝ) = 0 := by
  funext x
  simp [dpPartitionCellFunction]

theorem dpPartitionCellFunction_neg (P₀ : Measure X) {d : ℕ} (f : X → Option (Fin d))
    (g : Option (Fin d) → ℝ) :
    dpPartitionCellFunction P₀ f (-g) = -dpPartitionCellFunction P₀ f g := by
  funext x
  simp only [dpPartitionCellFunction, Pi.neg_apply, neg_div]

theorem dpPartitionCellFunction_measurable (P₀ : Measure X) {d : ℕ}
    (f : X → Option (Fin d)) (hf : Measurable f) (g : Option (Fin d) → ℝ) :
    Measurable (dpPartitionCellFunction P₀ f g) :=
  show Measurable (fun x => (fun a => g a / dpPartitionCellMass P₀ f a) (f x)) from
    (measurable_of_finite (fun a => g a / dpPartitionCellMass P₀ f a)).comp hf

theorem dpPartitionCellFunction_integrable (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f) (g : Option (Fin d) → ℝ) :
    Integrable (dpPartitionCellFunction P₀ f g) P₀ := by
  refine Integrable.of_bound (dpPartitionCellFunction_measurable P₀ f hf g).aestronglyMeasurable
    (∑ a, ‖g a / dpPartitionCellMass P₀ f a‖) ?_
  filter_upwards with x
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun a : Option (Fin d) => ‖g a / dpPartitionCellMass P₀ f a‖)
    (fun b _ => norm_nonneg _) (Finset.mem_univ (f x))
  simpa only [dpPartitionCellFunction, Real.norm_eq_abs] using h

theorem dpPartitionCellFunction_integral (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (g : Option (Fin d) → ℝ) :
    (∫ x, dpPartitionCellFunction P₀ f g x ∂P₀) = ∑ a, g a := by
  rw [show dpPartitionCellFunction P₀ f g =
      fun x => (fun a : Option (Fin d) => g a / dpPartitionCellMass P₀ f a) (f x) from rfl,
    integral_comp_finite_fibers (P := P₀) f hf (fun a => g a / dpPartitionCellMass P₀ f a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dpPartitionCellMass]
  exact div_mul_cancel₀ _ (hpos a)

theorem dpPartitionCellFunction_norm_integral (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (g : Option (Fin d) → ℝ) :
    (∫ x, ‖dpPartitionCellFunction P₀ f g x‖ ∂P₀) = ∑ a, ‖g a‖ := by
  rw [show dpPartitionCellFunction P₀ f g =
      fun x => (fun a : Option (Fin d) => g a / dpPartitionCellMass P₀ f a) (f x) from rfl,
    integral_comp_finite_fibers (P := P₀) f hf
      (fun a => ‖g a / dpPartitionCellMass P₀ f a‖)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hden : ‖(P₀ (f ⁻¹' {a})).toReal‖ = (P₀ (f ⁻¹' {a})).toReal :=
    Real.norm_of_nonneg ENNReal.toReal_nonneg
  have hne : (P₀ (f ⁻¹' {a})).toReal ≠ 0 := hpos a
  rw [show dpPartitionCellMass P₀ f a = (P₀ (f ⁻¹' {a})).toReal from rfl, norm_div, hden]
  exact div_mul_cancel₀ _ hne

/-- **The conditional-expectation property of `I_𝒫`, in cell-integral form.**
The average of `I_𝒫 g` over the cell `B_a` is exactly the coordinate `g a`; for
`g = (B_𝒫 h)`'s coordinates this reads `∫_{B_a} I_𝒫(B_𝒫 h) = ∫_{B_a} hᵀs₀` — the
manuscript's `I_𝒫 B_𝒫 = E_{θ₀}(·|𝒫)` stated without needing a conditional-expectation
*operator* on `E₀`. -/
theorem dpPartitionCellFunction_setIntegral (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (g : Option (Fin d) → ℝ)
    (a : Option (Fin d)) :
    (∫ x in f ⁻¹' {a}, dpPartitionCellFunction P₀ f g x ∂P₀) = g a := by
  have hs : MeasurableSet (f ⁻¹' {a}) := hf (measurableSet_singleton a)
  have hconst : ∀ x ∈ f ⁻¹' {a},
      dpPartitionCellFunction P₀ f g x = g a / dpPartitionCellMass P₀ f a := by
    intro x hx
    simp only [dpPartitionCellFunction, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    rw [hx]
  rw [setIntegral_congr_fun hs hconst, setIntegral_const, smul_eq_mul, mul_comm]
  change g a / dpPartitionCellMass P₀ f a * dpPartitionCellMass P₀ f a = g a
  exact div_mul_cancel₀ _ (hpos a)

end Step3

section Step4

/-- The half-scaled `L¹` coordinate satisfies an almost-everywhere formula
(the integrability and zero-mean proofs are proof-irrelevant). -/
theorem dpHalfTangentCoordinate_coeFn {μ : Measure X} {g : X → ℝ} (hg : Integrable g μ)
    (hm : ∫ x, g x ∂μ = 0) :
    ((halfTangentCoordinate g hg hm : TangentL1 μ) : Lp ℝ 1 μ) =ᵐ[μ]
      fun x => (1 / 2 : ℝ) * g x := by
  rw [halfTangentCoordinate]
  simp only [Submodule.coe_smul, TangentL1.ofDerivative_coe]
  refine (Lp.coeFn_smul (1 / 2 : ℝ) (hg.toL1 g)).trans ?_
  filter_upwards [Integrable.coeFn_toL1 hg] with x hx
  rw [Pi.smul_apply, smul_eq_mul, hx]

theorem dpPartitionCellFunction_integral_zero (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (g : Option (Fin d) → ℝ)
    (hg : ∑ a, g a = 0) :
    (∫ x, dpPartitionCellFunction P₀ f g x ∂P₀) = 0 := by
  rw [dpPartitionCellFunction_integral P₀ f hf hpos g, hg]

/-- The underlying function of `I_𝒫`: `x ↦ (1/2)·g_{f x}/π_{𝒫,f x}` in `L¹(P₀)`. -/
noncomputable def dpPartitionEmbeddingFun (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) :
    dpPartitionProfileSpace d → TangentL1 P₀ :=
  fun v => halfTangentCoordinate (dpPartitionCellFunction P₀ f (dpPartitionRawCellFunction v))
    (dpPartitionCellFunction_integrable P₀ f hf _)
    (dpPartitionCellFunction_integral_zero P₀ f hf hpos _
      (dpPartitionRawCellFunction_sum_zero v))

theorem dpPartitionEmbeddingFun_apply (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (v : dpPartitionProfileSpace d) :
    dpPartitionEmbeddingFun P₀ f hf hpos v =
      halfTangentCoordinate (dpPartitionCellFunction P₀ f (dpPartitionRawCellFunction v))
        (dpPartitionCellFunction_integrable P₀ f hf _)
        (dpPartitionCellFunction_integral_zero P₀ f hf hpos _
          (dpPartitionRawCellFunction_sum_zero v)) := rfl

/-- The `L¹(P₀)` representative of `I_𝒫 v` is the `1/2`-scaled piecewise function
`x ↦ v`'s coordinate divided by the cell mass, almost everywhere. -/
theorem dpPartitionEmbeddingFun_coeFn (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (v : dpPartitionProfileSpace d) :
    ((dpPartitionEmbeddingFun P₀ f hf hpos v : TangentL1 P₀) : Lp ℝ 1 P₀) =ᵐ[P₀]
      fun x => (1 / 2 : ℝ) *
        dpPartitionCellFunction P₀ f (dpPartitionRawCellFunction v) x := by
  rw [dpPartitionEmbeddingFun_apply]
  exact dpHalfTangentCoordinate_coeFn
    (dpPartitionCellFunction_integrable P₀ f hf (dpPartitionRawCellFunction v))
    (dpPartitionCellFunction_integral_zero P₀ f hf hpos (dpPartitionRawCellFunction v)
      (dpPartitionRawCellFunction_sum_zero v))

/-- **`I_𝒫` — the manuscript's `E_k ↪ E₀` embedding.**
`I_𝒫 g = Σ_a (g_a/π_{𝒫,a})·1_{B_a}`, realized as the `1/2`-scaled `L¹(P₀)` coordinate
of the piecewise function `x ↦ g_{f x}/π_{𝒫,f x}`.

The hypothesis `hpos : ∀ a, π_{𝒫,a} ≠ 0` is *not* a weakening: writing
`g_a/π_{𝒫,a}` needs a nonzero denominator, and `dpPartitionCellMass_ne_zero_iff`
shows it is exactly "every label is used and every used cell is `P₀`-non-null".
Take `d`, `f` to be the effective-alphabet representative: `§10`'s relabeling in
`dpPartition_exists_categoricalParameter_range` produces `g : X → Option (Fin d')`
with `∀ a, P₀ (g ⁻¹' {a}) ≠ 0` on the nose (its local `hposg`), and the original
partition is recovered as `(P₀.map g).map (Subtype.val ∘ e)`.  Without `hpos` the
map `I_𝒫` is genuinely **not** an isometry: a null cell's coordinate `g_a ≠ 0`
contributes `|g_a|` to `‖g‖_{E_k}` but nothing to `‖I_𝒫 g‖_{E₀}`. -/
noncomputable def dpPartitionEmbedding (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) :
    dpPartitionProfileSpace d →ₗ[ℝ] TangentL1 P₀ where
  toFun := dpPartitionEmbeddingFun P₀ f hf hpos
  map_add' v w := by
    refine Subtype.ext (Lp.ext ?_)
    rw [Submodule.coe_add]
    filter_upwards [Lp.coeFn_add
        ((dpPartitionEmbeddingFun P₀ f hf hpos v : TangentL1 P₀) : Lp ℝ 1 P₀)
        ((dpPartitionEmbeddingFun P₀ f hf hpos w : TangentL1 P₀) : Lp ℝ 1 P₀),
      dpPartitionEmbeddingFun_coeFn P₀ f hf hpos (v + w),
      dpPartitionEmbeddingFun_coeFn P₀ f hf hpos v,
      dpPartitionEmbeddingFun_coeFn P₀ f hf hpos w] with x hadd h1 h2 h3
    simp only [hadd, Pi.add_apply, h1, h2, h3, dpPartitionRawCellFunction_add v w,
      dpPartitionCellFunction_add P₀ f (dpPartitionRawCellFunction v)
        (dpPartitionRawCellFunction w)]
    ring
  map_smul' c v := by
    refine Subtype.ext (Lp.ext ?_)
    rw [Submodule.coe_smul]
    filter_upwards [Lp.coeFn_smul c
        ((dpPartitionEmbeddingFun P₀ f hf hpos v : TangentL1 P₀) : Lp ℝ 1 P₀),
      dpPartitionEmbeddingFun_coeFn P₀ f hf hpos (c • v),
      dpPartitionEmbeddingFun_coeFn P₀ f hf hpos v] with x hsm h1 h2
    simp only [RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2,
      dpPartitionRawCellFunction_smul c v,
      dpPartitionCellFunction_smul P₀ f c (dpPartitionRawCellFunction v)]
    ring

theorem dpPartitionEmbedding_apply (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (v : dpPartitionProfileSpace d) :
    dpPartitionEmbedding P₀ f hf hpos v = dpPartitionEmbeddingFun P₀ f hf hpos v := rfl

/-- **The isometry `‖I_𝒫 x‖_{E₀} = ‖x‖_{E_k}`** (both the library norm, i.e. the
manuscript's half-`L¹` norm up to the common conversion factor `2`; the factor
`1/2` is already inside `halfTangentCoordinate` and is not applied twice). -/
theorem dpPartitionEmbedding_norm (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (v : dpPartitionProfileSpace d) :
    ‖dpPartitionEmbedding P₀ f hf hpos v‖ = ‖v‖ := by
  rw [dpPartitionEmbedding_apply, dpPartitionEmbeddingFun_apply, halfTangentCoordinate_norm,
    dpPartitionCellFunction_norm_integral P₀ f hf hpos]
  conv_rhs => rw [← dpZeroSumCellsToTangent_rawCellCoordinate (d := d) v]
  have hnorm := dpZeroSumCellsToTangent_norm d (dpPartitionRawCellCoordinate d v)
  rw [dpPartitionRawCellCoordinate_apply] at hnorm
  rw [hnorm]
  simp only [dpPartitionCellHalfNorm, Real.norm_eq_abs]

/-- The corresponding distance identity: `I_𝒫` is distance-preserving, which is
exactly what `dpProfileKernelPrecompose`'s `hI` consumes. -/
theorem dpPartitionEmbedding_dist_eq (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (v w : dpPartitionProfileSpace d) :
    dist (dpPartitionEmbedding P₀ f hf hpos v) (dpPartitionEmbedding P₀ f hf hpos w) =
      dist v w := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, dpPartitionEmbedding_norm]

/-- `I_𝒫` as a continuous linear map: it is an isometry, hence `1`-Lipschitz. -/
noncomputable def dpPartitionEmbeddingCLM (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) :
    dpPartitionProfileSpace d →L[ℝ] TangentL1 P₀ :=
  (dpPartitionEmbedding P₀ f hf hpos).mkContinuous 1 fun v => by
    rw [dpPartitionEmbedding_norm]
    exact le_of_eq (one_mul ‖v‖).symm

theorem dpPartitionEmbeddingCLM_apply (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (v : dpPartitionProfileSpace d) :
    dpPartitionEmbeddingCLM P₀ f hf hpos v = dpPartitionEmbedding P₀ f hf hpos v := by
  rw [dpPartitionEmbeddingCLM, LinearMap.mkContinuous_apply]

theorem dpPartitionEmbedding_measurable (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) :
    Measurable (dpPartitionEmbedding P₀ f hf hpos) := by
  have h : (dpPartitionEmbedding P₀ f hf hpos : dpPartitionProfileSpace d → TangentL1 P₀)
      = ⇑(dpPartitionEmbeddingCLM P₀ f hf hpos) := by
    funext v
    exact (dpPartitionEmbeddingCLM_apply P₀ f hf hpos v).symm
  rw [h]
  exact (dpPartitionEmbeddingCLM P₀ f hf hpos).continuous.measurable

end Step4

/-! ## §12 the almost-everywhere identity `I_𝒫 ∘ B_𝒫 = E_{θ₀}(· | σ f)`

The map `I_𝒫` is an isometric embedding
(§11) and inverts `B_𝒫` up to the conditional expectation
`E_{θ₀}(· | σ f)`.  The library has no conditional-expectation *operator* on
`TangentL1 P₀`, and **none is needed**: the identity is a genuine assertion at the
level of `L¹(P₀)` representatives, where both sides are honest equivalence classes,
and it is proved here in that form (`dpPartitionEmbeddingAe_coeFn_condExp`).

The factor `1/2` is the one already carried inside `halfTangentCoordinate`
(`dpHalfTangentCoordinate_coeFn`, §11): the representative of `I_𝒫 v` is
`(1/2) · (cell average function)`, so the identity reads
`(1/2)·E_{θ₀}(hᵀs₀ | σ f)`, with the `1/2` in the same place as in the isometry —
it is **not** applied a second time.

The proof needs **no** operator on `TangentL1 P₀`: it is the scalar cell-mean
identity `FormalDP.cellMean_eq_condExp` (`UpperBounds/DP/HistogramBias.lean`, itself
proved by `ae_eq_condExp_of_forall_setIntegral_eq` on the finite partition)
transported along the definitional identity
`dpPartitionCellFunction P₀ f g x = cellMean P₀ f g (f x)`, with the
`ℝ≥0∞`-positivity it asks for extracted from `hpos` by
`dpPartitionCellMass_ne_zero_iff`.  The per-cell property
`dpPartitionCellFunction_setIntegral` of §11 is the same statement in cell form.
(In this library `condExp` takes the σ-algebra *first*, `condExp m μ f` — the
notation is `μ[f | m]` — so the statement below is written in that order rather
than as `condExp μ m f`.)

As a corollary, `dpPartitionEmbeddingAe_dist_ambientScoreMap` **identifies** (not
merely bounds) the quantity `dist (I_𝒫 (B_𝒫 h)) (A h)` that the assembly's
`hApprox` of `Efficiency/DP/ProjectiveEndpoints.lean` consumes:

`dist (I_𝒫 (B_𝒫 h)) (A h) = ½ ∫ |E_{θ₀}(hᵀs₀ | σ f) − hᵀs₀| dP₀ = ambientNorm P₀ (…)`,

so `hApprox` becomes an estimable statement about the conditional-expectation
residual. -/

section Step5

/-- The raw cell coordinates of `B_𝒫 h` are its cell score vector: undoing the
`1/2`-scaled coordinate of §11 recovers exactly the manuscript's
`(B_𝒫 h)_a = ∫ x in f ⁻¹' {a}, ⟪s₀ x, h⟫ ∂P₀`. -/
theorem dpPartitionEmbeddingAe_rawCellFunction (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ}
    (f : X → Option (Fin d)) (hf : Measurable f) (h : E p) :
    dpPartitionRawCellFunction (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h) =
      dpPartitionCellScoreFunction P₀ s₀ f h := by
  rw [dpPartitionScoreMap_apply]
  exact dpPartitionRawCellFunction_halfTangentCoordinate _ _ _

/-- The `L¹(P₀)` representative of `A h = hᵀs₀` is `(1/2)` times the score
direction — the same factor convention as `dpHalfTangentCoordinate_coeFn`. -/
theorem dpPartitionEmbeddingAe_ambientScoreMap_coeFn (P₀ : Measure X)
    [IsProbabilityMeasure P₀] (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) (h : E p) :
    ((dpAmbientScoreMap P₀ s₀ hs₀ hcenter h : TangentL1 P₀) : Lp ℝ 1 P₀) =ᵐ[P₀]
      fun x => (1 / 2 : ℝ) * ⟪s₀ x, h⟫ := by
  rw [dpAmbientScoreMap, LinearMap.mkContinuous_apply]
  exact dpHalfTangentCoordinate_coeFn (g := fun x => ⟪s₀ x, h⟫) (hs₀.inner_const h)
    (dpAmbientScoreDirection_integral_zero P₀ s₀ hs₀ hcenter h)

/-- **The conditional-expectation property of `I_𝒫`.**  The normalized cell
average of the score direction, `x ↦ (B_𝒫 h)_{f x}/π_{𝒫,f x}`, is a version of
`E_{θ₀}(hᵀs₀ | σ f)`.  This is the manuscript's `I_𝒫 ∘ B_𝒫 = E_{θ₀}(· | σ f)` at
the level of the raw piecewise function, and is the only input below.

It is the scalar cell mean `cellMean_eq_condExp` of `UpperBounds/DP/HistogramBias`
(`UpperBounds` is visible from `Efficiency`), transported along the definitional
identity `dpPartitionCellFunction P₀ f g x = cellMean P₀ f g (f x)`; the
`ℝ≥0∞`-positivity that lemma wants is extracted from `hpos` by
`dpPartitionCellMass_ne_zero_iff`.  No centre hypothesis is needed: the
conditional mean of the score direction does not see `∫ s₀`. -/
theorem dpPartitionEmbeddingAe_cellFunction_condExp (P₀ : Measure X)
    [IsProbabilityMeasure P₀] (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    {d : ℕ} (f : X → Option (Fin d))
    (hf : Measurable f) (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (h : E p) :
    dpPartitionCellFunction P₀ f (dpPartitionCellScoreFunction P₀ s₀ f h) =ᵐ[P₀]
      P₀[(fun x => ⟪s₀ x, h⟫) | MeasurableSpace.comap f inferInstance] := by
  have hcell : dpPartitionCellFunction P₀ f (dpPartitionCellScoreFunction P₀ s₀ f h) =
      fun x => cellMean P₀ f (fun x => ⟪s₀ x, h⟫) (f x) := by
    funext x
    rw [dpPartitionCellFunction, dpPartitionCellScoreFunction, cellMean, dpPartitionCellMass,
      Measure.real, inv_mul_eq_div]
  rw [hcell]
  exact cellMean_eq_condExp f hf
    (fun c => ((dpPartitionCellMass_ne_zero_iff P₀ f c).mp (hpos c)).2)
    (fun x => ⟪s₀ x, h⟫) (hs₀.inner_const h)

/-- **`I_𝒫 ∘ B_𝒫 = E_{θ₀}(· | σ f)`, almost everywhere.**  The `L¹(P₀)`
representatives of the two sides agree `P₀`-almost everywhere; this is the second
of the manuscript's two assertions about `I_𝒫`, and it needs no
conditional-expectation operator on `TangentL1 P₀`.  The factor `1/2` is the one
already inside `halfTangentCoordinate` (§11) and multiplies the conditional
expectation.

(The statement is written with the library's own notation `μ[f | m]`, i.e.
`condExp m μ f`: the σ-algebra comes **first** in the library's argument order.) -/
theorem dpPartitionEmbeddingAe_coeFn_condExp (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (s₀ : X → E p) (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ}
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (h : E p) :
    ((dpPartitionEmbedding P₀ f hf hpos
        (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h) : TangentL1 P₀) : Lp ℝ 1 P₀) =ᵐ[P₀]
      fun x => (1 / 2 : ℝ) *
        P₀[(fun x => ⟪s₀ x, h⟫) | MeasurableSpace.comap f inferInstance] x := by
  rw [dpPartitionEmbedding_apply]
  filter_upwards [dpPartitionEmbeddingFun_coeFn P₀ f hf hpos
      (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h),
    dpPartitionEmbeddingAe_cellFunction_condExp P₀ s₀ hs₀ f hf hpos h] with x h1 h2
  rw [h1, dpPartitionEmbeddingAe_rawCellFunction P₀ s₀ hs₀ hcenter f hf h, h2]

/-- **The assembly's `hApprox` quantity, identified.**  With `I := dpPartitionEmbedding`,
`B := dpPartitionScoreMap` and `A := dpAmbientScoreMap`, the distance that
`Efficiency/DP/ProjectiveEndpoints.lean`'s `hApprox` bounds is exactly the
`E₀`-norm of the score residual `E_{θ₀}(hᵀs₀ | σ f) − hᵀs₀`:

`dist (I_𝒫 (B_𝒫 h)) (A h) = ½ ∫ |E_{θ₀}(hᵀs₀ | σ f) − hᵀs₀| dP₀`.

This turns `hApprox` into an *estimable* quantity; the quantitative upper bound
`≤ (c_R/2)‖s₀ − s_𝒫‖_{L²(P₀)}` (`lem:score-approximating-partitions`) is proved
in §13 (`dpPartitionEmbeddingAe_dist_le_windowRadius_mul`). -/
theorem dpPartitionEmbeddingAe_dist_ambientScoreMap (P₀ : Measure X)
    [IsProbabilityMeasure P₀] (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d))
    (hf : Measurable f) (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (h : E p) :
    dist (dpPartitionEmbedding P₀ f hf hpos
        (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h))
      (dpAmbientScoreMap P₀ s₀ hs₀ hcenter h) =
      ambientNorm P₀ (fun x =>
        P₀[(fun x => ⟪s₀ x, h⟫) | MeasurableSpace.comap f inferInstance] x - ⟪s₀ x, h⟫) := by
  have hA := dpPartitionEmbeddingAe_ambientScoreMap_coeFn P₀ s₀ hs₀ hcenter h
  have hsub : (((dpPartitionEmbedding P₀ f hf hpos
          (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h) - dpAmbientScoreMap P₀ s₀ hs₀ hcenter h :
          TangentL1 P₀) : Lp ℝ 1 P₀)) =ᵐ[P₀]
      fun x => (1 / 2 : ℝ) *
        (P₀[(fun x => ⟪s₀ x, h⟫) | MeasurableSpace.comap f inferInstance] x - ⟪s₀ x, h⟫) := by
    rw [Submodule.coe_sub]
    filter_upwards [Lp.coeFn_sub
        ((dpPartitionEmbedding P₀ f hf hpos
          (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h) : TangentL1 P₀) : Lp ℝ 1 P₀)
        ((dpAmbientScoreMap P₀ s₀ hs₀ hcenter h : TangentL1 P₀) : Lp ℝ 1 P₀),
      dpPartitionEmbeddingAe_coeFn_condExp P₀ s₀ hs₀ hcenter f hf hpos h, hA] with x h0 h1 h2
    rw [h0, Pi.sub_apply, h1, h2]
    ring
  have hnorm : ‖(dpPartitionEmbedding P₀ f hf hpos
        (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h) - dpAmbientScoreMap P₀ s₀ hs₀ hcenter h :
        TangentL1 P₀)‖ = ‖(((dpPartitionEmbedding P₀ f hf hpos
        (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h) - dpAmbientScoreMap P₀ s₀ hs₀ hcenter h :
        TangentL1 P₀) : Lp ℝ 1 P₀))‖ := rfl
  have hhalf : (∫ x, ‖(1 / 2 : ℝ) *
        (P₀[(fun x => ⟪s₀ x, h⟫) | MeasurableSpace.comap f inferInstance] x - ⟪s₀ x, h⟫)‖ ∂P₀) =
      ∫ x, (1 / 2 : ℝ) *
        |P₀[(fun x => ⟪s₀ x, h⟫) | MeasurableSpace.comap f inferInstance] x - ⟪s₀ x, h⟫| ∂P₀ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.norm_eq_abs])
  rw [dist_eq_norm, hnorm, L1.norm_eq_integral_norm, ambientNorm]
  refine ((integral_congr_ae ?_).trans hhalf).trans ?_
  · filter_upwards [hsub] with x hx
    rw [hx]
  · rw [integral_const_mul]
    ring

/-- The literal half-integral form of `dpPartitionEmbeddingAe_dist_ambientScoreMap`:
the `E₀` distance is half the `L¹(P₀)` norm of the conditional-expectation
residual. -/
theorem dpPartitionEmbeddingAe_dist_ambientScoreMap_eq_half_integral (P₀ : Measure X)
    [IsProbabilityMeasure P₀] (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d))
    (hf : Measurable f) (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (h : E p) :
    dist (dpPartitionEmbedding P₀ f hf hpos
        (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h))
      (dpAmbientScoreMap P₀ s₀ hs₀ hcenter h) =
      (1 / 2 : ℝ) * ∫ x,
        |P₀[(fun x => ⟪s₀ x, h⟫) | MeasurableSpace.comap f inferInstance] x - ⟪s₀ x, h⟫| ∂P₀ := by
  rw [dpPartitionEmbeddingAe_dist_ambientScoreMap P₀ s₀ hs₀ hcenter f hf hpos h, ambientNorm]
  ring

/-! ### §12a the effective-alphabet bridge for `I_𝒫`'s positivity hypothesis

`dpPartitionEmbedding` (and hence `dpPartitionEmbeddingAe_coeFn_condExp` above)
asks for `hpos : ∀ a, π_{𝒫,a} ≠ 0`, which by `dpPartitionCellMass_ne_zero_iff` is
exactly "every label is used and every used cell is `P₀`-non-null".  The
model-side partition produced by §10 supplies positivity only on
`Set.range f`; the bridge below performs the relabeling and returns a partition
`g` on the effective alphabet with `∀ a, π_{𝒫',a} ≠ 0` **and** the same cells.

**Direction of the inequality.** `structure DPFinitePartition`
carries only `{d, f, measurable_f}` — no positivity field.  Hence
`dpProjectivePartitionConstant`'s `⨅_𝒫` ranges over **all** measurable finite
partitions, while the all-positive normal forms are only a *subclass*; the
infimum over a subclass is `≥` the full infimum, so replacing the full `⨅` by the
all-positive one requires an additional argument. The result here
gives relabeling, positivity and identical cells. Equality of the
partition constants `mfC_𝒫(f) = mfC_{𝒫'}(g)` requires a separate proof. -/

/-- **The effective-alphabet bridge.**  From a finite measurable partition whose
*used* cells are all `P₀`-non-null, produce a relabeled partition `g` on the
effective alphabet `Option (Fin (|range f| − 1))` with `∀ a, π_{𝒫',a} ≠ 0`, the
same label correspondence `g ⁻¹' {a} = f ⁻¹' {(e a).val}`, the same cells
(`f x = f x' ↔ g x = g x'`) and `Set.range g = Set.univ`. -/
theorem dpPartitionEmbeddingAe_exists_positive_partition (P₀ : Measure X)
    [IsProbabilityMeasure P₀] {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos_range : ∀ a ∈ Set.range f, P₀ (f ⁻¹' {a}) ≠ 0) :
    ∃ (d' : ℕ) (e : Option (Fin d') ≃ Set.range f) (g : X → Option (Fin d'))
      (_ : Measurable g),
      (∀ x, f x = (e (g x)).val) ∧
      (∀ a : Option (Fin d'), g ⁻¹' {a} = f ⁻¹' {(e a).val}) ∧
      (∀ a, dpPartitionCellMass P₀ g a ≠ 0) ∧
      (∀ x x', f x = f x' ↔ g x = g x') ∧
      Set.range g = Set.univ := by
  classical
  let C : Set (Option (Fin d)) := Set.range f
  haveI : Fintype C := (Set.finite_univ.subset (Set.subset_univ C)).fintype
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P₀
  haveI : Nonempty C := ⟨⟨f x₀, Set.mem_range_self x₀⟩⟩
  let e : Option (Fin (Fintype.card C - 1)) ≃ C := dpPartitionLabelEquiv C
  let φ : Option (Fin d) → Option (Fin (Fintype.card C - 1)) :=
    fun a => if h : a ∈ C then e.symm ⟨a, h⟩ else none
  let g : X → Option (Fin (Fintype.card C - 1)) := φ ∘ f
  have hg : Measurable g := (measurable_of_countable φ).comp hf
  have hgx : ∀ x, g x = e.symm ⟨f x, Set.mem_range_self x⟩ := fun x =>
    dite_eq_left (Set.mem_range_self x)
  have hfe : ∀ x, f x = (e (g x)).val := by
    intro x
    rw [hgx x]
    simp
  have hfiber : ∀ a : Option (Fin (Fintype.card C - 1)),
      g ⁻¹' {a} = f ⁻¹' {(e a).val} := by
    intro a
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h1 : e (g x) = e a := by rw [hx]
      rw [hgx x] at h1
      simp only [Equiv.apply_symm_apply] at h1
      simpa using congrArg Subtype.val h1
    · intro hx
      rw [hgx x]
      have h2 : (⟨f x, Set.mem_range_self x⟩ : C) = e a := Subtype.ext hx
      rw [h2, Equiv.symm_apply_apply]
  have hmem : ∀ a : Option (Fin (Fintype.card C - 1)), a ∈ Set.range g := by
    intro a
    obtain ⟨x, hx⟩ := (e a).2
    refine ⟨x, ?_⟩
    have h2 : (⟨f x, Set.mem_range_self x⟩ : C) = e a := Subtype.ext hx
    rw [hgx x, h2, Equiv.symm_apply_apply]
  refine ⟨Fintype.card C - 1, e, g, hg, hfe, hfiber, ?_, ?_, ?_⟩
  · intro a
    refine (dpPartitionCellMass_ne_zero_iff P₀ g a).mpr ⟨hmem a, ?_⟩
    rw [hfiber a]
    exact hpos_range (e a).val (e a).2
  · intro x x'
    constructor
    · intro h
      have h2 : (⟨f x, Set.mem_range_self x⟩ : C) = ⟨f x', Set.mem_range_self x'⟩ :=
        Subtype.ext h
      rw [hgx x, hgx x', h2]
    · intro h
      have h1 : e (g x) = e (g x') := congrArg e h
      rw [hgx x, hgx x', Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
      exact congrArg Subtype.val h1
  · ext a
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact hmem a

end Step5

end FormalDP
