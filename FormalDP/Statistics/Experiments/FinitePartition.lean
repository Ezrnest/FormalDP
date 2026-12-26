import FormalDP.Statistics.Scores.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import FormalDP.Statistics.Scores.Conditional
import FormalDP.Statistics.Models.Categorical.Model
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import FormalDP.Statistics.DensityModels.Differentiation
import FormalDP.Statistics.DensityModels.CentralL1
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.ConditionalProbability

/-!
# Statistics / Experiments / FinitePartition

Conditional means on finite partitions approximate the score and determine cell mass derivatives.
-/

section

/-! Actual conditional means on finite positive-mass partitions. -/
noncomputable section
open MeasureTheory
attribute [local instance] Classical.propDecidable
namespace FormalDP
variable {X C : Type*} [mX : MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C] {P : Measure X}
  [IsProbabilityMeasure P] {p : ℕ}

omit [IsProbabilityMeasure P] in
/-- Decompose integration on a union of cells into its actual cell integrals. -/
theorem setIntegral_finite_fibers {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : X → C) (hf : Measurable f)
    (s : X → F) (hs : Integrable s P) (D : Set C) :
    (∫ x in f ⁻¹' D, s x ∂P) = ∑ c ∈ Finset.univ.filter (fun c => c ∈ D), ∫ x in f ⁻¹' {c}, s x ∂P := by
  classical
  have hu : (⋃ c ∈ Finset.univ.filter (fun c => c ∈ D), f ⁻¹' {c}) = f ⁻¹' D := by
    ext x; simp
  rw [← hu]
  apply integral_biUnion_finset
  · intro c hc; exact hf (measurableSet_singleton c)
  · intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.symm.trans hy)
  · intro c hc; exact hs.integrableOn

/-- Decompose the integral of a function of a finite-valued measurable map into
its cell masses.  This is the whole-space form of `setIntegral_finite_fibers`,
used by the finite histogram input of `eq:finite-histogram-input`. -/
theorem integral_comp_finite_fibers (f : X → C) (hf : Measurable f) (g : C → ℝ) :
    (∫ x, g (f x) ∂P) = ∑ c, g c * (P (f ⁻¹' {c})).toReal := by
  classical
  have hmeas : Measurable fun x => g (f x) := (measurable_of_finite g).comp hf
  have hInt : Integrable (fun x => g (f x)) P := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ c, |g c|) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun c _ => abs_nonneg (g c)) (Finset.mem_univ (f x))
  conv_lhs =>
    rw [← setIntegral_univ]
    rw [show (Set.univ : Set X) = f ⁻¹' (Set.univ : Set C) from by simp]
  rw [setIntegral_finite_fibers f hf (fun x => g (f x)) hInt Set.univ]
  simp only [Set.mem_univ, Finset.filter_true]
  apply Finset.sum_congr rfl
  intro c _
  have hcongr : (fun x => g (f x)) =ᵐ[P.restrict (f ⁻¹' {c})] (fun _ : X => g c) := by
    filter_upwards [ae_restrict_mem (hf (measurableSet_singleton c))] with x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [hx]
  have hconst : (∫ _x in f ⁻¹' {c}, g c ∂P) = (P (f ⁻¹' {c})).toReal * g c := by
    rw [setIntegral_const, smul_eq_mul]
    rfl
  rw [show (∫ x in f ⁻¹' {c}, g (f x) ∂P) =
      ∫ x in f ⁻¹' {c}, g c ∂P from integral_congr_ae hcongr, hconst]
  ring

/-- The actual conditional mean on the cell labeled c. -/
def finiteCellMean (P : Measure X) (f : X → C) (s : X → E p) (c : C) : E p :=
  (P.real (f ⁻¹' {c}))⁻¹ • ∫ x in f ⁻¹' {c}, s x ∂P

/-- A finite cell mean is integrable without a boundedness assumption on the score. -/
theorem finiteCellMean_comp_integrable (f : X → C) (hf : Measurable f) (s : X → E p) :
    Integrable (fun x => finiteCellMean P f s (f x)) P := by
  apply (MemLp.of_bound ((measurable_of_finite (finiteCellMean P f s)).comp hf).aestronglyMeasurable
    (∑ c, ‖finiteCellMean P f s c‖) ?_).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  exact Filter.Eventually.of_forall fun x =>
    Finset.single_le_sum (fun c hc => norm_nonneg (finiteCellMean P f s c)) (Finset.mem_univ (f x))

/-- Conditional expectation on the finite partition equals its actual normalized cell integrals. -/
theorem finiteCellMean_eq_condExp (f : X → C) (hf : Measurable f)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) (s : X → E p) (hs : Integrable s P) :
    (fun x => finiteCellMean P f s (f x)) =ᵐ[P]
      P[s | MeasurableSpace.comap f inferInstance] := by
  classical
  let g := fun x => finiteCellMean P f s (f x)
  have hgm : StronglyMeasurable[MeasurableSpace.comap f inferInstance] g := by
    exact ((measurable_of_finite (finiteCellMean P f s)).comp
      (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hgi : Integrable g P := finiteCellMean_comp_integrable f hf s
  have hcell (c : C) : (∫ x in f ⁻¹' {c}, g x ∂P) = ∫ x in f ⁻¹' {c}, s x ∂P := by
    have he : (∫ x in f ⁻¹' {c}, g x ∂P) = ∫ _ in f ⁻¹' {c}, finiteCellMean P f s c ∂P := by
      apply setIntegral_congr_fun (hf (measurableSet_singleton c))
      intro x hx
      exact congrArg (finiteCellMean P f s) hx
    rw [he, integral_const, finiteCellMean, smul_smul]
    have hn : P.real (f ⁻¹' {c}) ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩
    simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hn ⊢
    rw [mul_inv_cancel₀ hn, one_smul]
  apply ae_eq_condExp_of_forall_setIntegral_eq hf.comap_le hs
  · intro B hB hfin; exact hgi.integrableOn
  · intro B hB hfin
    obtain ⟨D, hD, rfl⟩ := hB
    rw [setIntegral_finite_fibers f hf g hgi, setIntegral_finite_fibers f hf s hs]
    exact Finset.sum_congr rfl fun c hc => hcell c
  · exact hgm.aestronglyMeasurable

/-- The conditional-score residual is exactly the sum of normalized cell residuals. -/
theorem finitePartition_residual_eq_sum (f : X → C) (hf : Measurable f)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) (s : X → E p) (hs : Integrable s P) :
    (∫ x, ‖s x - P[s | MeasurableSpace.comap f inferInstance] x‖ ∂P) =
      ∑ c, ∫ x in f ⁻¹' {c}, ‖s x - finiteCellMean P f s c‖ ∂P := by
  have he : (∫ x, ‖s x - P[s | MeasurableSpace.comap f inferInstance] x‖ ∂P) =
      ∫ x, ‖s x - finiteCellMean P f s (f x)‖ ∂P := by
    apply integral_congr_ae
    filter_upwards [finiteCellMean_eq_condExp f hf hp s hs] with x hx
    rw [hx]
  rw [he]
  have hsplit := setIntegral_finite_fibers f hf (fun x => ‖s x - finiteCellMean P f s (f x)‖)
    (hs.sub (finiteCellMean_comp_integrable f hf s)).norm Set.univ
  simp only [Set.preimage_univ, setIntegral_univ, Set.mem_univ, Finset.filter_true] at hsplit
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro c hc
  apply setIntegral_congr_fun (hf (measurableSet_singleton c))
  intro x hx
  dsimp only
  rw [show f x = c from hx]

end FormalDP
end

end

section

/-! Fixed finite partitions for the center-score approximation in
`lem:trans-partition-score-approx`. Null cells are merged before use. -/
noncomputable section
open MeasureTheory
local infixr:25 " →ₛ " => SimpleFunc
namespace FormalDP
variable {X : Type*} [mX : MeasurableSpace X] {P : Measure X} {p : ℕ}

/-- Almost every point of a simple function belongs to a positive-mass fiber. -/
theorem simpleFunc_ae_positive_fiber (g : X →ₛ E p) :
    ∀ᵐ x ∂P, P (g ⁻¹' {g x}) ≠ 0 := by
  classical
  have h (v : {v // v ∈ g.range}) : ∀ᵐ x ∂P, g x = v.val → P (g ⁻¹' {v.val}) ≠ 0 := by
    by_cases hv : P (g ⁻¹' {v.val}) = 0
    · filter_upwards [compl_mem_ae_iff.mpr hv] with x hx he
      exact False.elim (hx he)
    · exact Filter.Eventually.of_forall fun _ _ => hv
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact hx ⟨g x, g.mem_range_self x⟩ rfl

/-- All null fibers can be merged into one positive fiber without changing the simple
function almost everywhere or losing finiteness and measurability. -/
theorem simpleFunc_exists_positive_fibers [IsProbabilityMeasure P] (g : X →ₛ E p) :
    ∃ g' : X →ₛ E p, g' =ᵐ[P] g ∧ ∀ v ∈ g'.range, P (g' ⁻¹' {v}) ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := (simpleFunc_ae_positive_fiber (P := P) g).exists
  let r : E p → E p := fun v => if P (g ⁻¹' {v}) ≠ 0 then v else g x₀
  have hr (v : E p) : P (g ⁻¹' {r v}) ≠ 0 := by
    by_cases hv : P (g ⁻¹' {v}) ≠ 0
    · simpa only [r, ite_eq_left hv] using hv
    · simpa only [r, ite_eq_right hv] using hx₀
  have hfix (v : E p) (hv : P (g ⁻¹' {v}) ≠ 0) : r v = v := by simp [r, hv]
  refine ⟨g.map r, ?_, ?_⟩
  · filter_upwards [simpleFunc_ae_positive_fiber (P := P) g] with x hx
    exact hfix (g x) hx
  · intro v hv
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp hv
    have hsub : g ⁻¹' {r (g x)} ⊆ (g.map r) ⁻¹' {(g.map r) x} := by
      intro y hy
      change r (g y) = r (g x)
      change g y = r (g x) at hy
      rw [hy, hfix _ (hr _)]
    exact ne_of_gt ((pos_iff_ne_zero.mpr (hr (g x))).trans_le (measure_mono hsub))

/-- Every integrable vector score admits a fixed finite positive-cell approximation in L¹. -/
theorem exists_simpleFunc_positive_fibers_L1 [IsProbabilityMeasure P]
    (s : X → E p) (hs : Integrable s P) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X →ₛ E p, (∀ v ∈ g.range, P (g ⁻¹' {v}) ≠ 0) ∧
      (∫ x, ‖s x - g x‖ ∂P) < ε := by
  obtain ⟨g, hg, hgm⟩ := (memLp_one_iff_integrable.mpr hs).exists_simpleFunc_eLpNorm_sub_lt (by simp : (1 : ENNReal) ≠ ⊤)
    ((ENNReal.ofReal_pos.mpr hε).ne' : ENNReal.ofReal ε ≠ 0)
  have hi : (∫ x, ‖s x - g x‖ ∂P) < ε := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hs.sub (hgm.integrable le_rfl)).aestronglyMeasurable] at hg
    have he := ofReal_integral_norm_eq_lintegral_eNorm (hs.sub (hgm.integrable le_rfl))
    change ENNReal.ofReal (∫ x, ‖s x - g x‖ ∂P) = _ at he
    rw [← he] at hg
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hg
  obtain ⟨g', he, hp⟩ := simpleFunc_exists_positive_fibers (P := P) g
  refine ⟨g', hp, ?_⟩
  have hi' : (∫ x, ‖s x - g' x‖ ∂P) = ∫ x, ‖s x - g x‖ ∂P := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [hi']
  exact hi

/-- A partition-measurable approximant controls the actual conditional score residual
with the exact factor two. -/
theorem partition_residual_L1_le_twice {m : MeasurableSpace X}
    (hm : m ≤ mX) [IsFiniteMeasure P]
    (s g : X → E p) (hs : Integrable s P) (hg : Integrable g P)
    (hgm : StronglyMeasurable[m] g) :
    (∫ x, ‖s x - P[s | m] x‖ ∂P) ≤ 2 * ∫ x, ‖s x - g x‖ ∂P := by
  have he : (fun x => s x - P[s | m] x) =ᵐ[P]
      fun x => (s x - g x) - P[s - g | m] x := by
    filter_upwards [condExp_sub hs hg m] with x hx
    rw [hx, condExp_of_stronglyMeasurable hm hgm hg]
    simp only [Pi.sub_apply]
    abel
  have hn : (∫ x, ‖s x - P[s | m] x‖ ∂P) =
      ∫ x, ‖(s x - g x) - P[s - g | m] x‖ ∂P := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [hn]
  calc
    _ ≤ ∫ x, ‖s x - g x‖ + ‖P[s - g | m] x‖ ∂P := by
      apply integral_mono ((hs.sub hg).sub integrable_condExp).norm
        ((hs.sub hg).norm.add integrable_condExp.norm)
      intro x
      exact norm_sub_le _ _
    _ = (∫ x, ‖s x - g x‖ ∂P) + ∫ x, ‖P[s - g | m] x‖ ∂P :=
      integral_add (hs.sub hg).norm integrable_condExp.norm
    _ ≤ 2 * ∫ x, ‖s x - g x‖ ∂P := by
      have h := integral_norm_condExp_le (mX := mX) (P := P) hm (s - g)
      change (∫ x, ‖P[s - g | m] x‖ ∂P) ≤ ∫ x, ‖s x - g x‖ ∂P at h
      linarith

/-- A fixed finite positive-cell partition approximates the center score by its own
conditional expectation, before any sample size or private mechanism is chosen. -/
theorem exists_positive_partition_conditional_L1 [IsProbabilityMeasure P]
    (s : X → E p) (hs : Integrable s P) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X →ₛ E p, (∀ v ∈ g.range, P (g ⁻¹' {v}) ≠ 0) ∧
      (∫ x, ‖s x - P[s | MeasurableSpace.comap g inferInstance] x‖ ∂P) < ε := by
  obtain ⟨g, hp, hg⟩ := exists_simpleFunc_positive_fibers_L1 s hs (half_pos hε)
  refine ⟨g, hp, ?_⟩
  have hm : MeasurableSpace.comap g inferInstance ≤ mX := g.measurable.comap_le
  have hgm : StronglyMeasurable[MeasurableSpace.comap g inferInstance] g :=
    (show Measurable[MeasurableSpace.comap g inferInstance] g from
      measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have h := partition_residual_L1_le_twice hm s g hs
    ((g.memLp_of_isFiniteMeasure 1 P).integrable le_rfl) hgm
  linarith

/-- The positive-cell approximation is an explicit finite-alphabet partition, suitable
for the frozen experiment construction. Its cell sigma-algebra is the one used in the error. -/
theorem exists_finite_positive_partition_L1 [IsProbabilityMeasure P]
    (s : X → E p) (hs : Integrable s P) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ f : X → Fin k, Measurable f ∧
      (∀ c, P (f ⁻¹' {c}) ≠ 0) ∧
      (∫ x, ‖s x - P[s | MeasurableSpace.comap f inferInstance] x‖ ∂P) < ε := by
  classical
  obtain ⟨g, hp, hg⟩ := exists_positive_partition_conditional_L1 s hs hε
  let V := {v // v ∈ g.range}
  let k := Fintype.card V
  let e : V ≃ Fin k := Fintype.equivFin V
  let f : X → Fin k := fun x => e ⟨g x, g.mem_range_self x⟩
  let v : Fin k → E p := fun c => (e.symm c).val
  have hfg : v ∘ f = g := by funext x; simp [v, f]
  have hv : Function.Injective v := fun a b h => e.symm.injective (Subtype.ext h)
  have hvme : MeasurableEmbedding v :=
    ⟨hv, measurable_of_finite _, fun t ht => (Set.toFinite (v '' t)).measurableSet⟩
  have hf : Measurable f := by
    apply (measurable_of_finite e).comp
    exact g.measurable.subtype_mk
  have hm : MeasurableSpace.comap g inferInstance = MeasurableSpace.comap f inferInstance := by
    rw [← hfg, ← MeasurableSpace.comap_comp]
    rw [hvme.comap_eq]
  refine ⟨k, f, hf, ?_, ?_⟩
  · intro c
    have he : f ⁻¹' {c} = g ⁻¹' {v c} := by
      ext x
      change f x = c ↔ g x = v c
      rw [← congrFun hfg x]
      exact hv.eq_iff.symm
    rw [he]
    exact hp (v c) (e.symm c).property
  · rwa [← hm]

/-- Relabel the same positive-cell approximation in baseline/nonbaseline coordinates.
The observed sigma algebra and hence the L¹ approximation are unchanged. -/
theorem exists_option_positive_partition_L1 [IsProbabilityMeasure P]
    (s : X → E p) (hs : Integrable s P) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, ∃ f : X → Option (Fin d), Measurable f ∧
      (∀ c, P (f ⁻¹' {c}) ≠ 0) ∧
      (∫ x, ‖s x - P[s | MeasurableSpace.comap f inferInstance] x‖ ∂P) < ε := by
  classical
  obtain ⟨k, f, hf, hp, he⟩ := exists_finite_positive_partition_L1 s hs hε
  cases k with
  | zero =>
    haveI : Nonempty X := nonempty_of_isProbabilityMeasure P
    exact Fin.elim0 (f (Classical.arbitrary X))
  | succ d =>
    let e := finSuccEquiv d
    have hem : MeasurableEmbedding e :=
      ⟨e.injective, measurable_of_finite _, fun A _ => (Set.toFinite (e '' A)).measurableSet⟩
    have hm : MeasurableSpace.comap (e ∘ f) inferInstance =
        MeasurableSpace.comap f inferInstance := by
      rw [← MeasurableSpace.comap_comp, hem.comap_eq]
    refine ⟨d, e ∘ f, hem.measurable.comp hf, ?_, ?_⟩
    · intro c
      have hcell : (e ∘ f) ⁻¹' {c} = f ⁻¹' {e.symm c} := by
        ext x
        exact e.apply_eq_iff_eq_symm_apply
      rw [hcell]
      exact hp (e.symm c)
    · rwa [hm]

/-- Every square-integrable vector score has a simple L² approximant with only
positive-mass fibers. Merging null fibers preserves the L² error. -/
theorem exists_simpleFunc_positive_fibers_L2 [IsProbabilityMeasure P]
    (s : X → E p) (hs : MemLp s 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X →ₛ E p, (∀ v ∈ g.range, P (g ⁻¹' {v}) ≠ 0) ∧
      eLpNorm (fun x => s x - g x) 2 P < ENNReal.ofReal ε := by
  obtain ⟨g, hg, _⟩ := hs.exists_simpleFunc_eLpNorm_sub_lt
    (by norm_num : (2 : ENNReal) ≠ ⊤) (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨g', he, hp⟩ := simpleFunc_exists_positive_fibers (P := P) g
  refine ⟨g', hp, ?_⟩
  have he' : (fun x => s x - g' x) =ᵐ[P] (s - g) := by
    filter_upwards [he] with x hx
    simp only [Pi.sub_apply, hx]
  rw [eLpNorm_congr_ae he']
  exact hg

/-- L² contraction of conditional expectation bounds the actual partition
residual by twice the error of any partition-measurable approximant. -/
theorem partition_residual_L2_le_twice {m : MeasurableSpace X}
    (hm : m ≤ mX) [IsFiniteMeasure P]
    (s g : X → E p) (hs : MemLp s 2 P) (hg : MemLp g 2 P)
    (hgm : StronglyMeasurable[m] g) :
    eLpNorm (fun x => s x - P[s | m] x) 2 P ≤ 2 * eLpNorm (s - g) 2 P := by
  have hsi := hs.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hgi := hg.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have he : (fun x => s x - P[s | m] x) =ᵐ[P]
      (s - g) - P[s - g | m] := by
    filter_upwards [condExp_sub hsi hgi m] with x hx
    simp only [Pi.sub_apply]
    rw [hx, condExp_of_stronglyMeasurable hm hgm hgi]
    simp only [Pi.sub_apply]
    abel
  rw [eLpNorm_congr_ae he]
  calc
    _ ≤ eLpNorm (s - g) 2 P + eLpNorm (P[s - g | m]) 2 P :=
      eLpNorm_sub_le (by norm_num)
    _ ≤ 2 * eLpNorm (s - g) 2 P := by
      rw [two_mul]
      exact add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm (μ := P) (m := m) (s - g) (by norm_num))

/-- A finite positive-cell partition approximates a square-integrable score
by its own conditional expectation in L². -/
theorem exists_positive_partition_conditional_L2 [IsProbabilityMeasure P]
    (s : X → E p) (hs : MemLp s 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X →ₛ E p, (∀ v ∈ g.range, P (g ⁻¹' {v}) ≠ 0) ∧
      eLpNorm (fun x => s x - P[s | MeasurableSpace.comap g inferInstance] x)
        2 P < ENNReal.ofReal ε := by
  obtain ⟨g, hp, hg⟩ := exists_simpleFunc_positive_fibers_L2 s hs (half_pos hε)
  refine ⟨g, hp, ?_⟩
  have hm : MeasurableSpace.comap g inferInstance ≤ mX := g.measurable.comap_le
  have hgm : StronglyMeasurable[MeasurableSpace.comap g inferInstance] g :=
    (show Measurable[MeasurableSpace.comap g inferInstance] g from
      measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  calc
    _ ≤ 2 * eLpNorm (s - (g : X → E p)) 2 P :=
      partition_residual_L2_le_twice hm s g hs (g.memLp_of_isFiniteMeasure 2 P) hgm
    _ < 2 * ENNReal.ofReal (ε / 2) := by
      gcongr
      · norm_num
      · exact hg
    _ = ENNReal.ofReal ε := by
      rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

/-- The positive-cell approximation is an explicit finite-alphabet partition, suitable
for the frozen experiment construction. Its cell sigma-algebra is the one used in the error. -/
theorem exists_finite_positive_partition_L2 [IsProbabilityMeasure P]
    (s : X → E p) (hs : MemLp s 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ f : X → Fin k, Measurable f ∧
      (∀ c, P (f ⁻¹' {c}) ≠ 0) ∧
      eLpNorm (fun x => s x - P[s | MeasurableSpace.comap f inferInstance] x) 2 P < ENNReal.ofReal ε := by
  classical
  obtain ⟨g, hp, hg⟩ := exists_positive_partition_conditional_L2 s hs hε
  let V := {v // v ∈ g.range}
  let k := Fintype.card V
  let e : V ≃ Fin k := Fintype.equivFin V
  let f : X → Fin k := fun x => e ⟨g x, g.mem_range_self x⟩
  let v : Fin k → E p := fun c => (e.symm c).val
  have hfg : v ∘ f = g := by funext x; simp [v, f]
  have hv : Function.Injective v := fun a b h => e.symm.injective (Subtype.ext h)
  have hvme : MeasurableEmbedding v :=
    ⟨hv, measurable_of_finite _, fun t ht => (Set.toFinite (v '' t)).measurableSet⟩
  have hf : Measurable f := by
    apply (measurable_of_finite e).comp
    exact g.measurable.subtype_mk
  have hm : MeasurableSpace.comap g inferInstance = MeasurableSpace.comap f inferInstance := by
    rw [← hfg, ← MeasurableSpace.comap_comp]
    rw [hvme.comap_eq]
  refine ⟨k, f, hf, ?_, ?_⟩
  · intro c
    have he : f ⁻¹' {c} = g ⁻¹' {v c} := by
      ext x
      change f x = c ↔ g x = v c
      rw [← congrFun hfg x]
      exact hv.eq_iff.symm
    rw [he]
    exact hp (v c) (e.symm c).property
  · rwa [← hm]

/-- Relabel the same positive-cell approximation in baseline/nonbaseline coordinates.
The observed sigma algebra and hence the L² approximation are unchanged. -/
theorem exists_option_positive_partition_L2 [IsProbabilityMeasure P]
    (s : X → E p) (hs : MemLp s 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, ∃ f : X → Option (Fin d), Measurable f ∧
      (∀ c, P (f ⁻¹' {c}) ≠ 0) ∧
      eLpNorm (fun x => s x - P[s | MeasurableSpace.comap f inferInstance] x) 2 P < ENNReal.ofReal ε := by
  classical
  obtain ⟨k, f, hf, hp, he⟩ := exists_finite_positive_partition_L2 s hs hε
  cases k with
  | zero =>
    haveI : Nonempty X := nonempty_of_isProbabilityMeasure P
    exact Fin.elim0 (f (Classical.arbitrary X))
  | succ d =>
    let e := finSuccEquiv d
    have hem : MeasurableEmbedding e :=
      ⟨e.injective, measurable_of_finite _, fun A _ => (Set.toFinite (e '' A)).measurableSet⟩
    have hm : MeasurableSpace.comap (e ∘ f) inferInstance =
        MeasurableSpace.comap f inferInstance := by
      rw [← MeasurableSpace.comap_comp, hem.comap_eq]
    refine ⟨d, e ∘ f, hem.measurable.comp hf, ?_, ?_⟩
    · intro c
      have hcell : (e ∘ f) ⁻¹' {c} = f ⁻¹' {e.symm c} := by
        ext x
        exact e.apply_eq_iff_eq_symm_apply
      rw [hcell]
      exact hp (e.symm c)
    · rwa [hm]


/-- `lem:score-approximating-partitions`: the actual normalized cell integrals
of a positive finite partition approximate any L² score arbitrarily well.
This supplies the residual used by fixed-partition risk transfer; a nested
sequence and monotone Fisher approximation are separate assertions. -/
theorem exists_option_positive_partition_cellMean_L2 [IsProbabilityMeasure P]
    (s : X → E p) (hs : MemLp s 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, ∃ f : X → Option (Fin d), Measurable f ∧
      (∀ c, P (f ⁻¹' {c}) ≠ 0) ∧
      Real.sqrt (∫ x, ‖s x - finiteCellMean P f s (f x)‖ ^ 2 ∂P) < ε := by
  obtain ⟨d, f, hf, hp, he⟩ := exists_option_positive_partition_L2 s hs hε
  refine ⟨d, f, hf, hp, ?_⟩
  have hcell := finiteCellMean_eq_condExp f hf hp s
    (hs.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  have hi : (∫ x, ‖s x - finiteCellMean P f s (f x)‖ ^ 2 ∂P) =
      ∫ x, ‖s x - P[s | MeasurableSpace.comap f inferInstance] x‖ ^ 2 ∂P := by
    apply integral_congr_ae
    filter_upwards [hcell] with x hx
    rw [hx]
  rw [hi]
  have hn := (hs.sub (hs.condExp (m := MeasurableSpace.comap f inferInstance) (by norm_num))).eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  change eLpNorm (fun x => s x - P[s | MeasurableSpace.comap f inferInstance] x) 2 P = _ at hn
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply] at hn
  rw [hn] at he
  simpa only [Real.sqrt_eq_rpow, one_div] using (ENNReal.ofReal_lt_ofReal_iff hε).mp he

end FormalDP
end

end

section

/-! Fixed-cell density residuals and their L¹ continuity for partition transfer. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Multiplication by a measurable cell indicator is a bounded L¹ operator. -/
def cellRestrictionL1 (A : Set X) (hA : MeasurableSet A) : Lp F 1 μ →L[ℝ] Lp F 1 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).holderL μ ∞ 1 1
    ((memLp_top_of_bound ((show StronglyMeasurable (fun _ : X => (1 : ℝ)) from stronglyMeasurable_const).indicator hA).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simp only [Set.indicator]; split_ifs <;> norm_num)).toLp
        (A.indicator (fun _ => (1 : ℝ))))

omit [CompleteSpace F] in
/-- The bounded restriction operator is the actual pointwise cell restriction. -/
theorem cellRestrictionL1_coe (A : Set X) (hA : MeasurableSet A) (f : Lp F 1 μ) :
    cellRestrictionL1 A hA f =ᵐ[μ] A.indicator f := by
  unfold cellRestrictionL1
  refine ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).coeFn_holder (p := ∞) (q := 1) (r := 1) _ _).trans ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_top_of_bound
    ((show StronglyMeasurable (fun _ : X => (1 : ℝ)) from stronglyMeasurable_const).indicator hA).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simp only [Set.indicator]; split_ifs <;> norm_num))] with x hx
  simp only [ContinuousLinearMap.lsmul_apply, hx]
  by_cases hxA : x ∈ A <;> simp [hxA]

/-- Lift multiplication of a scalar density by a vector to a continuous bilinear L¹ map. -/
def densityVectorL1 : F →L[ℝ] Lp ℝ 1 μ →L[ℝ] Lp F 1 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip.compLpL₂ 1 μ

omit [CompleteSpace F] in
theorem densityVectorL1_coe (v : F) (f : Lp ℝ 1 μ) :
    densityVectorL1 v f =ᵐ[μ] fun x => f x • v :=
  ContinuousLinearMap.coeFn_compLp _ _

/-- The L¹ residual of a fixed cell uses its own mass and integrated density derivative. -/
def cellDensityResidual (A : Set X) (hA : MeasurableSet A)
    (q : Lp ℝ 1 μ) (g : Lp F 1 μ) : Lp F 1 μ :=
  cellRestrictionL1 A hA g - densityVectorL1
    ((L1.integralCLM (cellRestrictionL1 A hA q))⁻¹ •
      L1.integralCLM (cellRestrictionL1 A hA g)) (cellRestrictionL1 A hA q)

/-- The L¹ cell integral is the actual integral over that measurable cell. -/
theorem cellRestrictionL1_integral (A : Set X) (hA : MeasurableSet A) (f : Lp F 1 μ) :
    L1.integralCLM (cellRestrictionL1 A hA f) = ∫ x in A, f x ∂μ := by
  rw [← L1.integral_eq, L1.integral_eq_integral,
    integral_congr_ae (cellRestrictionL1_coe A hA f), integral_indicator hA]

/-- The L¹ residual has the actual density-minus-cell-mean representative. -/
theorem cellDensityResidual_coe (A : Set X) (hA : MeasurableSet A)
    (q : Lp ℝ 1 μ) (g : Lp F 1 μ) :
    cellDensityResidual A hA q g =ᵐ[μ]
      A.indicator (fun x => g x - q x • ((∫ x in A, q x ∂μ)⁻¹ • ∫ x in A, g x ∂μ)) := by
  unfold cellDensityResidual
  rw [cellRestrictionL1_integral, cellRestrictionL1_integral]
  filter_upwards [Lp.coeFn_sub (cellRestrictionL1 A hA g)
      (densityVectorL1 ((∫ x in A, q x ∂μ)⁻¹ • ∫ x in A, g x ∂μ) (cellRestrictionL1 A hA q)),
    cellRestrictionL1_coe A hA g, cellRestrictionL1_coe A hA q,
    densityVectorL1_coe ((∫ x in A, q x ∂μ)⁻¹ • ∫ x in A, g x ∂μ) (cellRestrictionL1 A hA q)]
    with x hs hg hq hv
  rw [hs, Pi.sub_apply, hv, hg, hq]
  by_cases hx : x ∈ A <;> simp [hx]

/-- The residual norm is exactly the manuscript's cellwise L¹ integral. -/
theorem cellDensityResidual_norm (A : Set X) (hA : MeasurableSet A)
    (q : Lp ℝ 1 μ) (g : Lp F 1 μ) :
    ‖cellDensityResidual A hA q g‖ =
      ∫ x in A, ‖g x - q x • ((∫ x in A, q x ∂μ)⁻¹ • ∫ x in A, g x ∂μ)‖ ∂μ := by
  rw [L1.norm_eq_integral_norm, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [cellDensityResidual_coe A hA q g] with x hx
  rw [hx]
  by_cases hxA : x ∈ A <;> simp [hxA]

/-- Positive cell mass is the only denominator condition required for continuity. -/
theorem cellDensityResidual_continuousAt {T : Type*} [TopologicalSpace T]
    (A : Set X) (hA : MeasurableSet A) (q : T → Lp ℝ 1 μ) (g : T → Lp F 1 μ)
    {t : T} (hq : ContinuousAt q t) (hg : ContinuousAt g t)
    (hmass : L1.integralCLM (cellRestrictionL1 A hA (q t)) ≠ 0) :
    ContinuousAt (fun u => cellDensityResidual A hA (q u) (g u)) t := by
  have hcq := (cellRestrictionL1 A hA).continuous.continuousAt.comp hq
  have hcg := (cellRestrictionL1 A hA).continuous.continuousAt.comp hg
  have hmq := L1.integralCLM.continuous.continuousAt.comp hcq
  have hmg := L1.integralCLM.continuous.continuousAt.comp hcg
  exact hcg.sub ((densityVectorL1.continuous.continuousAt.comp
    ((hmq.inv₀ hmass).smul hmg)).clm_apply hcq)

/-- A finite collection of fixed positive-mass cells has a continuous total L¹ residual. -/
theorem finiteCellResidual_continuousAt {T C : Type*} [TopologicalSpace T] [Fintype C]
    (A : C → Set X) (hA : ∀ c, MeasurableSet (A c))
    (q : T → Lp ℝ 1 μ) (g : T → Lp F 1 μ) {t : T}
    (hq : ContinuousAt q t) (hg : ContinuousAt g t)
    (hmass : ∀ c, L1.integralCLM (cellRestrictionL1 (A c) (hA c) (q t)) ≠ 0) :
    ContinuousAt (fun u => ∑ c, ‖cellDensityResidual (A c) (hA c) (q u) (g u)‖) t := by
  exact tendsto_finsetSum _ (fun c _ =>
    (cellDensityResidual_continuousAt (A c) (hA c) q g hq hg (hmass c)).norm)

namespace C1DensityScoreModel
variable {p : ℕ} {U : Set (E p)} (M : C1DensityScoreModel μ U)

/-- Cell masses are the actual probability masses, expressed through the scalar L¹ density. -/
theorem cellMass_eq (A : Set X) (hA : MeasurableSet A) (θ : U) :
    L1.integralCLM (cellRestrictionL1 A hA (M.densityMap θ.val)) =
      (μ.withDensity (fun x => M.density θ.val x)).real A := by
  rw [cellRestrictionL1_integral]
  have hd : (∫ x in A, M.densityMap θ.val x ∂μ) = ∫ x in A, (M.density θ.val x : ℝ) ∂μ :=
    integral_congr_ae (ae_restrict_of_ae (M.densityMap_eq θ))
  rw [hd, ← integral_indicator hA]
  have hi := integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)
    (A.indicator (fun _ : X => (1 : ℝ)))
  simp only [integral_indicator hA, integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul, mul_one] at hi
  rw [Measure.real, hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ A <;> simp [hx, NNReal.smul_def]

/-- Each actual cell mass varies continuously on the parameter domain. -/
theorem cellMass_continuous (A : Set X) (hA : MeasurableSet A) :
    Continuous (fun θ : U => (μ.withDensity (fun x => M.density θ.val x)).real A) := by
  have hq : Continuous (fun θ : U => M.densityMap θ.val) :=
    continuousOn_iff_continuous_restrict.mp M.smooth.continuousOn
  have h := L1.integralCLM.continuous.comp ((cellRestrictionL1 A hA).continuous.comp hq)
  simpa only [Function.comp_def, M.cellMass_eq] using h

/-- Every cell keeps at least half its positive center probability in one common neighborhood. -/
theorem finiteCellMass_eventually_lower {C : Type*} [Finite C]
    (A : C → Set X) (hA : ∀ c, MeasurableSet (A c)) (θ₀ : U)
    (hp : ∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (A c) ≠ 0) :
    ∀ᶠ θ in nhds θ₀, ∀ c,
      (μ.withDensity (fun x => M.density θ₀.val x)).real (A c) / 2 <
        (μ.withDensity (fun x => M.density θ.val x)).real (A c) := by
  apply Filter.eventually_all.mpr
  intro c
  have hp' : 0 < (μ.withDensity (fun x => M.density θ₀.val x)).real (A c) :=
    ENNReal.toReal_pos (hp c) (measure_ne_top _ _)
  have hc : ContinuousAt (fun θ : U => (μ.withDensity (fun x => M.density θ.val x)).real (A c)) θ₀ :=
    (M.cellMass_continuous (A c) (hA c)).continuousAt
  exact hc.eventually (lt_mem_nhds (half_lt_self hp'))

/-- The model's actual vector density derivative as an L¹ element. -/
def scoreDensityL1 (θ : U) : Lp (E p) 1 μ :=
  (densityWeightedScore_integrable (M.density θ.val) (M.measurable_density θ) (M.score θ)).toL1
    (densityWeightedScore (M.density θ.val) (M.score θ))

/-- The first absolute score moment is the norm of the actual density derivative. -/
theorem scoreNormMean_eq_density_norm (θ : U) :
    scoreNormMean (M.score θ) = ‖M.scoreDensityL1 θ‖ := by
  rw [scoreDensityL1, ← integral_norm_eq_toL1_norm]
  rw [scoreNormMean, integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [densityWeightedScore, norm_smul, NNReal.smul_def]

/-- A single center-dependent constant bounds score moments near the center. -/
theorem scoreNormMean_eventually_le (θ₀ : U) :
    ∀ᶠ θ in nhds θ₀, scoreNormMean (M.score θ) ≤ scoreNormMean (M.score θ₀) + 1 := by
  have hc : Continuous (fun θ : U => ‖M.scoreDensityL1 θ‖) :=
    M.continuous_densityScore.norm
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show ‖M.scoreDensityL1 θ₀‖ < ‖M.scoreDensityL1 θ₀‖ + 1 by linarith))] with θ hθ
  simpa only [M.scoreNormMean_eq_density_norm] using hθ.le

/-- Total fixed-partition residual, formed from the same actual density and score derivative. -/
def partitionResidual {C : Type*} [Fintype C] (A : C → Set X)
    (hA : ∀ c, MeasurableSet (A c)) (θ : U) : ℝ :=
  ∑ c, ‖cellDensityResidual (A c) (hA c) (M.densityMap θ.val) (M.scoreDensityL1 θ)‖

/-- The model residual is exactly the finite sum of actual density-weighted cell errors. -/
theorem partitionResidual_eq {C : Type*} [Fintype C] (A : C → Set X)
    (hA : ∀ c, MeasurableSet (A c)) (θ : U) :
    M.partitionResidual A hA θ = ∑ c, ∫ x in A c,
      ‖densityWeightedScore (M.density θ.val) (M.score θ) x - (M.density θ.val x : ℝ) •
        ((∫ x in A c, (M.density θ.val x : ℝ) ∂μ)⁻¹ •
          ∫ x in A c, densityWeightedScore (M.density θ.val) (M.score θ) x ∂μ)‖ ∂μ := by
  unfold partitionResidual
  apply Finset.sum_congr rfl
  intro c hc
  rw [cellDensityResidual_norm]
  have hg : M.scoreDensityL1 θ =ᵐ[μ] densityWeightedScore (M.density θ.val) (M.score θ) :=
    Integrable.coeFn_toL1 _
  have hgi := integral_congr_ae (ae_restrict_of_ae (s := A c) hg)
  have hqi := integral_congr_ae (ae_restrict_of_ae (s := A c) (M.densityMap_eq θ))
  rw [hgi, hqi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hg, ae_restrict_of_ae (M.densityMap_eq θ)] with x hxg hxq
  rw [hxg, hxq]

/-- The actual density residual is precisely the conditional-score residual for a finite partition. -/
theorem partitionResidual_eq_conditional {C : Type*} [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C] (f : X → C) (hf : Measurable f) (θ : U)
    (hp : ∀ c, (μ.withDensity (fun x => M.density θ.val x)) (f ⁻¹' {c}) ≠ 0) :
    M.partitionResidual (fun c => f ⁻¹' {c}) (fun c => hf (measurableSet_singleton c)) θ =
      ∫ x, ‖(M.score θ).toFun x -
        (μ.withDensity (fun x => M.density θ.val x))[(M.score θ).toFun |
          MeasurableSpace.comap f inferInstance] x‖ ∂μ.withDensity (fun x => M.density θ.val x) := by
  rw [M.partitionResidual_eq, finitePartition_residual_eq_sum f hf hp _
    ((M.score θ).memLp.integrable (by norm_num))]
  apply Finset.sum_congr rfl
  intro c hc
  have hA := hf (measurableSet_singleton c)
  have hm := M.cellMass_eq (f ⁻¹' {c}) hA θ
  rw [cellRestrictionL1_integral] at hm
  have hq := integral_congr_ae (ae_restrict_of_ae (s := f ⁻¹' {c}) (M.densityMap_eq θ))
  rw [hq] at hm
  have hg : (∫ x in f ⁻¹' {c}, densityWeightedScore (M.density θ.val) (M.score θ) x ∂μ) =
      ∫ x in f ⁻¹' {c}, (M.score θ).toFun x ∂μ.withDensity (fun x => M.density θ.val x) := by
    rw [setIntegral_withDensity_eq_setIntegral_smul₀ ((M.measurable_density θ).mono_measure Measure.restrict_le_self) _ hA]
    rfl
  rw [hm, hg]
  rw [setIntegral_withDensity_eq_setIntegral_smul₀ ((M.measurable_density θ).mono_measure Measure.restrict_le_self)
    (fun x => ‖(M.score θ).toFun x - finiteCellMean
      (μ.withDensity (fun x => M.density θ.val x)) f (M.score θ).toFun c‖) hA]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [densityWeightedScore, finiteCellMean, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _), NNReal.smul_def, smul_eq_mul]

/-- Actual positive cell probabilities and the manuscript's L¹-C¹ regularity imply
continuity of the fixed-partition residual at the center. -/
theorem partitionResidual_continuousAt {C : Type*} [Fintype C] (A : C → Set X)
    (hA : ∀ c, MeasurableSet (A c)) (θ₀ : U)
    (hp : ∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (A c) ≠ 0) :
    ContinuousAt (M.partitionResidual A hA) θ₀ := by
  have hq : Continuous (fun θ : U => M.densityMap θ.val) :=
    continuousOn_iff_continuous_restrict.mp M.smooth.continuousOn
  apply finiteCellResidual_continuousAt A hA _ _ hq.continuousAt M.continuous_densityScore.continuousAt
  intro c
  rw [M.cellMass_eq]
  exact ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩

/-- The continuous actual residual is uniformly small on every sufficiently small
parameter neighborhood, with the original fixed partition. -/
theorem partitionResidual_eventually_lt {C : Type*} [Fintype C] (A : C → Set X)
    (hA : ∀ c, MeasurableSet (A c)) (θ₀ : U)
    (hp : ∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (A c) ≠ 0)
    {ε : ℝ} (hε : M.partitionResidual A hA θ₀ < ε) :
    ∀ᶠ θ in nhds θ₀, M.partitionResidual A hA θ < ε :=
  (M.partitionResidual_continuousAt A hA θ₀ hp).eventually (gt_mem_nhds hε)

/-- A shrinking parameter window inherits the same residual bound uniformly in its center coordinates. -/
theorem partitionResidual_uniform_shrinking {C : Type*} [Fintype C] (A : C → Set X)
    (hA : ∀ c, MeasurableSet (A c)) (θ₀ : U)
    (hp : ∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (A c) ≠ 0)
    {ε : ℝ} (hε : M.partitionResidual A hA θ₀ < ε)
    (r : ℕ → ℝ) (hr : Filter.Tendsto r Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop, ∀ θ : U, dist θ θ₀ ≤ r n → M.partitionResidual A hA θ < ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (M.partitionResidual_eventually_lt A hA θ₀ hp hε)
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn
  intro θ hθ
  exact hball (lt_of_le_of_lt hθ hn)

end C1DensityScoreModel
end FormalDP
end

end

section

/-! The actual cell-probability parameter map and its C¹ derivative.
Manuscript: the compact simplex and bounded derivative step preceding
`eq:trans-averaged-info-bound`. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}

/-- Extract all nonbaseline cell masses by one bounded linear map on scalar L¹. -/
def partitionMassOperator (f : X → Option (Fin d)) (hf : Measurable f) :
    Lp ℝ 1 μ →L[ℝ] E d :=
  ∑ i : Fin d, (L1.integralCLM.comp (cellRestrictionL1 (f ⁻¹' {some i})
    (hf (measurableSet_singleton _)))).smulRight (EuclideanSpace.basisFun (Fin d) ℝ i)

theorem partitionMassOperator_apply (f : X → Option (Fin d)) (hf : Measurable f)
    (g : Lp ℝ 1 μ) (i : Fin d) :
    partitionMassOperator f hf g i = L1.integralCLM
      (cellRestrictionL1 (f ⁻¹' {some i}) (hf (measurableSet_singleton _)) g) := by
  simp [partitionMassOperator, EuclideanSpace.basisFun_apply,
    Pi.single_apply]

namespace C1DensityScoreModel
variable {U : Set (E p)} (M : C1DensityScoreModel μ U)
  (f : X → Option (Fin d)) (hf : Measurable f)

/-- A globally defined map, C¹ on the original open parameter domain. -/
def partitionCoordinates (θ : E p) : E d := partitionMassOperator f hf (M.densityMap θ)

/-- Its coordinates are the actual pushed-forward cell probabilities. -/
theorem partitionCoordinates_eq (θ : U) :
    M.partitionCoordinates f hf θ.val = categoricalCoordinates
      ((μ.withDensity (fun x => M.density θ.val x)).map f) := by
  apply PiLp.ext
  intro i
  rw [partitionCoordinates, partitionMassOperator_apply, M.cellMass_eq]
  change _ = (((μ.withDensity (fun x => M.density θ.val x)).map f) {some i}).toReal
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  rfl

/-- The actual coordinate map inherits C¹ directly from the scalar density map. -/
theorem partitionCoordinates_contDiff : ContDiffOn ℝ 1 (M.partitionCoordinates f hf) U :=
  (partitionMassOperator f hf).contDiff.comp_contDiffOn M.smooth

/-- Its full derivative is the cell-mass operator applied to the original density derivative. -/
theorem partitionCoordinates_hasFDerivAt (θ : U) :
    HasFDerivAt (M.partitionCoordinates f hf)
      ((partitionMassOperator f hf).comp (fderiv ℝ M.densityMap θ.val)) θ.val := by
  exact (partitionMassOperator f hf).hasFDerivAt.comp θ.val
    ((M.smooth.differentiableOn (by norm_num)).differentiableAt
      (M.open_domain.mem_nhds θ.property)).hasFDerivAt

/-- Every derivative entry is the actual original-score integral over that cell. -/
theorem partitionCoordinates_derivative_basis (θ : U) (i : Fin d) (j : Fin p) :
    fderiv ℝ (M.partitionCoordinates f hf) θ.val
      (EuclideanSpace.basisFun (Fin p) ℝ j) i =
      ∫ x in f ⁻¹' {some i}, (M.score θ).toFun x j
        ∂μ.withDensity (fun x => M.density θ.val x) := by
  rw [(M.partitionCoordinates_hasFDerivAt f hf θ).fderiv,
    ContinuousLinearMap.comp_apply, partitionMassOperator_apply, cellRestrictionL1_integral]
  calc
    _ = ∫ x in f ⁻¹' {some i}, densityWeightedScore (M.density θ.val) (M.score θ) x j ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (M.derivative_eq θ j))
    _ = _ := by
      rw [setIntegral_withDensity_eq_setIntegral_smul₀
        ((M.measurable_density θ).mono_measure Measure.restrict_le_self) _
        (hf (measurableSet_singleton _))]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp [densityWeightedScore, NNReal.smul_def]

/-- The derivative field is continuous on the original domain. -/
theorem partitionCoordinates_derivative_continuous :
    Continuous (fun θ : U => fderiv ℝ (M.partitionCoordinates f hf) θ.val) :=
  continuousOn_iff_continuous_restrict.mp
    ((M.partitionCoordinates_contDiff f hf).continuousOn_fderiv_of_isOpen M.open_domain le_rfl)

/-- Wherever every cell has positive probability, the coordinates lie in the simplex interior. -/
theorem partitionCoordinates_mem (θ : U)
    (hp : ∀ a, (μ.withDensity (fun x => M.density θ.val x)) (f ⁻¹' {a}) ≠ 0) :
    M.partitionCoordinates f hf θ.val ∈ openCategoricalSimplex d := by
  letI : IsProbabilityMeasure ((μ.withDensity (fun x => M.density θ.val x)).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [M.partitionCoordinates_eq f hf θ]
  apply categoricalCoordinates_mem
  intro a
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  exact hp a

/-- This actual parameterization recovers the original model's full finite observation law. -/
theorem partitionCoordinates_law (θ : U)
    (hq : M.partitionCoordinates f hf θ.val ∈ openCategoricalSimplex d) :
    categoricalLaw ⟨M.partitionCoordinates f hf θ.val, hq⟩ =
      (μ.withDensity (fun x => M.density θ.val x)).map f := by
  letI : IsProbabilityMeasure ((μ.withDensity (fun x => M.density θ.val x)).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hcoords : categoricalCoordinates ((μ.withDensity (fun x => M.density θ.val x)).map f) ∈
      openCategoricalSimplex d := by rwa [← M.partitionCoordinates_eq f hf θ]
  simpa only [M.partitionCoordinates_eq f hf θ] using categoricalLaw_coordinates _ hcoords

end C1DensityScoreModel
end FormalDP
end

end

namespace FormalDP
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {p : ℕ}
/-- The cell mean is the integral under the actual conditional law. -/
theorem finiteCellMean_eq_cond_integral {C : Type*} [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C] (P : Measure X)
    (f : X → C) (v : X → E p) (c : C) :
    finiteCellMean P f v c = ∫ x, v x ∂P[|f ⁻¹' {c}] := by
  simp [finiteCellMean, ProbabilityTheory.cond, integral_smul_measure, Measure.real,
    ENNReal.toReal_inv]

theorem finiteCellMean_diameter {C : Type*} [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C] (P : Measure X) [IsProbabilityMeasure P]
    (f : X → C) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) (Φ : UnitDiameterStatistic X (E p)) :
    DiameterLE (finiteCellMean P f Φ.toFun) 1 := by
  intro a b
  letI := cond_isProbabilityMeasure (hp a)
  letI := cond_isProbabilityMeasure (hp b)
  rw [finiteCellMean_eq_cond_integral, finiteCellMean_eq_cond_integral]
  exact Φ.integral_sub_integral_le _ _
end FormalDP
namespace FormalDP
open MeasureTheory
variable {X C : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C] {p : ℕ}
theorem integral_finiteCellMean_smul (P : Measure X) [IsProbabilityMeasure P]
    (f : X → C) (hf : Measurable f) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0)
    (Φ : UnitDiameterStatistic X (E p)) (g : C → ℝ) :
    (∫ x, g (f x) • Φ.toFun x ∂P) =
      ∑ c, P.real (f ⁻¹' {c}) • (g c • finiteCellMean P f Φ.toFun c) := by
  classical
  have hg : Measurable (fun x => g (f x)) := (measurable_of_finite g).comp hf
  have hgi : Integrable (fun x => g (f x) • Φ.toFun x) P := by
    apply ((Φ.memLp P 1).integrable le_rfl).bdd_smul (∑ c, ‖g c‖) hg.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x =>
      Finset.single_le_sum (fun c _ => norm_nonneg (g c)) (Finset.mem_univ (f x))
  have hh := setIntegral_finite_fibers f hf (fun x => g (f x) • Φ.toFun x) hgi Set.univ
  simp only [Set.preimage_univ, Measure.restrict_univ, Set.mem_univ, Finset.filter_true] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro c _
  have he : (∫ x in f ⁻¹' {c}, g (f x) • Φ.toFun x ∂P) =
      g c • ∫ x in f ⁻¹' {c}, Φ.toFun x ∂P := by
    rw [← integral_smul]
    apply setIntegral_congr_fun (hf (measurableSet_singleton c))
    intro x hx
    simp only [show f x = c from hx]
  rw [he, finiteCellMean, smul_smul, smul_smul]
  have hn : P.real (f ⁻¹' {c}) ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩
  congr 1
  field_simp
end FormalDP
namespace FormalDP
open MeasureTheory
open scoped InnerProductSpace
variable {X C : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C] {p d : ℕ}
/-- Finite-valued scores pair with the actual cell means of every bounded statistic. -/
theorem scoreOperator_finiteCellMean (P : Measure X) [IsProbabilityMeasure P]
    (f : X → C) (hf : Measurable f) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0)
    (s : Score P p) (v : C → E p) (hs : ∀ᵐ x ∂P, s.toFun x = v (f x))
    (Φ : UnitDiameterStatistic X (E d)) (h : E p) :
    scoreOperator s Φ.toFun (Φ.memLp P 2) h =
      ∑ c, P.real (f ⁻¹' {c}) • (⟪v c, h⟫_ℝ • finiteCellMean P f Φ.toFun c) := by
  rw [scoreOperator_apply]
  calc
    _ = ∫ x, ⟪v (f x), h⟫_ℝ • Φ.toFun x ∂P := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [hx]
    _ = _ := integral_finiteCellMean_smul P f hf hp Φ (fun c => ⟪v c, h⟫_ℝ)
end FormalDP

namespace FormalDP
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {d : ℕ}
/-- A cellwise constant statistic is recovered by its positive-mass cell mean. -/
theorem finiteCellMean_comp {C : Type*} [Fintype C] [MeasurableSpace C]
    [MeasurableSingletonClass C] (P : Measure X) [IsProbabilityMeasure P]
    (f : X → C) (hf : Measurable f) (v : C → E d) (i : C)
    (hp : P (f ⁻¹' {i}) ≠ 0) :
    finiteCellMean P f (v ∘ f) i = v i := by
  have he : (∫ x in f ⁻¹' {i}, (v ∘ f) x ∂P) =
      P.real (f ⁻¹' {i}) • v i := by
    rw [← setIntegral_const]
    apply setIntegral_congr_fun (hf (measurableSet_singleton i))
    intro x hx
    simp only [Function.comp_apply, show f x = i from hx]
  rw [finiteCellMean, he, smul_smul, inv_mul_cancel₀, one_smul]
  exact ENNReal.toReal_ne_zero.mpr ⟨hp, measure_ne_top _ _⟩

end FormalDP

namespace FormalDP
open MeasureTheory
variable {X C : Type*} [MeasurableSpace X] [Fintype C] [Nonempty C]
  [MeasurableSpace C] [MeasurableSingletonClass C] {p : ℕ}
theorem Score.exists_finite_label (P : Measure X) [IsProbabilityMeasure P]
    (s : Score P p) (v : C → E p) (hv : Function.Injective v)
    (hs : ∀ᵐ x ∂P, s.toFun x ∈ Set.range v) :
    ∃ f : X → C, Measurable f ∧ (∀ᵐ x ∂P, s.toFun x = v (f x)) ∧
      ∀ c, P (f ⁻¹' {c}) = P (s.toFun ⁻¹' {v c}) := by
  classical
  have he : MeasurableEmbedding v := ⟨hv, measurable_of_finite v,
    fun {_} _ => (Set.toFinite _).image v |>.measurableSet⟩
  let t := s.memLp.aestronglyMeasurable
  let f := he.invFun ∘ t.mk s.toFun
  have hf : Measurable f := he.measurable_invFun.comp t.stronglyMeasurable_mk.measurable
  have hval : ∀ᵐ x ∂P, s.toFun x = v (f x) := by
    filter_upwards [hs, t.ae_eq_mk] with x hx hxt
    obtain ⟨c, hc⟩ := hx
    have ht : t.mk s.toFun x = v c := hxt.symm.trans hc.symm
    change s.toFun x = v (he.invFun (t.mk s.toFun x))
    rw [ht, he.leftInverse_invFun c]
    exact hc.symm
  refine ⟨f, hf, hval, ?_⟩
  intro c
  apply measure_congr
  filter_upwards [hval] with x hx
  change (f x = c) ↔ (s.toFun x = v c)
  rw [hx, hv.eq_iff]
end FormalDP

/-! ## Finite observations of a central L¹ model

For the fixed-partition upper bound, only the derivative of the density at
one center is needed. Positive mass at that center supplies a local interior
simplex chart; no positivity or smoothness away from the center is assumed.
Manuscript: `eq:partition-score-geometry`, `lem:finite-window-count-transfer`.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace FormalDP
namespace CentralL1DensityModel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}
  (M : CentralL1DensityModel μ U) (f : X → Option (Fin d)) (hf : Measurable f)

/-- Cell masses expressed by the original scalar L¹ density. -/
theorem cellMass_eq (S : Set X) (hS : MeasurableSet S) (θ : U) :
    L1.integralCLM (cellRestrictionL1 S hS (M.densityMap θ.val)) =
      (M.modelLaw θ).real S := by
  rw [cellRestrictionL1_integral]
  have hd : (∫ x in S, M.densityMap θ.val x ∂μ) =
      ∫ x in S, (M.density θ.val x : ℝ) ∂μ :=
    integral_congr_ae (ae_restrict_of_ae (M.densityMap_eq θ))
  rw [hd, ← integral_indicator hS]
  have hi := integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)
    (S.indicator (fun _ : X => (1 : ℝ)))
  simp only [integral_indicator hS, integral_const, Measure.real,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul, mul_one] at hi
  rw [modelLaw, Measure.real, hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S <;> simp [hx, NNReal.smul_def]

/-- A total extension of the actual nonbaseline cell probabilities. -/
def partitionCoordinates (θ : E p) : E d :=
  partitionMassOperator f hf (M.densityMap θ)

/-- The cell derivative is the original density derivative integrated on
the same fixed cells. -/
def partitionDerivative : E p →L[ℝ] E d :=
  (partitionMassOperator f hf).comp M.derivative

theorem partitionCoordinates_hasFDerivAt :
    HasFDerivAt (M.partitionCoordinates f hf) (M.partitionDerivative f hf) M.center :=
  (partitionMassOperator f hf).hasFDerivAt.comp M.center M.densityMap_hasFDerivAt

theorem partitionCoordinates_eq (θ : U) :
    M.partitionCoordinates f hf θ.val = categoricalCoordinates ((M.modelLaw θ).map f) := by
  apply PiLp.ext
  intro i
  rw [partitionCoordinates, partitionMassOperator_apply, M.cellMass_eq]
  change _ = (((M.modelLaw θ).map f) {some i}).toReal
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  rfl

/-- The derivative is exactly the integrated original score, as in
`eq:partition-score-geometry`. -/
theorem partitionDerivative_apply (h : E p) (i : Fin d) :
    M.partitionDerivative f hf h i =
      ∫ x in f ⁻¹' {some i}, ⟪M.score x, h⟫ ∂M.centerLaw := by
  rw [partitionDerivative, ContinuousLinearMap.comp_apply, partitionMassOperator_apply,
    cellRestrictionL1_integral]
  calc
    _ = ∫ x in f ⁻¹' {some i}, (M.density M.center x : ℝ) * ⟪M.score x, h⟫ ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (M.derivative_eq h))
    _ = _ := by
      rw [centerLaw, setIntegral_withDensity_eq_setIntegral_smul₀
        (M.center_density_aemeasurable.mono_measure Measure.restrict_le_self) _
        (hf (measurableSet_singleton _))]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp [NNReal.smul_def]

theorem partitionCoordinates_mem (θ : U)
    (hp : ∀ a, M.modelLaw θ (f ⁻¹' {a}) ≠ 0) :
    M.partitionCoordinates f hf θ.val ∈ openCategoricalSimplex d := by
  letI : IsProbabilityMeasure ((M.modelLaw θ).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [M.partitionCoordinates_eq f hf θ]
  apply categoricalCoordinates_mem
  intro a
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  exact hp a

theorem partitionCoordinates_law (θ : U)
    (hq : M.partitionCoordinates f hf θ.val ∈ openCategoricalSimplex d) :
    categoricalLaw ⟨M.partitionCoordinates f hf θ.val, hq⟩ = (M.modelLaw θ).map f := by
  letI : IsProbabilityMeasure ((M.modelLaw θ).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hc : categoricalCoordinates ((M.modelLaw θ).map f) ∈ openCategoricalSimplex d := by
    rwa [← M.partitionCoordinates_eq f hf θ]
  simpa only [M.partitionCoordinates_eq f hf θ] using categoricalLaw_coordinates _ hc

variable (hp : ∀ a, M.centerLaw (f ⁻¹' {a}) ≠ 0)

include hp in
/-- Positive central cells remain in the simplex interior on a neighborhood,
using only continuity supplied by the central L¹ derivative. -/
theorem partitionCoordinates_eventually_mem :
    ∀ᶠ θ in 𝓝 M.center, M.partitionCoordinates f hf θ ∈ openCategoricalSimplex d :=
  (M.partitionCoordinates_hasFDerivAt f hf).continuousAt
    ((openCategoricalSimplex_isOpen d).mem_nhds
      (M.partitionCoordinates_mem f hf ⟨M.center, M.center_mem⟩ hp))

/-- The actual categorical parameter near the center. Outside the simplex
interior it returns the central law, solely to obtain a total parameter map. -/
def partitionParameter (θ : E p) : CategoricalParameter d := by
  classical
  exact if hθ : M.partitionCoordinates f hf θ ∈ openCategoricalSimplex d then
    ⟨M.partitionCoordinates f hf θ, hθ⟩
  else ⟨M.partitionCoordinates f hf M.center,
    M.partitionCoordinates_mem f hf ⟨M.center, M.center_mem⟩ hp⟩

theorem partitionParameter_val_center :
    (M.partitionParameter f hf hp M.center).val = M.partitionCoordinates f hf M.center := by
  classical
  simp only [partitionParameter,
    dite_eq_left (M.partitionCoordinates_mem f hf ⟨M.center, M.center_mem⟩ hp)]

theorem partitionParameter_eventually_val :
    (fun θ => (M.partitionParameter f hf hp θ).val) =ᶠ[𝓝 M.center]
      M.partitionCoordinates f hf := by
  filter_upwards [M.partitionCoordinates_eventually_mem f hf hp] with θ hθ
  simp only [partitionParameter, dite_eq_left hθ]

theorem partitionParameter_hasFDerivAt :
    HasFDerivAt (fun θ => (M.partitionParameter f hf hp θ).val)
      (M.partitionDerivative f hf) M.center :=
  (M.partitionCoordinates_hasFDerivAt f hf).congr_of_eventuallyEq
    (M.partitionParameter_eventually_val f hf hp)

/-- The whole finite observation law is derived from the density model.
This is an eventual equality of actual one-record laws, not an output or
risk convergence assumption. -/
theorem partitionParameter_eventually_law :
    ∀ᶠ θ in 𝓝 M.center, (M.modelProbability θ : Measure X).map f =
      categoricalLaw (M.partitionParameter f hf hp θ) := by
  filter_upwards [M.open_domain.mem_nhds M.center_mem,
    M.partitionCoordinates_eventually_mem f hf hp] with θ hθ hq
  rw [M.modelProbability_coe_of_mem hθ]
  simp only [partitionParameter, dite_eq_left hq]
  exact (M.partitionCoordinates_law f hf ⟨θ, hθ⟩ hq).symm

end CentralL1DensityModel
end FormalDP
end

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace BigOperators
namespace FormalDP
section CellTransfer
variable {X C : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {P μ : Measure X} [IsProbabilityMeasure P]

/-- Transfer signed cell masses from any reference measure to a positive-cell
probability law. No pointwise density ratio or absolute continuity is needed. -/
def finiteCellTransfer (P μ : Measure X) (f : X → C) (g : X → ℝ) (c : C) : ℝ :=
  (P.real (f ⁻¹' {c}))⁻¹ * ∫ x in f ⁻¹' {c}, g x ∂μ

theorem integrable_finiteCellTransfer_comp (f : X → C) (hf : Measurable f)
    (g : X → ℝ) : Integrable (fun x => finiteCellTransfer P μ f g (f x)) P := by
  refine Integrable.of_bound
    ((measurable_of_finite (finiteCellTransfer P μ f g)).comp hf).aestronglyMeasurable
    (∑ c, |finiteCellTransfer P μ f g c|) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun c _ => abs_nonneg (finiteCellTransfer P μ f g c)) (Finset.mem_univ (f x))

omit [Fintype C] in
theorem setIntegral_finiteCellTransfer_comp (f : X → C) (hf : Measurable f)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) (g : X → ℝ) (c : C) :
    (∫ x in f ⁻¹' {c}, finiteCellTransfer P μ f g (f x) ∂P) =
      ∫ x in f ⁻¹' {c}, g x ∂μ := by
  have he : (∫ x in f ⁻¹' {c}, finiteCellTransfer P μ f g (f x) ∂P) =
      ∫ _x in f ⁻¹' {c}, finiteCellTransfer P μ f g c ∂P := by
    apply setIntegral_congr_fun (hf (measurableSet_singleton c))
    intro x hx
    exact congrArg (finiteCellTransfer P μ f g) hx
  rw [he, integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
    finiteCellTransfer, Measure.real]
  have hn : (P (f ⁻¹' {c})).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem integral_abs_finiteCellTransfer_comp_le (f : X → C) (hf : Measurable f)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) (g : X → ℝ) (hg : Integrable g μ) :
    (∫ x, |finiteCellTransfer P μ f g (f x)| ∂P) ≤ ∫ x, |g x| ∂μ := by
  classical
  rw [integral_comp_finite_fibers f hf (fun c => |finiteCellTransfer P μ f g c|)]
  have hsplit := setIntegral_finite_fibers f hf (fun x => |g x|) hg.norm Set.univ
  simp only [Set.preimage_univ, setIntegral_univ, Set.mem_univ, Finset.filter_true] at hsplit
  rw [hsplit]
  refine Finset.sum_le_sum fun c _ => ?_
  have hc : 0 < (P (f ⁻¹' {c})).toReal :=
    ENNReal.toReal_pos (hp c) (measure_ne_top _ _)
  have he : |finiteCellTransfer P μ f g c| * (P (f ⁻¹' {c})).toReal =
      |∫ x in f ⁻¹' {c}, g x ∂μ| := by
    rw [finiteCellTransfer, Measure.real, abs_mul, abs_of_pos (inv_pos.mpr hc)]
    field_simp
  rw [he]
  exact abs_integral_le_integral_abs
end CellTransfer
namespace CentralL1DensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}
  (M : CentralL1DensityModel μ U)

/-- The exact central cell expansion, retaining center-density zero sets. -/
theorem cellMass_frechetExpansion_integral {t : E p} (ht : M.center + t ∈ U)
    (S : Set X) (hS : MeasurableSet S) :
    (M.modelLaw ⟨M.center + t, ht⟩).real S - M.centerLaw.real S =
      (∫ x in S, ⟪M.score x, t⟫ ∂M.centerLaw) +
        ∫ x in S, M.frechetRemainder t x ∂μ := by
  have hr : L1.integralCLM (cellRestrictionL1 S hS (M.frechetRemainder t)) =
      L1.integralCLM (cellRestrictionL1 S hS (M.densityMap (M.center + t))) -
      L1.integralCLM (cellRestrictionL1 S hS (M.densityMap M.center)) -
      L1.integralCLM (cellRestrictionL1 S hS (M.derivative t)) := by
    simp only [frechetRemainder, map_sub]
  rw [M.cellMass_eq S hS ⟨M.center + t, ht⟩,
    M.cellMass_eq S hS ⟨M.center, M.center_mem⟩,
    cellRestrictionL1_integral, cellRestrictionL1_integral] at hr
  have hd : (∫ x in S, M.derivative t x ∂μ) =
      ∫ x in S, ⟪M.score x, t⟫ ∂M.centerLaw := by
    rw [centerLaw, setIntegral_withDensity_eq_setIntegral_smul₀
      (M.center_density_aemeasurable.mono_measure Measure.restrict_le_self) _ hS]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (M.derivative_eq t)] with x hx
    simpa only [NNReal.smul_def, smul_eq_mul] using hx
  rw [hd] at hr
  change _ = _ + _
  change (∫ x in S, M.frechetRemainder t x ∂μ) =
      (M.modelLaw ⟨M.center + t, ht⟩).real S - M.centerLaw.real S -
        (∫ x in S, ⟪M.score x, t⟫ ∂M.centerLaw) at hr
  linarith


end CentralL1DensityModel
end FormalDP
end
