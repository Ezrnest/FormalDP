import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import FormalDP.LinearAlgebra.Euclidean
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import FormalDP.LinearAlgebra.Operators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Analysis / LocalInverse

Measurable selection and metric projection extend local inverses to global readouts.
-/

section

/-! Borel selection for closed relations with compact metric fibers.
The Cantor coding construction will supply the exact closest-mean readout in
`eq:private-localization-estimator`, without an external selection axiom. -/
noncomputable section
open Set MeasureTheory
namespace FormalDP

/-- A closed relation with nonempty fibers in a compact real set admits a Borel
selection: choose the least real code in each fiber. -/
theorem exists_measurable_compact_real_selection
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {C : Set ℝ} (hC : IsCompact C) {R : Set (Y × C)} (hR : IsClosed R)
    (hne : ∀ y, ∃ c : C, (y, c) ∈ R) :
    ∃ a : Y → C, Measurable a ∧ ∀ y, (y, a y) ∈ R := by
  classical
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hclosed (y : Y) : IsClosed {c : C | (y, c) ∈ R} :=
    hR.preimage (continuous_const.prodMk continuous_id)
  have hex (y : Y) : ∃ c : C, (y, c) ∈ R ∧
      ∀ d : C, (y, d) ∈ R → c.val ≤ d.val := by
    obtain ⟨c, hc, hm⟩ := (hclosed y).isCompact.exists_isMinOn
      (hne y) continuous_subtypeVal.continuousOn
    exact ⟨c, hc, fun d hd => hm hd⟩
  choose a ha hmin using hex
  have hm : Measurable (fun y => (a y).val) := by
    apply measurable_of_Iic
    intro r
    have hclosedR : IsClosed (R ∩ {z : Y × C | z.2.val ≤ r}) :=
      hR.inter (isClosed_le (continuous_subtypeVal.comp continuous_snd) continuous_const)
    have hp := isClosedMap_fst_of_compactSpace _ hclosedR
    have he : (fun y => (a y).val) ⁻¹' Iic r =
        Prod.fst '' (R ∩ {z : Y × C | z.2.val ≤ r}) := by
      ext y
      constructor
      · intro hy
        exact ⟨(y, a y), ⟨ha y, hy⟩, rfl⟩
      · rintro ⟨⟨z, c⟩, ⟨hz, hc⟩, rfl⟩
        exact (hmin z c hz).trans hc
    rw [he]
    exact hp.measurableSet
  exact ⟨a, hm.subtype_mk, ha⟩

/-- Every closed relation into a nonempty compact metric space, with all
fibers nonempty, has a Borel measurable selection. -/
theorem exists_measurable_compact_selection
    {Y K : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K]
    {R : Set (Y × K)} (hR : IsClosed R) (hne : ∀ y, ∃ k, (y, k) ∈ R) :
    ∃ a : Y → K, Measurable a ∧ ∀ y, (y, a y) ∈ R := by
  obtain ⟨f, hf, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact K
  let g := f ∘ cantorSetHomeomorphNatToBool
  have hg : Continuous g := hf.comp cantorSetHomeomorphNatToBool.continuous
  have hgs : Function.Surjective g := hsurj.comp cantorSetHomeomorphNatToBool.surjective
  let S : Set (Y × cantorSet) := {z | (z.1, g z.2) ∈ R}
  have hs : IsClosed S := hR.preimage (continuous_fst.prodMk (hg.comp continuous_snd))
  have hsn (y : Y) : ∃ c : cantorSet, (y, c) ∈ S := by
    obtain ⟨k, hk⟩ := hne y
    obtain ⟨c, hc⟩ := hgs k
    exact ⟨c, by simpa only [S, mem_ofPred_eq, hc] using hk⟩
  obtain ⟨a, ha, hmem⟩ := exists_measurable_compact_real_selection isCompact_cantorSet hs hsn
  exact ⟨g ∘ a, hg.measurable.comp ha, hmem⟩

/-- A continuous mean map on a compact metric parameter space has a globally
Borel measurable exact closest-mean readout, including ties. -/
theorem exists_measurable_closest_mean
    {Y K : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K]
    (h : K → Y) (hc : Continuous h) :
    ∃ a : Y → K, Measurable a ∧ ∀ y k, dist y (h (a y)) ≤ dist y (h k) := by
  let R : Set (Y × K) := {z | dist z.1 (h z.2) = Metric.infDist z.1 (range h)}
  have hR : IsClosed R := isClosed_eq
    (continuous_fst.dist (hc.comp continuous_snd))
    ((Metric.continuous_infDist_pt (s := range h)).comp continuous_fst)
  have hn (y : Y) : ∃ k, (y, k) ∈ R := by
    obtain ⟨v, ⟨k, rfl⟩, he⟩ := (isCompact_range hc).exists_infDist_eq_dist
      (range_nonempty h) y
    exact ⟨k, he.symm⟩
  obtain ⟨a, ha, hmem⟩ := exists_measurable_compact_selection hR hn
  refine ⟨a, ha, ?_⟩
  intro y k
  have he : dist y (h (a y)) = Metric.infDist y (range h) := hmem y
  rw [he]
  exact Metric.infDist_le_dist_of_mem (mem_range_self k)

end FormalDP
end

end

section

/-! Euclidean metric projection onto a nonempty compact convex set.
The readouts in `lem:unified-compact-charts` use actual closed-ball projection. -/
noncomputable section
open Set
open scoped RealInnerProductSpace NNReal
namespace FormalDP
variable {p : ℕ} {C : Set (E p)}

/-- The selected point is an actual nearest point; compact convex sets admit a unique one. -/
def compactProjection (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (x : E p) : E p :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hC.isComplete hconv x)

theorem compactProjection_mem (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (x : E p) : compactProjection hC hne hconv x ∈ C :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hC.isComplete hconv x)).1

/-- Variational characterization of the Euclidean projection. -/
theorem compactProjection_inner_le (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (x : E p) {y : E p} (hy : y ∈ C) :
    ⟪x - compactProjection hC hne hconv x, y - compactProjection hC hne hconv x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hconv (compactProjection_mem hC hne hconv x)).mp
    (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hC.isComplete hconv x)).2 y hy

/-- Projection fixes the whole closed set, including its boundary. -/
theorem compactProjection_eq_self (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    {x : E p} (hx : x ∈ C) : compactProjection hC hne hconv x = x := by
  have hh := compactProjection_inner_le hC hne hconv x hx
  rw [real_inner_self_eq_norm_sq] at hh
  have hz : ‖x - compactProjection hC hne hconv x‖ = 0 := by nlinarith [norm_nonneg (x - compactProjection hC hne hconv x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- Euclidean projection is nonexpansive, hence globally measurable and continuous. -/
theorem compactProjection_lipschitz (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C) :
    LipschitzWith 1 (compactProjection hC hne hconv) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := compactProjection hC hne hconv x
  let b := compactProjection hC hne hconv y
  have hx := compactProjection_inner_le hC hne hconv x (compactProjection_mem hC hne hconv y)
  have hy := compactProjection_inner_le hC hne hconv y (compactProjection_mem hC hne hconv x)
  change ⟪x - a, b - a⟫ ≤ 0 at hx
  change ⟪y - b, a - b⟫ ≤ 0 at hy
  have he : ⟪x - y, a - b⟫ - ⟪a - b, a - b⟫ =
      -⟪x - a, b - a⟫ - ⟪y - b, a - b⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hq : ‖a - b‖ ^ 2 ≤ ⟪x - y, a - b⟫ := by
    rw [real_inner_self_eq_norm_sq] at he
    linarith
  have hc := real_inner_le_norm (x - y) (a - b)
  change dist a b ≤ (1 : ℝ≥0) * dist x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  nlinarith [norm_nonneg (a - b), norm_nonneg (x - y)]

/-- The image is exactly the projected set, not just a bounded neighborhood of it. -/
theorem compactProjection_range (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C) :
    range (compactProjection hC hne hconv) = C := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact compactProjection_mem hC hne hconv y
  · intro hx
    exact ⟨x, compactProjection_eq_self hC hne hconv hx⟩

/-- Composing a locally Lipschitz readout on C with projection yields a globally
Lipschitz map with compact image. -/
theorem compactProjection_readout {m : ℕ} {Ψ : E p → E m} {L : ℝ≥0}
    (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hΨ : LipschitzOnWith L Ψ C) :
    LipschitzWith L (Ψ ∘ compactProjection hC hne hconv) ∧
      IsCompact (range (Ψ ∘ compactProjection hC hne hconv)) := by
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hp := (compactProjection_lipschitz hC hne hconv).dist_le_mul x y
    have hb := mul_le_mul_of_nonneg_left hp L.coe_nonneg
    exact (hΨ.dist_le_mul _ (compactProjection_mem hC hne hconv x)
      _ (compactProjection_mem hC hne hconv y)).trans (by simpa using hb)
  · rw [range_comp, compactProjection_range]
    exact hC.image_of_continuousOn hΨ.continuousOn
end FormalDP
end

end

section

/-! Global Lipschitz versions of local moment inverses.
A coordinate Lipschitz extension supplies the outside-chart definition; inside a
neighborhood it agrees exactly with the inverse-function-theorem inverse. -/
noncomputable section
open Filter
open scoped Topology NNReal
namespace FormalDP
variable {p : ℕ}

/-- A nonsingular coordinate matrix yields an equivalence with the same operator. -/
theorem exists_equiv_of_operatorMatrix_det_ne_zero (A : E p →L[ℝ] E p)
    (hA : (operatorMatrix p A).det ≠ 0) :
    ∃ e : E p ≃L[ℝ] E p, (e : E p →L[ℝ] E p) = A := by
  let e := LinearEquiv.ofIsUnitDet (v := (EuclideanSpace.basisFun (Fin p) ℝ).toBasis)
    (v' := (EuclideanSpace.basisFun (Fin p) ℝ).toBasis) (f := A.toLinearMap)
    (isUnit_iff_ne_zero.mpr hA)
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

/-- The inverse operator has exactly the nonsingular inverse coordinate matrix. -/
theorem operatorMatrix_equiv_symm (e : E p ≃L[ℝ] E p) :
    operatorMatrix p (e.symm : E p →L[ℝ] E p) =
      (operatorMatrix p (e : E p →L[ℝ] E p))⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_left_inv
  rw [← operatorMatrix_comp]
  have he : (e.symm : E p →L[ℝ] E p).comp (e : E p →L[ℝ] E p) =
      ContinuousLinearMap.id ℝ (E p) := by
    apply ContinuousLinearMap.ext
    intro x
    exact e.symm_apply_apply x
  rw [he]
  change LinearMap.toMatrix _ _ LinearMap.id = 1
  exact LinearMap.toMatrix_id _

/-- Finite-dimensional Lipschitz maps extend globally, with an irrelevant norm-equivalence
factor in the Lipschitz constant. No measurability of the subset is needed. -/
theorem exists_lipschitz_extension {f : E p → E p} {s : Set (E p)} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    ∃ (F : E p → E p) (L : ℝ≥0), LipschitzWith L F ∧ Set.EqOn f F s := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)
  obtain ⟨g, hg, he⟩ := (e.toContinuousLinearMap.lipschitz.comp_lipschitzOnWith hf).extend_pi
  refine ⟨fun x => e.symm (g x), _, e.symm.toContinuousLinearMap.lipschitz.comp hg, ?_⟩
  intro x hx
  change f x = e.symm (g x)
  rw [← he hx]
  exact (e.symm_apply_apply (f x)).symm

/-- C¹ and a nonsingular derivative produce a globally Lipschitz local inverse with
its strict derivative identified. The same map works for all sample sizes and budgets. -/
theorem exists_global_localInverse {g : E p → E p} {a : E p}
    (hg : ContDiffAt ℝ 1 g a) (A : E p →L[ℝ] E p)
    (hd : HasFDerivAt g A a) (hA : (operatorMatrix p A).det ≠ 0) :
    ∃ (F : E p → E p) (K : ℝ≥0) (e : E p ≃L[ℝ] E p),
      (e : E p →L[ℝ] E p) = A ∧ LipschitzWith K F ∧
      (∀ᶠ θ in 𝓝 a, F (g θ) = θ) ∧
      HasStrictFDerivAt F (e.symm : E p →L[ℝ] E p) (g a) := by
  obtain ⟨e, he⟩ := exists_equiv_of_operatorMatrix_det_ne_zero A hA
  have hs : HasStrictFDerivAt g (e : E p →L[ℝ] E p) a := by
    rw [he]
    exact hg.hasStrictFDerivAt' hd (by norm_num)
  let f := hs.localInverse g e a
  have hi : HasStrictFDerivAt f (e.symm : E p →L[ℝ] E p) (g a) := hs.to_localInverse
  obtain ⟨L, s, hsnhds, hlip⟩ := hi.exists_lipschitzOnWith
  obtain ⟨F, K, hF, hEq⟩ := exists_lipschitz_extension hlip
  have hfe : F =ᶠ[𝓝 (g a)] f := Filter.Eventually.mono hsnhds fun x hx => (hEq hx).symm
  refine ⟨F, K, e, he, hF, ?_, hi.congr_of_eventuallyEq hfe.symm⟩
  filter_upwards [hs.eventually_left_inverse, hd.continuousAt.tendsto.eventually hfe] with θ hθ heq
  exact heq.trans hθ
/-- A strict derivative gives a uniform small-increment remainder for moving centers.
The radius depends only on ε, not on the center within the stated neighborhood. -/
theorem localInverse_uniform_remainder {g F : E p → E p} {a : E p}
    {B : E p →L[ℝ] E p} (hg : ContinuousAt g a)
    (hleft : ∀ᶠ θ in 𝓝 a, F (g θ) = θ)
    (hd : HasStrictFDerivAt F B (g a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ θ in 𝓝 a, ∀ z : E p, ‖z‖ < r →
      ‖F (g θ + z) - θ - B z‖ ≤ ε * ‖z‖ := by
  have hb : {q : E p × E p | ‖F q.1 - F q.2 - B (q.1 - q.2)‖ ≤ ε * ‖q.1 - q.2‖} ∈ 𝓝 (g a, g a) := hd.isLittleO.def hε
  obtain ⟨V, hVo, hVa, hV⟩ := exists_nhds_square hb
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hVa)
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hc := hg.tendsto.eventually (Metric.ball_mem_nhds (g a) (half_pos hr))
  filter_upwards [hc, hleft] with θ hθ hθleft
  intro z hz
  have hy : g θ ∈ V := hball (Metric.ball_subset_ball (show r / 2 ≤ r by linarith) hθ)
  have hx : g θ + z ∈ V := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hθnorm : ‖g θ - g a‖ < r / 2 := hθ
    calc
      ‖g θ + z - g a‖ = ‖(g θ - g a) + z‖ := by congr 1; abel
      _ ≤ ‖g θ - g a‖ + ‖z‖ := norm_add_le _ _
      _ < r := by linarith)
  have hbxy := hV (show (g θ + z, g θ) ∈ V ×ˢ V from ⟨hx, hy⟩)
  simpa only [Set.mem_ofPred_eq, hθleft, add_sub_cancel_left] using hbxy

/-- Global Lipschitz control bounds the remainder on the large-noise event. -/
theorem localInverse_global_remainder {m : ℕ} {g : E m → E p} {F : E p → E m} {θ : E m}
    {K : ℝ≥0} (hF : LipschitzWith K F) (hleft : F (g θ) = θ)
    (B : E p →L[ℝ] E m) (z : E p) :
    ‖F (g θ + z) - θ - B z‖ ≤ ((K : ℝ) + ‖B‖) * ‖z‖ := by
  calc
    _ ≤ ‖F (g θ + z) - θ‖ + ‖B z‖ := norm_sub_le _ _
    _ ≤ (K : ℝ) * ‖z‖ + ‖B‖ * ‖z‖ := by
      apply add_le_add
      · simpa only [dist_eq_norm, hleft, add_sub_cancel_left] using hF.dist_le_mul (g θ + z) (g θ)
      · exact B.le_opNorm z
    _ = _ := (add_mul _ _ _).symm
/-- Combining small-noise linearization and the global bound gives the deterministic
second/fourth-moment domination used for the uniform mean-square remainder. -/
theorem localInverse_squared_remainder_bound {g F : E p → E p} {a : E p}
    {B : E p →L[ℝ] E p} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hg : ContinuousAt g a) (hleft : ∀ᶠ θ in 𝓝 a, F (g θ) = θ)
    (hd : HasStrictFDerivAt F B (g a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ θ in 𝓝 a, ∀ z : E p,
      r ^ 2 * ‖F (g θ + z) - θ - B z‖ ^ 2 ≤
        r ^ 2 * ε ^ 2 * ‖z‖ ^ 2 + ((K : ℝ) + ‖B‖) ^ 2 * ‖z‖ ^ 4 := by
  obtain ⟨r, hr, hsmall⟩ := localInverse_uniform_remainder hg hleft hd hε
  refine ⟨r, hr, ?_⟩
  filter_upwards [hsmall, hleft] with θ hθ hl
  intro z
  by_cases hz : ‖z‖ < r
  · have hb := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg z)) |>.mpr (hθ z hz)
    have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg r)
    nlinarith [mul_nonneg (sq_nonneg ((K : ℝ) + ‖B‖)) (show 0 ≤ ‖z‖ ^ 4 by positivity)]
  · have hb := localInverse_global_remainder hF hl B z
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
    have hrz : r ^ 2 ≤ ‖z‖ ^ 2 := (sq_le_sq₀ hr.le (norm_nonneg z)).mpr (le_of_not_gt hz)
    have h₁ := mul_le_mul_of_nonneg_left hs (sq_nonneg r)
    have h₂ := mul_le_mul_of_nonneg_right hrz (show 0 ≤ ((K : ℝ) + ‖B‖) ^ 2 * ‖z‖ ^ 2 by positivity)
    nlinarith [show 0 ≤ r ^ 2 * ε ^ 2 * ‖z‖ ^ 2 by positivity]
end FormalDP
end

end

section

/-! Genuine C¹ inverse charts with Euclidean closed-ball projection.
The source closure is compact and lies in the prescribed ambient open set. -/
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace FormalDP
variable {p : ℕ}

/-- The complete geometric data used by one chart in `lem:unified-compact-charts`.
The source and all closures are taken in the ambient Euclidean parameter space. -/
structure ClosedBallInverseChart (g : E p → E p) (O : Set (E p)) where
  source : Set (E p)
  open_source : IsOpen source
  compact_closure : IsCompact (closure source)
  closure_subset : closure source ⊆ O
  center : E p
  radius : ℝ
  radius_pos : 0 < radius
  inverse : E p → E p
  inverseDomain : Set (E p)
  open_inverseDomain : IsOpen inverseDomain
  ball_subset_domain : Metric.closedBall center radius ⊆ inverseDomain
  inverse_contDiffOn : ContDiffOn ℝ 1 inverse inverseDomain
  inverse_image_subset : MapsTo inverse inverseDomain O
  right_inverse : ∀ y ∈ inverseDomain, g (inverse y) = y
  left_inverse : ∀ θ ∈ closure source, inverse (g θ) = θ
  image_inside_ball : MapsTo g (closure source) (Metric.ball center radius)
  lipschitzConstant : ℝ≥0
  inverse_lipschitz : LipschitzOnWith lipschitzConstant inverse (Metric.closedBall center radius)

namespace ClosedBallInverseChart
variable {g : E p → E p} {O : Set (E p)} (c : ClosedBallInverseChart g O)

/-- Enlarging the ambient admissible set preserves all chart geometry. -/
def enlarge {V : Set (E p)} (hOV : O ⊆ V) : ClosedBallInverseChart g V :=
  { c with closure_subset := c.closure_subset.trans hOV
           inverse_image_subset := fun _ hy => hOV (c.inverse_image_subset hy) }

/-- The stronger open-ball image condition implies the manuscript's interior inclusion. -/
theorem image_subset_interior : MapsTo g (closure c.source)
    (interior (Metric.closedBall c.center c.radius)) :=
  fun _ hθ => Metric.ball_subset_interior_closedBall (c.image_inside_ball hθ)

/-- The prescribed Euclidean projection, rather than an arbitrary Lipschitz extension. -/
def projection : E p → E p :=
  compactProjection (isCompact_closedBall c.center c.radius)
    ⟨c.center, Metric.mem_closedBall_self c.radius_pos.le⟩ (convex_closedBall c.center c.radius)

def readout : E p → E p := c.inverse ∘ c.projection

/-- Projection readout is globally Lipschitz, has compact image inside O, and is
exactly inverse on the entire source closure. -/
theorem readout_properties : LipschitzWith c.lipschitzConstant c.readout ∧
    IsCompact (range c.readout) ∧ (∀ y, c.readout y ∈ O) ∧
    ∀ θ ∈ closure c.source, c.readout (g θ) = θ := by
  have hh := compactProjection_readout (isCompact_closedBall c.center c.radius)
    ⟨c.center, Metric.mem_closedBall_self c.radius_pos.le⟩
    (convex_closedBall c.center c.radius) c.inverse_lipschitz
  refine ⟨hh.1, hh.2, ?_, ?_⟩
  · intro y
    exact c.inverse_image_subset (c.ball_subset_domain (compactProjection_mem _ _ _ y))
  · intro θ hθ
    change c.inverse (compactProjection _ _ _ (g θ)) = θ
    rw [compactProjection_eq_self (isCompact_closedBall c.center c.radius) ⟨c.center, Metric.mem_closedBall_self c.radius_pos.le⟩ (convex_closedBall c.center c.radius) (Metric.ball_subset_closedBall (c.image_inside_ball hθ))]
    exact c.left_inverse θ hθ
/-- The literal projected inverse has the strict inverse derivative at every
interior source point; projection is inactive on a neighborhood of the mean. -/
theorem readout_hasStrictFDerivAt {a : E p} (ha : a ∈ c.source)
    (e : E p ≃L[ℝ] E p) (hg : HasFDerivAt g (e : E p →L[ℝ] E p) a) :
    HasStrictFDerivAt c.readout (e.symm : E p →L[ℝ] E p) (g a) := by
  have hac := subset_closure ha
  have hy := c.ball_subset_domain (Metric.ball_subset_closedBall (c.image_inside_ball hac))
  have hi := c.inverse_contDiffOn.contDiffAt (c.open_inverseDomain.mem_nhds hy)
  let B := fderiv ℝ c.inverse (g a)
  have hB : HasFDerivAt c.inverse B (g a) := (hi.differentiableAt (by norm_num)).hasFDerivAt
  have hg' : HasFDerivAt g (e : E p →L[ℝ] E p) (c.inverse (g a)) := by
    rw [c.left_inverse a hac]
    exact hg
  have heq : g ∘ c.inverse =ᶠ[𝓝 (g a)] id := by
    filter_upwards [c.open_inverseDomain.mem_nhds hy] with y hy
    exact c.right_inverse y hy
  have hcomp := ((hg'.comp (g a) hB).congr_of_eventuallyEq heq.symm).unique
    (hasFDerivAt_id (g a))
  have hBe : B = (e.symm : E p →L[ℝ] E p) := by
    ext x : 1
    apply e.injective
    have hh := congrArg (fun L : E p →L[ℝ] E p => L x) hcomp
    simpa using hh
  have hr : c.readout =ᶠ[𝓝 (g a)] c.inverse := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (c.image_inside_ball hac)] with y hy
    change c.inverse (compactProjection _ _ _ y) = c.inverse y
    rw [compactProjection_eq_self (isCompact_closedBall c.center c.radius) ⟨c.center, Metric.mem_closedBall_self c.radius_pos.le⟩ (convex_closedBall c.center c.radius) (Metric.ball_subset_closedBall hy)]
  rw [← hBe]
  exact (hi.hasStrictFDerivAt' hB (by norm_num)).congr_of_eventuallyEq hr.symm

end ClosedBallInverseChart

/-- A C¹ map with nonsingular derivative has a closed-ball inverse chart inside
any prescribed open neighborhood of its base point, including in dimension zero. -/
theorem exists_closedBallInverseChart {g : E p → E p} {a : E p} {O : Set (E p)}
    (hO : IsOpen O) (ha : a ∈ O) (hg : ContDiffAt ℝ 1 g a)
    (A : E p →L[ℝ] E p) (hd : HasFDerivAt g A a) (hA : (operatorMatrix p A).det ≠ 0) :
    ∃ c : ClosedBallInverseChart g O, a ∈ c.source ∧ c.center = g a := by
  obtain ⟨e, he⟩ := exists_equiv_of_operatorMatrix_det_ne_zero A hA
  have hd' : HasFDerivAt g (e : E p →L[ℝ] E p) a := by rw [he]; exact hd
  let H := hg.toOpenPartialHomeomorph g hd' (by norm_num)
  let Ψ : E p → E p := H.symm
  have hsrc : a ∈ H.source := hg.mem_toOpenPartialHomeomorph_source hd' (by norm_num)
  have htgt : g a ∈ H.target := hg.image_mem_toOpenPartialHomeomorph_target hd' (by norm_num)
  have hia : Ψ (g a) = a := hg.localInverse_apply_image hd' (by norm_num)
  have hi : ContDiffAt ℝ 1 Ψ (g a) := hg.to_localInverse hd' (by norm_num)
  have hs : HasStrictFDerivAt g (e : E p →L[ℝ] E p) a := hg.hasStrictFDerivAt' hd' (by norm_num)
  have hdi : HasStrictFDerivAt Ψ (e.symm : E p →L[ℝ] E p) (g a) := hs.to_localInverse
  obtain ⟨L, B, hB, hlip⟩ := hdi.exists_lipschitzOnWith
  have hinO : ∀ᶠ y in 𝓝 (g a), Ψ y ∈ O := hi.continuousAt.eventually
    (by rw [hia]; exact hO.mem_nhds ha)
  have hN : ∀ᶠ y in 𝓝 (g a),
      ContDiffAt ℝ 1 Ψ y ∧ y ∈ H.target ∧ Ψ y ∈ O ∧ y ∈ B := by
    filter_upwards [hi.eventually (by norm_num), H.open_target.mem_nhds htgt, hinO, hB] with y hy hyt hyo hyb
    exact ⟨hy, hyt, hyo, hyb⟩
  obtain ⟨N, hNsub, hNo, hNa⟩ := mem_nhds_iff.mp hN
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp (hNo.mem_nhds hNa)
  have hclosed : Metric.closedBall (g a) (r / 2) ⊆ N := by
    intro y hy
    exact hrN (show dist y (g a) < r from lt_of_le_of_lt hy (by linarith))
  have hsource : ∀ᶠ θ in 𝓝 a,
      θ ∈ O ∧ θ ∈ H.source ∧ g θ ∈ Metric.ball (g a) (r / 2) := by
    filter_upwards [hO.mem_nhds ha, H.open_source.mem_nhds hsrc,
      hd.continuousAt.eventually (Metric.ball_mem_nhds (g a) (half_pos hr))] with θ hθ hθs hθg
    exact ⟨hθ, hθs, hθg⟩
  obtain ⟨q, hq, hqsub⟩ := Metric.mem_nhds_iff.mp hsource
  have hv : closure (Metric.ball a (q / 2)) ⊆
      {θ | θ ∈ O ∧ θ ∈ H.source ∧ g θ ∈ Metric.ball (g a) (r / 2)} := by
    intro θ hθ
    have hh := (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall) hθ
    exact hqsub (show dist θ a < q from lt_of_le_of_lt hh (by linarith))
  let c : ClosedBallInverseChart g O := {
    source := Metric.ball a (q / 2)
    open_source := Metric.isOpen_ball
    compact_closure := (isCompact_closedBall a (q / 2)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
    closure_subset := fun θ hθ => (hv hθ).1
    center := g a
    radius := r / 2
    radius_pos := half_pos hr
    inverse := Ψ
    inverseDomain := N
    open_inverseDomain := hNo
    ball_subset_domain := hclosed
    inverse_contDiffOn := fun y hy => (hNsub hy).1.contDiffWithinAt
    inverse_image_subset := fun y hy => (hNsub hy).2.2.1
    right_inverse := fun y hy => H.right_inv ((hNsub hy).2.1)
    left_inverse := fun θ hθ => H.left_inv ((hv hθ).2.1)
    image_inside_ball := fun θ hθ => (hv hθ).2.2
    lipschitzConstant := L
    inverse_lipschitz := hlip.mono (fun y hy => (hNsub (hclosed hy)).2.2.2) }
  exact ⟨c, Metric.mem_ball_self (half_pos hq), rfl⟩
end FormalDP
end

end

section

/-! Uniform first-order approximation over compact sets in an open C¹ domain.
The linear term is the derivative at the moving center, not a fixed base derivative. -/
noncomputable section
open Set Filter
open scoped Topology
namespace FormalDP
variable {p : ℕ}

/-- Compact restrictions of neighborhood C¹ maps are Lipschitz, including
operator-valued maps such as the derivative of a C² function. -/
theorem compact_contDiff_lipschitzOn_normed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : E p → V} {N S : Set (E p)}
    (hN : IsOpen N) (hF : ContDiffOn ℝ 1 F N) (hS : IsCompact S) (hSN : S ⊆ N) :
    ∃ L : NNReal, LipschitzOnWith L F S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  intro x hx
  obtain ⟨L, V, hV, hL⟩ := (hF.contDiffAt (hN.mem_nhds (hSN hx))).exists_lipschitzOnWith
  exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hV, hL⟩

/-- Smoothness on an open neighborhood makes the restriction to a compact
set Lipschitz. The compact set need not be convex or connected. -/
theorem compact_contDiff_lipschitzOn {m : ℕ} {F : E p → E m} {N S : Set (E p)}
    (hN : IsOpen N) (hF : ContDiffOn ℝ 1 F N) (hS : IsCompact S) (hSN : S ⊆ N) :
    ∃ L : NNReal, LipschitzOnWith L F S :=
  compact_contDiff_lipschitzOn_normed hN hF hS hSN

/-- A uniform quadratic Taylor remainder for every pair of points in a compact
set. The compact set need not be convex: nearby pairs use a compact tube inside
the open regularity domain; distant pairs use the compact Lipschitz bound. -/
theorem compact_contDiff_quadratic_remainder {m : ℕ} {F : E p → E m} {N S : Set (E p)}
    (hN : IsOpen N) (hF : ContDiffOn ℝ 2 F N) (hS : IsCompact S) (hSN : S ⊆ N) :
    ∃ C ≥ 0, ∀ t ∈ S, ∀ θ ∈ S,
      ‖F θ - F t - fderiv ℝ F t (θ - t)‖ ≤ C * dist θ t ^ 2 := by
  obtain ⟨r, hr, hrN⟩ := hS.exists_cthickening_subset_open hN hSN
  have hF1 : ContDiffOn ℝ 1 F N := hF.of_le (by norm_num)
  have hD : ContDiffOn ℝ 1 (fderiv ℝ F) N := hF.fderiv_of_isOpen hN (by norm_num)
  obtain ⟨L, hL⟩ := compact_contDiff_lipschitzOn_normed hN hD hS.cthickening hrN
  obtain ⟨A, hA⟩ := compact_contDiff_lipschitzOn hN hF1 hS hSN
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hD.continuousOn.mono hSN)
  let D : ℝ := A + max B 0
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max (L : ℝ) (D / r), (show 0 ≤ (L : ℝ) from L.coe_nonneg).trans (le_max_left _ _), ?_⟩
  intro t ht θ hθ
  have htT : t ∈ Metric.cthickening r S := Metric.self_subset_cthickening S ht
  by_cases hnear : dist θ t ≤ r
  · have hball : Metric.closedBall t (dist θ t) ⊆ Metric.cthickening r S :=
      (Metric.closedBall_subset_closedBall hnear).trans (Metric.closedBall_subset_cthickening ht r)
    have hd (z : E p) (hz : z ∈ Metric.closedBall t (dist θ t)) : DifferentiableAt ℝ F z :=
      (hF1.contDiffAt (hN.mem_nhds (hrN (hball hz)))).differentiableAt (by norm_num)
    have hbound (z : E p) (hz : z ∈ Metric.closedBall t (dist θ t)) :
        ‖fderiv ℝ F z - fderiv ℝ F t‖ ≤ (L : ℝ) * dist θ t := by
      calc
        _ ≤ (L : ℝ) * dist z t := by
          simpa only [dist_eq_norm] using hL.dist_le_mul z (hball hz) t htT
        _ ≤ _ := mul_le_mul_of_nonneg_left hz L.coe_nonneg
    have he := (convex_closedBall t (dist θ t)).norm_image_sub_le_of_norm_fderiv_le'
      hd hbound (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl)
    calc
      _ ≤ (L : ℝ) * dist θ t ^ 2 := by simpa only [dist_eq_norm, pow_two, mul_assoc] using he
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hrem : ‖F θ - F t - fderiv ℝ F t (θ - t)‖ ≤ D * dist θ t := by
      calc
        _ ≤ ‖F θ - F t‖ + ‖fderiv ℝ F t (θ - t)‖ := norm_sub_le _ _
        _ ≤ (A : ℝ) * dist θ t + max B 0 * dist θ t := add_le_add
          (by simpa only [dist_eq_norm] using hA.dist_le_mul θ hθ t ht)
          (((fderiv ℝ F t).le_opNorm _).trans (by
            rw [← dist_eq_norm]
            exact mul_le_mul_of_nonneg_right ((hB t ht).trans (le_max_left _ _)) dist_nonneg))
        _ = _ := by dsimp [D]; ring
    have htail : D * dist θ t ≤ (D / r) * dist θ t ^ 2 := by
      have hmul : (D * dist θ t) * r ≤ ((D / r) * dist θ t ^ 2) * r := by
        calc
          (D * dist θ t) * r ≤ (D * dist θ t) * dist θ t :=
            mul_le_mul_of_nonneg_left (le_of_not_ge hnear) (mul_nonneg hD0 dist_nonneg)
          _ = ((D / r) * dist θ t ^ 2) * r := by field_simp
      nlinarith
    exact hrem.trans (htail.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/-- Compact C¹ Taylor control, with one radius for the entire compact center set. -/
theorem compact_contDiff_uniform_remainder {m : ℕ} {F : E p → E m} {N S : Set (E p)}
    (hN : IsOpen N) (hF : ContDiffOn ℝ 1 F N) (hS : IsCompact S) (hSN : S ⊆ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y ∈ S, ∀ z : E p, ‖z‖ < r →
      ‖F (y + z) - F y - fderiv ℝ F y z‖ ≤ ε * ‖z‖ := by
  classical
  have hex (a : S) : ∃ V : Set (E p), IsOpen V ∧ a.val ∈ V ∧
      ∀ x ∈ V, ∀ y ∈ V,
        ‖F x - F y - fderiv ℝ F y (x - y)‖ ≤ ε * ‖x - y‖ := by
    have hc : ContDiffAt ℝ 1 F a.val := hF.contDiffAt (hN.mem_nhds (hSN a.property))
    have hd : HasStrictFDerivAt F (fderiv ℝ F a.val) a.val :=
      hc.hasStrictFDerivAt' (hc.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
    have hb : {q : E p × E p |
        ‖F q.1 - F q.2 - fderiv ℝ F a.val (q.1 - q.2)‖ ≤ ε / 2 * ‖q.1 - q.2‖} ∈
        𝓝 (a.val, a.val) := hd.isLittleO.def (half_pos hε)
    obtain ⟨V, hVo, hVa, hV⟩ := exists_nhds_square hb
    have hD : ContinuousAt (fderiv ℝ F) a.val :=
      (hF.continuousOn_fderiv_of_isOpen hN (by norm_num)).continuousAt (hN.mem_nhds (hSN a.property))
    have he := ((hD.sub (continuousAt_const (y := fderiv ℝ F a.val))).norm).eventually
      (eventually_lt_nhds (by simpa using half_pos hε : ‖fderiv ℝ F a.val - fderiv ℝ F a.val‖ < ε / 2))
    obtain ⟨T, hTsub, hTo, hTa⟩ := mem_nhds_iff.mp he
    refine ⟨V ∩ T, hVo.inter hTo, ⟨hVa, hTa⟩, ?_⟩
    intro x hx y hy
    have hmain := hV (show (x, y) ∈ V ×ˢ V from ⟨hx.1, hy.1⟩)
    have hdiff : ‖fderiv ℝ F a.val - fderiv ℝ F y‖ ≤ ε / 2 := by
      rw [norm_sub_rev]
      exact (hTsub hy.2).le
    calc
      _ = ‖(F x - F y - fderiv ℝ F a.val (x - y)) +
          (fderiv ℝ F a.val - fderiv ℝ F y) (x - y)‖ := by
        congr 1
        simp only [sub_apply]
        abel
      _ ≤ ‖F x - F y - fderiv ℝ F a.val (x - y)‖ +
          ‖(fderiv ℝ F a.val - fderiv ℝ F y) (x - y)‖ := norm_add_le _ _
      _ ≤ ε / 2 * ‖x - y‖ + ε / 2 * ‖x - y‖ := add_le_add hmain
        (((fderiv ℝ F a.val - fderiv ℝ F y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)))
      _ = ε * ‖x - y‖ := by ring
  choose V hVo hVa hV using hex
  obtain ⟨r, hr, hcover⟩ := lebesgue_number_lemma_of_metric hS hVo
    (by intro a ha; exact mem_iUnion.mpr ⟨⟨a, ha⟩, hVa ⟨a, ha⟩⟩)
  refine ⟨r, hr, ?_⟩
  intro y hy z hz
  obtain ⟨a, ha⟩ := hcover y hy
  have hplus : y + z ∈ V a := ha (by simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hz)
  simpa only [add_sub_cancel_left] using hV a (y + z) hplus y (ha (Metric.mem_ball_self hr))

/-- The normalized Taylor gap vanishes uniformly over compact moving centers
and every fixed bounded direction window. Only eventual positivity of the
scale is needed; finite zero prefixes are permitted. -/
theorem compact_contDiff_normalized_remainder {m : ℕ}
    {F : E p → E m} {N S : Set (E p)}
    (hN : IsOpen N) (hF : ContDiffOn ℝ 1 F N) (hS : IsCompact S) (hSN : S ⊆ N)
    (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 0))
    (hσpos : ∀ᶠ n in atTop, 0 < σ n) {R : ℝ} (hR : 0 ≤ R) :
    ∀ e > 0, ∀ᶠ n in atTop, ∀ t ∈ S, ∀ h : E p, ‖h‖ ≤ R →
      ‖(σ n)⁻¹ • (F (t + σ n • h) - F t) - fderiv ℝ F t h‖ ≤ e := by
  intro e he
  obtain ⟨r, hr, hrem⟩ := compact_contDiff_uniform_remainder hN hF hS hSN
    (div_pos he (by linarith : 0 < R + 1))
  have hs : Tendsto (fun n => σ n * (R + 1)) atTop (𝓝 0) := by
    simpa using hσ.mul_const (R + 1)
  filter_upwards [hσpos, hs.eventually (eventually_lt_nhds hr)] with n hn hsmall
  intro t ht h hh
  have hnorm : ‖σ n • h‖ = σ n * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg hn.le]
  have hz : ‖σ n • h‖ < r := by
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left (hh.trans (by linarith)) hn.le).trans_lt hsmall
  have hb := hrem t ht (σ n • h) hz
  have hid : (σ n)⁻¹ • (F (t + σ n • h) - F t) - fderiv ℝ F t h =
      (σ n)⁻¹ • (F (t + σ n • h) - F t - fderiv ℝ F t (σ n • h)) := by
    simp only [smul_sub, map_smul, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  calc
    _ ≤ (σ n)⁻¹ * (e / (R + 1) * (σ n * ‖h‖)) := by
      exact mul_le_mul_of_nonneg_left (by simpa only [hnorm] using hb) (inv_nonneg.mpr hn.le)
    _ = e / (R + 1) * ‖h‖ := by field_simp
    _ ≤ e / (R + 1) * (R + 1) :=
      mul_le_mul_of_nonneg_left (hh.trans (by linarith)) (by positivity)
    _ = e := div_mul_cancel₀ _ (by linarith)
end FormalDP
end

end

section

/-! Uniform quadratic remainders imply continuous finite-dimensional derivatives. -/
noncomputable section
open Filter
open scoped Topology
namespace FormalDP
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Uniform quadratic control makes directional difference quotients converge
uniformly in their base point, and hence the derivative is continuous. -/
theorem continuous_derivative_of_quadratic_remainder (F : V → H) (A : V → V →L[ℝ] H)
    (hF : Continuous F) {C : ℝ}
    (hR : ∀ x h, ‖F (x+h)-F x-A x h‖ ≤ C*‖h‖^2) : Continuous A := by
  apply continuous_clm_apply.mpr
  intro v
  let Q : ℝ → V → H := fun t x => t⁻¹ • (F (x+t • v)-F x)
  have hQ (t : ℝ) : Continuous (Q t) :=
    continuous_const.smul ((hF.comp (continuous_id.add continuous_const)).sub hF)
  have hbound (t : ℝ) (ht : t ≠ 0) (x : V) :
      ‖Q t x-A x v‖ ≤ C*|t| *‖v‖^2 := by
    have he : Q t x-A x v = t⁻¹ • (F (x+t • v)-F x-A x (t • v)) := by
      simp [Q, smul_sub, map_smul, smul_smul, ht]
    rw [he, norm_smul, Real.norm_eq_abs, abs_inv]
    have hh := mul_le_mul_of_nonneg_left (hR x (t • v)) (inv_nonneg.mpr (abs_nonneg t))
    calc
      _ ≤ |t|⁻¹*(C*‖t • v‖^2) := hh
      _ = _ := by
        rw [norm_smul, Real.norm_eq_abs]
        field_simp
  have hlim : TendstoUniformly Q (fun x => A x v) (𝓝[≠] (0 : ℝ)) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hc : ContinuousAt (fun t : ℝ => C*|t| *‖v‖^2) 0 := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, C*|t| *‖v‖^2 < ε :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by simpa using hε))
    have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [he, hn] with t he ht
    intro x
    rw [dist_comm, dist_eq_norm]
    exact (hbound t ht x).trans_lt he
  exact hlim.continuous (Filter.Eventually.of_forall hQ).frequently

end FormalDP
end

end

noncomputable section
open Set Filter
open scoped Topology NNReal
namespace FormalDP.ClosedBallInverseChart
variable {p m : ℕ} {g : E p → E p} {O : Set (E p)} (c : ClosedBallInverseChart g O)

/-- The actual target readout uses the same projected inverse chart. -/
def targetReadout (ψ : E p → E m) : E p → E m := ψ ∘ c.readout

/-- A C¹ target on the chart's admissible domain yields a globally Lipschitz
readout with compact image. No global regularity of the target is assumed. -/
theorem targetReadout_properties {ψ : E p → E m} (hψ : ContDiffOn ℝ 1 ψ O) :
    ∃ L : ℝ≥0, LipschitzWith L (c.targetReadout ψ) ∧
      IsCompact (range (c.targetReadout ψ)) ∧
      (∀ y, c.targetReadout ψ y ∈ ψ '' O) ∧
      ∀ θ ∈ closure c.source, c.targetReadout ψ (g θ) = ψ θ := by
  have hc : ContDiffOn ℝ 1 (ψ ∘ c.inverse) c.inverseDomain :=
    hψ.comp c.inverse_contDiffOn c.inverse_image_subset
  obtain ⟨L,hL⟩ := (hc.mono c.ball_subset_domain).exists_lipschitzOnWith
    (by norm_num) (convex_closedBall c.center c.radius) (isCompact_closedBall c.center c.radius)
  have hp := compactProjection_readout (isCompact_closedBall c.center c.radius)
    ⟨c.center, Metric.mem_closedBall_self c.radius_pos.le⟩
    (convex_closedBall c.center c.radius) hL
  refine ⟨L,hp.1,hp.2,?_,?_⟩
  · intro y
    exact ⟨c.readout y,c.readout_properties.2.2.1 y,rfl⟩
  · intro θ hθ
    change ψ (c.readout (g θ)) = ψ θ
    rw [c.readout_properties.2.2.2 θ hθ]

/-- Uniformly small noise leaves projection inactive throughout the source closure. -/
theorem exists_projection_radius (hg : ContinuousOn g (closure c.source)) : ∃ δ > 0,
    ∀ θ ∈ closure c.source, ∀ z : E p, ‖z‖ < δ →
      g θ+z ∈ Metric.ball c.center c.radius ∧ c.readout (g θ+z) = c.inverse (g θ+z) := by
  let S := g '' closure c.source
  have hS : IsCompact S := c.compact_closure.image_of_continuousOn hg
  have hsub : S ⊆ Metric.ball c.center c.radius := by
    rintro _ ⟨θ,hθ,rfl⟩
    exact c.image_inside_ball hθ
  obtain ⟨δ,hδ,hball⟩ := hS.exists_thickening_subset_open Metric.isOpen_ball hsub
  refine ⟨δ,hδ,?_⟩
  intro θ hθ z hz
  have hb : g θ+z ∈ Metric.ball c.center c.radius := by
    apply hball
    exact Metric.mem_thickening_iff.mpr ⟨g θ,⟨θ,hθ,rfl⟩,
      by simpa only [dist_eq_norm,add_sub_cancel_left] using hz⟩
  refine ⟨hb,?_⟩
  change c.inverse (compactProjection _ _ _ _) = _
  rw [compactProjection_eq_self (isCompact_closedBall c.center c.radius) ⟨c.center, Metric.mem_closedBall_self c.radius_pos.le⟩ (convex_closedBall c.center c.radius) (Metric.ball_subset_closedBall hb)]

/-- The actual target readout has one Taylor radius valid for every chart center.
The derivative is evaluated at the moving mean, before projection. -/
theorem targetReadout_uniform_remainder (hg : ContinuousOn g (closure c.source))
    {ψ : E p → E m} (hψ : ContDiffOn ℝ 1 ψ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ θ ∈ closure c.source, ∀ z : E p, ‖z‖ < r →
      ‖c.targetReadout ψ (g θ+z)-ψ θ-fderiv ℝ (ψ ∘ c.inverse) (g θ) z‖ ≤ ε*‖z‖ := by
  have hc : ContDiffOn ℝ 1 (ψ ∘ c.inverse) c.inverseDomain :=
    hψ.comp c.inverse_contDiffOn c.inverse_image_subset
  have hS : IsCompact (g '' closure c.source) := c.compact_closure.image_of_continuousOn hg
  have hsub : g '' closure c.source ⊆ c.inverseDomain := by
    rintro _ ⟨θ,hθ,rfl⟩
    exact c.ball_subset_domain (Metric.ball_subset_closedBall (c.image_inside_ball hθ))
  obtain ⟨r,hr,he⟩ := compact_contDiff_uniform_remainder c.open_inverseDomain hc hS hsub hε
  obtain ⟨δ,hδ,hproj⟩ := c.exists_projection_radius hg
  refine ⟨min r δ,lt_min hr hδ,?_⟩
  intro θ hθ z hz
  have hh := he (g θ) ⟨θ,hθ,rfl⟩ z (hz.trans_le (min_le_left _ _))
  change ‖ψ (c.readout (g θ+z))-ψ θ-_‖ ≤ _
  rw [(hproj θ hθ z (hz.trans_le (min_le_right _ _))).2]
  simpa only [Function.comp_apply,c.left_inverse θ hθ] using hh

/-- The moving target derivatives are uniformly bounded on the compact mean image. -/
theorem targetReadout_derivative_bound (hg : ContinuousOn g (closure c.source))
    {ψ : E p → E m} (hψ : ContDiffOn ℝ 1 ψ O) :
    ∃ C ≥ 0, ∀ θ ∈ closure c.source, ‖fderiv ℝ (ψ ∘ c.inverse) (g θ)‖ ≤ C := by
  have hc : ContDiffOn ℝ 1 (ψ ∘ c.inverse) c.inverseDomain :=
    hψ.comp c.inverse_contDiffOn c.inverse_image_subset
  have hS : IsCompact (g '' closure c.source) := c.compact_closure.image_of_continuousOn hg
  have hsub : g '' closure c.source ⊆ c.inverseDomain := by
    rintro _ ⟨θ,hθ,rfl⟩
    exact c.ball_subset_domain (Metric.ball_subset_closedBall (c.image_inside_ball hθ))
  have hD := hc.continuousOn_fderiv_of_isOpen c.open_inverseDomain (by norm_num)
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp
    (hS.image_of_continuousOn (hD.mono hsub)).isBounded
  exact ⟨max C 0,le_max_right _ _,fun θ hθ =>
    (hC _ ⟨g θ,⟨θ,hθ,rfl⟩,rfl⟩).trans (le_max_left _ _)⟩

/-- The derivative of the target readout is the target derivative composed with
the chart inverse derivative, with projection inactive at the mean. -/
theorem targetReadout_hasFDerivAt {ψ : E p → E m} {θ : E p}
    (hθ : θ ∈ closure c.source) {B : E p →L[ℝ] E m} (hψ : HasFDerivAt ψ B θ)
    {D : E p →L[ℝ] E p} (hD : HasFDerivAt c.inverse D (g θ)) :
    HasFDerivAt (c.targetReadout ψ) (B.comp D) (g θ) := by
  have hψ' : HasFDerivAt ψ B (c.inverse (g θ)) := by rw [c.left_inverse θ hθ]; exact hψ
  have he : c.targetReadout ψ =ᶠ[𝓝 (g θ)] ψ ∘ c.inverse := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (c.image_inside_ball hθ)] with y hy
    change ψ (c.inverse (compactProjection _ _ _ y)) = ψ (c.inverse y)
    rw [compactProjection_eq_self (isCompact_closedBall c.center c.radius) ⟨c.center, Metric.mem_closedBall_self c.radius_pos.le⟩ (convex_closedBall c.center c.radius) (Metric.ball_subset_closedBall hy)]
  exact (hψ'.comp (g θ) hD).congr_of_eventuallyEq he

end FormalDP.ClosedBallInverseChart
end

noncomputable section
open Set
namespace FormalDP

/-- A continuous compact family of injective linear maps has a common lower
norm bound. The codomain need not be finite dimensional. -/
theorem compact_linearFamily_lower_bound
    {T F : Type*} [TopologicalSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℕ} {K : Set T} (hK : IsCompact K)
    (A : T → E p →L[ℝ] F) (hA : ContinuousOn A K)
    (hinj : ∀ t ∈ K, Function.Injective (A t)) :
    ∃ c > 0, ∀ t ∈ K, ∀ h, c * ‖h‖ ≤ ‖A t h‖ := by
  let S : Set (T × E p) := K ×ˢ Metric.sphere 0 1
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 1)
  have hc : ContinuousOn (fun z : T × E p => ‖A z.1 z.2‖) S :=
    ((hA.comp (s := S) continuousOn_fst (fun _ hz => hz.1)).clm_apply continuousOn_snd).norm
  have hunit {h : E p} (hh : h ≠ 0) : ‖h‖⁻¹ • h ∈ Metric.sphere (0 : E p) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg h)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]
  by_cases hne : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hc
    have hz0 : z.2 ≠ 0 := by
      have hu : ‖z.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz.2
      intro he
      simp [he] at hu
    have hp : 0 < ‖A z.1 z.2‖ := norm_pos_iff.mpr (by
      intro he
      exact hz0 (hinj z.1 hz.1 (he.trans (map_zero (A z.1)).symm)))
    refine ⟨‖A z.1 z.2‖, hp, ?_⟩
    intro t ht h
    by_cases hh : h = 0
    · simp [hh]
    have hb := hmin (show (t, ‖h‖⁻¹ • h) ∈ S from ⟨ht, hunit hh⟩)
    change ‖A z.1 z.2‖ ≤ ‖A t (‖h‖⁻¹ • h)‖ at hb
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg h))] at hb
    calc ‖A z.1 z.2‖ * ‖h‖ ≤ (‖h‖⁻¹ * ‖A t h‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg h)
      _ = ‖A t h‖ := by field_simp
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht h
    have hh : h = 0 := by
      by_contra hh
      exact hne ⟨(t, ‖h‖⁻¹ • h), ht, hunit hh⟩
    simp [hh]

end FormalDP
end
