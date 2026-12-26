import FormalDP.Statistics.Experiments.FinitePartitionInfluence
import FormalDP.Statistics.Models.Categorical.Regularity

/-!
# Smooth finite-partition charts

Actual finite observations of a smooth density model: probability coordinates,
full score derivatives, Fisher information, local categorical charts, and a
finite cover by near-efficient sampling charts.

This supplies the sampling branch of `lem:compact-general-charts` and
`eq:compact-general-sampling-chart-risk`. Statistical chart selection is
separate from calibrated private releases and their uniform finite-sample risk.
The source's DQM model enters through `DQMDensityModel.toC1DensityScoreModel`;
all probability laws and score matrices remain those of that actual model.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace Matrix
namespace FormalDP.C1DensityScoreModel
attribute [local instance] Classical.propDecidable
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}
  {U : Set (E p)} (M : C1DensityScoreModel μ U)

/-- Finite observations inherit every available order of L¹ density smoothness. -/
theorem partitionCoordinates_contDiff_of_density {r : WithTop ℕ∞}
    (hr : ContDiffOn ℝ r M.densityMap U)
    (f : X → Option (Fin d)) (hf : Measurable f) :
    ContDiffOn ℝ r (M.partitionCoordinates f hf) U :=
  (partitionMassOperator f hf).contDiff.comp_contDiffOn hr

/-- The full cell derivative includes the baseline coordinate and is the
actual integrated-score matrix. -/
theorem partitionCoordinates_full_derivative
    (f : X → Option (Fin d)) (hf : Measurable f) (θ : U) :
    categoricalBaselineMatrix d * rectangularOperatorMatrix
      (fderiv ℝ (M.partitionCoordinates f hf) θ.val) =
      finitePartitionScoreMatrix (M.score θ) f := by
  have hs (i : Fin d) (j : Fin p) :
      rectangularOperatorMatrix (fderiv ℝ (M.partitionCoordinates f hf) θ.val) i j =
        finitePartitionScoreMatrix (M.score θ) f (some i) j := by
    rw [rectangularOperatorMatrix_apply, real_inner_comm, EuclideanSpace.inner_basisFun_real,
      M.partitionCoordinates_derivative_basis f hf θ]
    exact (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin p => ℝ) j).integral_comp_comm
      ((M.score θ).memLp.integrable (by norm_num)).integrableOn
  ext a j
  cases a with
  | some i => simpa [Matrix.mul_apply, categoricalBaselineMatrix] using hs i j
  | none =>
    have hz := finitePartitionScoreMatrix_sum (M.score θ) f hf j
    simp only [Fintype.sum_option] at hz
    simp only [Matrix.mul_apply, categoricalBaselineMatrix, Option.elim_none, neg_one_mul, Finset.sum_neg_distrib]
    simp_rw [hs]
    linarith

/-- The coordinate formula uses exactly the original model's cell probabilities. -/
theorem partitionCoordinates_weights
    (f : X → Option (Fin d)) (hf : Measurable f) (θ : U)
    (hp : M.partitionCoordinates f hf θ.val ∈ openCategoricalSimplex d) (a : Option (Fin d)) :
    categoricalWeight (M.partitionCoordinates f hf θ.val) a =
      (μ.withDensity (fun x => M.density θ.val x)).real (f ⁻¹' {a}) := by
  have he := congrArg (fun P : Measure (Option (Fin d)) => P.real {a})
    (M.partitionCoordinates_law f hf θ hp)
  simpa only [Measure.real, categoricalLaw_singleton,
    ENNReal.toReal_ofReal (categoricalWeight_pos ⟨_, hp⟩ a).le,
    Measure.map_apply hf (measurableSet_singleton a)] using he

/-- Finite-partition information in free probability coordinates. -/
def partitionInformation (f : X → Option (Fin d)) (hf : Measurable f) (t : E p) :
    Matrix (Fin p) (Fin p) ℝ :=
  finiteProbabilityInformation (categoricalWeight (M.partitionCoordinates f hf t))
    (categoricalBaselineMatrix d * rectangularOperatorMatrix
      (fderiv ℝ (M.partitionCoordinates f hf) t))

/-- The moving-coordinate information is the actual conditional-score Fisher matrix. -/
theorem partitionInformation_eq
    (f : X → Option (Fin d)) (hf : Measurable f) (θ : U)
    (hp : M.partitionCoordinates f hf θ.val ∈ openCategoricalSimplex d) :
    M.partitionInformation f hf θ.val = finitePartitionInformationMatrix (M.score θ) f := by
  classical
  unfold partitionInformation finiteProbabilityInformation finitePartitionInformationMatrix
  rw [M.partitionCoordinates_full_derivative f hf θ]
  have hw : categoricalWeight (M.partitionCoordinates f hf θ.val) =
      (fun a => (μ.withDensity (fun x => M.density θ.val x)).real (f ⁻¹' {a})) :=
    funext (M.partitionCoordinates_weights f hf θ hp)
  rw [hw]
  congr 2
  ext a b
  simp only [Matrix.diagonal_apply]
  split_ifs <;> rfl

/-- A positive finite observation has one actual categorical parameter map
on an open neighborhood, retaining the full smoothness of the density. -/
theorem exists_partitionParameter_chart {r : WithTop ℕ∞}
    (hr : ContDiffOn ℝ r M.densityMap U)
    (f : X → Option (Fin d)) (hf : Measurable f) (θ₀ : U)
    (hp : ∀ a, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {a}) ≠ 0) :
    ∃ (V : Set (E p)) (q : E p → CategoricalParameter d),
      IsOpen V ∧ θ₀.val ∈ V ∧ V ⊆ U ∧
      ContDiffOn ℝ r (fun t => (q t).val) V ∧
      (∀ t ∈ V, (q t).val = M.partitionCoordinates f hf t) ∧
      (∀ t : U, t.val ∈ V → categoricalLaw (q t.val) =
        (μ.withDensity (fun x => M.density t.val x)).map f) := by
  classical
  let q₀ : CategoricalParameter d :=
    ⟨M.partitionCoordinates f hf θ₀.val, M.partitionCoordinates_mem f hf θ₀ hp⟩
  let q : E p → CategoricalParameter d := fun t =>
    if ht : M.partitionCoordinates f hf t ∈ openCategoricalSimplex d then
      ⟨M.partitionCoordinates f hf t, ht⟩ else q₀
  have hpos : ∀ᶠ t in 𝓝 θ₀.val, M.partitionCoordinates f hf t ∈ openCategoricalSimplex d :=
    (M.partitionCoordinates_hasFDerivAt f hf θ₀).continuousAt
      ((openCategoricalSimplex_isOpen d).mem_nhds q₀.property)
  obtain ⟨V, hVsub, hV, hθ⟩ := mem_nhds_iff.mp (hpos.and (M.open_domain.mem_nhds θ₀.property))
  have hv (t : E p) (ht : t ∈ V) : (q t).val = M.partitionCoordinates f hf t := by
    simp only [q, dite_eq_left (hVsub ht).1]
  refine ⟨V, q, hV, hθ, (fun _ ht => (hVsub ht).2), ?_, hv, ?_⟩
  · exact ((M.partitionCoordinates_contDiff_of_density hr f hf).mono
      (fun _ ht => (hVsub ht).2)).congr hv
  · intro t ht
    have he : q t.val = ⟨M.partitionCoordinates f hf t.val, (hVsub ht).1⟩ :=
      Subtype.ext (hv t.val ht)
    rw [he]
    exact M.partitionCoordinates_law f hf t (hVsub ht).1

/-- The actual information field is continuous at every positive finite observation. -/
theorem partitionInformation_continuousAt
    (f : X → Option (Fin d)) (hf : Measurable f) (θ : U)
    (hp : M.partitionCoordinates f hf θ.val ∈ openCategoricalSimplex d) :
    ContinuousAt (M.partitionInformation f hf) θ.val := by
  have hq := (M.partitionCoordinates_hasFDerivAt f hf θ).continuousAt
  have hder : ContinuousAt (fderiv ℝ (M.partitionCoordinates f hf)) θ.val :=
    ((M.partitionCoordinates_contDiff f hf).continuousOn_fderiv_of_isOpen
      M.open_domain le_rfl θ.val θ.property).continuousAt (M.open_domain.mem_nhds θ.property)
  have hB : ContinuousAt (fun t : E p =>
      rectangularOperatorMatrix (fderiv ℝ (M.partitionCoordinates f hf) t)) θ.val :=
    rectangularOperatorMatrix_continuous.continuousAt.comp hder
  have hw : ContinuousAt (fun t => Matrix.diagonal
      (fun a => (categoricalWeight (M.partitionCoordinates f hf t) a)⁻¹)) θ.val := by
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro b
    by_cases hab : a = b
    · subst b
      simp only [Matrix.diagonal_apply_eq]
      exact ((categoricalWeight_contDiff a 1).continuous.continuousAt.comp hq).inv₀
        (categoricalWeight_pos ⟨_, hp⟩ a).ne'
    · simp only [Matrix.diagonal_apply_ne _ hab]
      exact continuousAt_const
  have hm : Continuous (fun z : Matrix (Fin d) (Fin p) ℝ ×
      Matrix (Option (Fin d)) (Option (Fin d)) ℝ =>
        (categoricalBaselineMatrix d * z.1).transpose * z.2 * (categoricalBaselineMatrix d * z.1)) := by
    fun_prop
  have hh := hm.continuousAt.comp (hB.prodMk hw)
  apply hh.congr
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_def, partitionInformation, finiteProbabilityInformation]

/-- Positive Fisher information of a finite observation persists on an open
neighborhood; the positivity is derived from the actual score matrix. -/
theorem partitionInformation_eventually_posDef
    (f : X → Option (Fin d)) (hf : Measurable f) (θ : U)
    (hp : ∀ a, (μ.withDensity (fun x => M.density θ.val x)) (f ⁻¹' {a}) ≠ 0)
    (hI : (finitePartitionInformationMatrix (M.score θ) f).PosDef) :
    ∀ᶠ t in 𝓝 θ.val, (M.partitionInformation f hf t).PosDef := by
  classical
  have hq := M.partitionCoordinates_mem f hf θ hp
  have hi : (M.partitionInformation f hf θ.val).PosDef := by
    rwa [M.partitionInformation_eq f hf θ hq]
  have hc := M.partitionInformation_continuousAt f hf θ hq
  have hpos : ∀ᶠ t in 𝓝 θ.val, M.partitionCoordinates f hf t ∈ openCategoricalSimplex d :=
    (M.partitionCoordinates_hasFDerivAt f hf θ).continuousAt
      ((openCategoricalSimplex_isOpen d).mem_nhds hq)
  filter_upwards [(continuous_id.matrix_det.continuousAt.comp hc).eventually (eventually_gt_nhds hi.det_pos), hpos] with t ht hqt
  have hpsd : (M.partitionInformation f hf t).PosSemidef := by
    unfold partitionInformation finiteProbabilityInformation
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal (fun a =>
        (inv_pos.mpr (categoricalWeight_pos ⟨_, hqt⟩ a)).le)).conjTranspose_mul_mul_same
        (categoricalBaselineMatrix d * rectangularOperatorMatrix
          (fderiv ℝ (M.partitionCoordinates f hf) t))
  exact hpsd.posDef_iff_det_ne_zero.mpr ht.ne'

/-- Positive finite-observation information implies full rank of its
actual probability derivative, including zero parameter dimension. -/
theorem partitionCoordinates_derivative_injective
    (f : X → Option (Fin d)) (hf : Measurable f) (t : E p)
    (hI : (M.partitionInformation f hf t).PosDef) :
    Function.Injective (fderiv ℝ (M.partitionCoordinates f hf) t) := by
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hI.isUnit
  intro x y hxy
  apply WithLp.ofLp_injective 2
  apply hi
  simp only [partitionInformation, finiteProbabilityInformation, ← Matrix.mulVec_mulVec,
    rectangularOperatorMatrix_mulVec, hxy]

/-- The efficient sampling trace of an actual finite observation. -/
def partitionTargetRisk {m : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (ψ : E p → E m) (W : E m →L[ℝ] E m) (t : E p) : ℝ :=
  Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix (fderiv ℝ ψ t) *
    (M.partitionInformation f hf t)⁻¹ * (rectangularOperatorMatrix (fderiv ℝ ψ t)).transpose)

/-- The efficient trace is continuous near a positive, nonsingular finite observation. -/
theorem partitionTargetRisk_continuousAt {m : ℕ}
    (f : X → Option (Fin d)) (hf : Measurable f) (θ : U)
    (hp : M.partitionCoordinates f hf θ.val ∈ openCategoricalSimplex d)
    (hI : (M.partitionInformation f hf θ.val).PosDef)
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U) (W : E m →L[ℝ] E m) :
    ContinuousAt (M.partitionTargetRisk f hf ψ W) θ.val := by
  have hJ : ContinuousAt (fun t => rectangularOperatorMatrix (fderiv ℝ ψ t)) θ.val :=
    rectangularOperatorMatrix_continuous.continuousAt.comp
      ((hψ.continuousOn_fderiv_of_isOpen M.open_domain le_rfl θ.val θ.property).continuousAt
        (M.open_domain.mem_nhds θ.property))
  have hi := (posDef_inverse_continuousAt hI).comp (M.partitionInformation_continuousAt f hf θ hp)
  have ht : Continuous (fun z : Matrix (Fin m) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      Matrix.trace (operatorMatrix m W * z.1 * z.2 * z.1.transpose)) := by fun_prop
  have hh := ht.continuousAt.comp (hJ.prodMk hi)
  apply hh.congr
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_def, partitionTargetRisk]

/-- A categorical chart agreeing with actual partition coordinates retains
exactly the same full-cell information matrix on its open neighborhood. -/
theorem partitionParameter_information_eq
    (f : X → Option (Fin d)) (hf : Measurable f)
    {V : Set (E p)} (hV : IsOpen V) (q : E p → CategoricalParameter d)
    (hq : ∀ t ∈ V, (q t).val = M.partitionCoordinates f hf t) {t : E p} (ht : t ∈ V) :
    finiteProbabilityInformation (categoricalWeight (q t).val)
      (categoricalBaselineMatrix d * rectangularOperatorMatrix
        (fderiv ℝ (fun u => (q u).val) t)) = M.partitionInformation f hf t := by
  have he : (fun u => (q u).val) =ᶠ[𝓝 t] M.partitionCoordinates f hf :=
    (show ∀ᶠ u in 𝓝 t, u ∈ V from hV.mem_nhds ht).mono (fun u hu => hq u hu)
  rw [he.fderiv_eq, hq t ht]
  rfl

/-- The sampling branch of `lem:compact-general-charts` at one anchor.
A positive finite partition is selected from actual Fisher approximation;
its C² categorical chart, nonsingularity and near-efficient trace persist
on an open neighborhood, including anchors on the boundary of K. -/
theorem exists_sampling_partition_chart [MeasurableSpace.CountablyGenerated X]
    (hC2 : ContDiffOn ℝ 2 M.densityMap U) {m : ℕ}
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U) (W : E m →L[ℝ] E m)
    {K : Set (E p)} (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (C : E p → ℝ) (hC : ContinuousWithinAt C K θ₀.val)
    (hCeq : C θ₀.val = Matrix.trace (operatorMatrix m W *
      rectangularOperatorMatrix (fderiv ℝ ψ θ₀.val) *
      (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
      (rectangularOperatorMatrix (fderiv ℝ ψ θ₀.val)).transpose))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (d : ℕ) (f : X → Option (Fin d)) (hf : Measurable f),
      (∀ a, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {a}) ≠ 0) ∧
      ∃ (V : Set (E p)) (q : E p → CategoricalParameter d),
        IsOpen V ∧ θ₀.val ∈ V ∧ V ⊆ U ∧
        ContDiffOn ℝ 2 (fun t => (q t).val) V ∧
        (∀ t ∈ V, (q t).val = M.partitionCoordinates f hf t) ∧
        (∀ t : U, t.val ∈ V → categoricalLaw (q t.val) =
          (μ.withDensity (fun x => M.density t.val x)).map f) ∧
        (∀ t ∈ V, (M.partitionInformation f hf t).PosDef) ∧
        (∀ t ∈ V, t ∈ K → M.partitionTargetRisk f hf ψ W t ≤ C t + ξ) := by
  obtain ⟨d, f, hf, hp, hpos, _, _, _, _, _, htrace⟩ :=
    exists_nonsingular_score_partitions (M.score θ₀) hI
  have hlim := htrace m (rectangularOperatorMatrix (fderiv ℝ ψ θ₀.val)) (operatorMatrix m W)
  rw [← hCeq] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually (eventually_lt_nhds
    (show C θ₀.val < C θ₀.val + ξ / 2 by linarith))).exists
  obtain ⟨V, q, hV, hθV, hVU, hq, hval, hlaw⟩ :=
    M.exists_partitionParameter_chart hC2 (f j) (hf j) θ₀ (hp j)
  have hq0 := M.partitionCoordinates_mem (f j) (hf j) θ₀ (hp j)
  have hi0 : (M.partitionInformation (f j) (hf j) θ₀.val).PosDef := by
    rw [M.partitionInformation_eq (f j) (hf j) θ₀ hq0]
    exact hpos j
  have hr0 : M.partitionTargetRisk (f j) (hf j) ψ W θ₀.val < C θ₀.val + ξ / 2 := by
    simpa only [partitionTargetRisk, M.partitionInformation_eq (f j) (hf j) θ₀ hq0] using hj
  have hc := M.partitionTargetRisk_continuousAt (f j) (hf j) θ₀ hq0 hi0 ψ hψ W
  have hnear : ∀ᶠ t in 𝓝[K] θ₀.val,
      M.partitionTargetRisk (f j) (hf j) ψ W t - C t < ξ :=
    (hc.continuousWithinAt.fun_sub hC) (eventually_lt_nhds (by linarith))
  have hbound : ∀ᶠ t in 𝓝 θ₀.val, t ∈ K →
      M.partitionTargetRisk (f j) (hf j) ψ W t ≤ C t + ξ := by
    filter_upwards [eventually_nhdsWithin_iff.mp hnear] with t ht htk
    linarith [ht htk]
  have hi := M.partitionInformation_eventually_posDef (f j) (hf j) θ₀ (hp j) (hpos j)
  obtain ⟨V', hsub, hV', hθV'⟩ := mem_nhds_iff.mp
    ((show ∀ᶠ t in 𝓝 θ₀.val, t ∈ V from hV.mem_nhds hθV).and (hi.and hbound))
  refine ⟨d j, f j, hf j, hp j, V', q, hV', hθV',
    (fun t ht => hVU (hsub ht).1), hq.mono (fun t ht => (hsub ht).1),
    (fun t ht => hval t (hsub ht).1), (fun t ht => hlaw t (hsub ht).1),
    (fun t ht => (hsub ht).2.1), (fun t ht => (hsub ht).2.2)⟩

/-- The sampling part of `lem:compact-general-charts` on a compact set.
One finite subcover carries actual positive-cell partitions, C² categorical
parameterizations, positive information, and the pointwise target trace
bound. The finite partitions may differ across charts. -/
theorem exists_sampling_partition_charts [MeasurableSpace.CountablyGenerated X]
    (hC2 : ContDiffOn ℝ 2 M.densityMap U) {m : ℕ}
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U) (W : E m →L[ℝ] E m)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K → PositiveDefinite (fisherInformation (M.score θ)))
    (C : E p → ℝ) (hC : ContinuousOn C K)
    (hCeq : ∀ θ : U, θ.val ∈ K → C θ.val = Matrix.trace (operatorMatrix m W *
      rectangularOperatorMatrix (fderiv ℝ ψ θ.val) *
      (operatorMatrix p (fisherInformation (M.score θ)))⁻¹ *
      (rectangularOperatorMatrix (fderiv ℝ ψ θ.val)).transpose))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (d : K → ℕ) (f : (a : K) → X → Option (Fin (d a)))
      (hf : ∀ a, Measurable (f a)) (V : K → Set (E p))
      (q : (a : K) → E p → CategoricalParameter (d a)) (s : Finset K),
      (∀ a, IsOpen (V a)) ∧ (∀ a, a.val ∈ V a) ∧ (∀ a, V a ⊆ U) ∧
      (∀ a, ContDiffOn ℝ 2 (fun t => (q a t).val) (V a)) ∧
      (∀ a t, t ∈ V a → (q a t).val = M.partitionCoordinates (f a) (hf a) t) ∧
      (∀ a (t : U), t.val ∈ V a → categoricalLaw (q a t.val) =
        (μ.withDensity (fun x => M.density t.val x)).map (f a)) ∧
      (∀ a t, t ∈ V a → (M.partitionInformation (f a) (hf a) t).PosDef) ∧
      (∀ a t, t ∈ V a → Function.Injective (fderiv ℝ (fun u => (q a u).val) t)) ∧
      (∀ a t, t ∈ V a → t ∈ K →
        M.partitionTargetRisk (f a) (hf a) ψ W t ≤ C t + ξ) ∧
      (∀ t ∈ K, ∃ a ∈ s, t ∈ V a) := by
  classical
  have hpoint (a : K) := M.exists_sampling_partition_chart hC2 ψ hψ W
    (⟨a.val, hKU a.property⟩ : U) (hI ⟨a.val, hKU a.property⟩ a.property)
    C (hC a.val a.property) (hCeq ⟨a.val, hKU a.property⟩ a.property) hξ
  choose d f hf hp V q hV hcenter hVU hsmooth hval hlaw hpos hrisk using hpoint
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV (fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, hcenter ⟨t, ht⟩⟩)
  have hinj (a : K) (t : E p) (ht : t ∈ V a) :
      Function.Injective (fderiv ℝ (fun u => (q a u).val) t) := by
    have he : (fun u => (q a u).val) =ᶠ[𝓝 t] M.partitionCoordinates (f a) (hf a) :=
      (show ∀ᶠ u in 𝓝 t, u ∈ V a from (hV a).mem_nhds ht).mono
        (fun u hu => hval a u hu)
    rw [he.fderiv_eq]
    exact M.partitionCoordinates_derivative_injective (f a) (hf a) t (hpos a t ht)
  refine ⟨d, f, hf, V, q, s, hV, hcenter, hVU, hsmooth, hval, hlaw, hpos, hinj, hrisk, ?_⟩
  intro t ht
  simpa only [mem_iUnion, exists_prop] using hs ht

end FormalDP.C1DensityScoreModel
