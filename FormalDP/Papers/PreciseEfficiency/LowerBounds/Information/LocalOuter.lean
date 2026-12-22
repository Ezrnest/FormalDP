import FormalDP.Papers.PreciseEfficiency.LowerBounds.Information.Average

/-!
# Papers / PreciseEfficiency / LowerBounds / Information / LocalOuter

The local outer information region in `rem:local-outer-bound` is the
closed convex envelope of all information regions in arbitrarily small
parameter balls. Local trace boundedness supplies compactness, matching,
and integrability of actual concentrated prior averages without continuity
of the region family. The singular inverse-loss limit is kept here; actual
DQM experiments and minimax assembly belong to `LowerBounds/LocalOuter`.
-/

noncomputable section
open Filter Set Metric
open scoped Topology NNReal ENNReal Matrix.Norms.Elementwise
namespace FormalDP

variable {p : ℕ}

/-! The parameter space is kept abstract so that the definition also applies
to a relatively open model domain, as in the manuscript. -/

/--
The local outer information region from rem:local-outer-bound.

The positive-radius subtype is used only to express the quantifier
∀ η > 0; the closed ball itself retains the manuscript's closed-ball
quantifier.  The region family R may be non-closed and non-convex.
-/
def localOuterInformationRegion {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) : Set (E p →L[ℝ] E p) :=
  ⋂ η : {r : ℝ // 0 < r},
    closure (convexHull ℝ (⋃ θ ∈ Metric.closedBall θ₀ η.1, R θ))

theorem localOuterInformationRegion_isClosed {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) :
    IsClosed (localOuterInformationRegion R θ₀) := by
  exact isClosed_iInter (fun η => isClosed_closure)

theorem localOuterInformationRegion_convex {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) :
    Convex ℝ (localOuterInformationRegion R θ₀) := by
  exact convex_iInter (fun η => (Convex.closure (convex_convexHull ℝ _)))

/-! A finite-dimensional trace bound controls the operator norm.  The
matrix norm used by `operatorMatrix` is the entrywise supremum norm, so the
constant below is the norm of the inverse coordinate map.  Keeping this
constant explicit avoids identifying the two norms and is enough for the
compactness input in the local outer argument. -/

lemma matrix_abs_entry_le_trace_of_posSemidef
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) {i j : n} :
    |M i j| ≤ M.trace := by
  have hi : 0 ≤ M i i := hM.diag_nonneg
  have hj : 0 ≤ M j j := hM.diag_nonneg
  have htr_i : M i i ≤ M.trace := by
    rw [Matrix.trace]
    exact Finset.single_le_sum (f := fun k => M k k)
      (fun k _ => hM.diag_nonneg) (Finset.mem_univ i)
  have htr_j : M j j ≤ M.trace := by
    rw [Matrix.trace]
    exact Finset.single_le_sum (f := fun k => M k k)
      (fun k _ => hM.diag_nonneg) (Finset.mem_univ j)
  by_cases hij : i = j
  · subst j
    rw [abs_of_nonneg hi]
    exact htr_i
  · have hplus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
    have hminus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
    simp [Matrix.mulVec] at hplus hminus
    have hsym : M j i = M i j := by
      simpa using congrFun (congrFun hM.isHermitian.eq i) j
    rw [hsym] at hplus hminus
    rw [abs_le]
    constructor <;> nlinarith

lemma matrix_norm_le_trace_of_posSemidef
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    ‖M‖ ≤ M.trace := by
  rw [Matrix.norm_le_iff hM.trace_nonneg]
  intro i j
  simpa only [Real.norm_eq_abs] using
    matrix_abs_entry_le_trace_of_posSemidef hM (i := i) (j := j)

lemma finite_dimensional_operator_norm_le_trace
    (J : E p →L[ℝ] E p) (hJ : PositiveSemidefinite J) :
    ‖J‖ ≤ (operatorMatrix p).symm.toContinuousLinearMap.opNorm *
      Matrix.trace (operatorMatrix p J) := by
  have hM : (operatorMatrix p J).PosSemidef :=
    (operatorMatrix_posSemidef_iff J).mpr hJ
  have hnorm : ‖operatorMatrix p J‖ ≤ Matrix.trace (operatorMatrix p J) :=
    matrix_norm_le_trace_of_posSemidef hM
  calc
    ‖J‖ = ‖(operatorMatrix p).symm (operatorMatrix p J)‖ := by
      rw [(operatorMatrix p).symm_apply_apply J]
    _ ≤ (operatorMatrix p).symm.toContinuousLinearMap.opNorm *
        ‖operatorMatrix p J‖ :=
      (operatorMatrix p).symm.toContinuousLinearMap.le_opNorm _
    _ ≤ (operatorMatrix p).symm.toContinuousLinearMap.opNorm *
        Matrix.trace (operatorMatrix p J) :=
      mul_le_mul_of_nonneg_left hnorm
        (ContinuousLinearMap.opNorm_nonneg _)

/-- Every local outer point lies in a common operator-norm ball when the
region family has a common bound on one positive parameter ball. -/
theorem localOuterInformationRegion_subset_closedBall_of_local_norm_bound
    {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) {r C : ℝ} (hr : 0 < r)
    (hbound : ∀ θ, dist θ θ₀ ≤ r →
      ∀ J ∈ R θ, ‖J‖ ≤ C) :
    localOuterInformationRegion R θ₀ ⊆ Metric.closedBall 0 C := by
  intro J hJ
  have hJr : J ∈ closure (convexHull ℝ
      (⋃ θ ∈ Metric.closedBall θ₀ r, R θ)) :=
    (Set.mem_iInter.mp hJ) ⟨r, hr⟩
  have hsubset : (⋃ θ ∈ Metric.closedBall θ₀ r, R θ) ⊆
      Metric.closedBall (0 : E p →L[ℝ] E p) C := by
    intro K hK
    obtain ⟨θ, hK⟩ := Set.mem_iUnion.mp hK
    obtain ⟨hθ, hK⟩ := Set.mem_iUnion.mp hK
    rw [mem_closedBall_zero_iff]
    exact hbound θ (Metric.mem_closedBall.mp hθ) K hK
  have hconv : convexHull ℝ
      (⋃ θ ∈ Metric.closedBall θ₀ r, R θ) ⊆
      Metric.closedBall (0 : E p →L[ℝ] E p) C :=
    convexHull_min hsubset (convex_closedBall 0 C)
  exact closure_minimal hconv Metric.isClosed_closedBall hJr

/-- Compactness of the local outer region under the explicit local operator
norm bound used by the conditional risk theorem. -/
theorem localOuterInformationRegion_isCompact_of_local_norm_bound
    {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) {r C : ℝ} (hr : 0 < r)
    (hbound : ∀ θ, dist θ θ₀ ≤ r →
      ∀ J ∈ R θ, ‖J‖ ≤ C) :
    IsCompact (localOuterInformationRegion R θ₀) := by
  refine (Metric.isCompact_iff_isClosed_bounded).2 ⟨
    localOuterInformationRegion_isClosed R θ₀, ?_⟩
  have hsub : localOuterInformationRegion R θ₀ ⊆
      Metric.closedBall (0 : E p →L[ℝ] E p) C :=
    localOuterInformationRegion_subset_closedBall_of_local_norm_bound
      (p := p) R θ₀ hr hbound
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨C, fun J hJ => ?_⟩
  exact mem_closedBall_zero_iff.mp (hsub hJ)

/-! This explicit finite-dimensional bridge turns the manuscript's local
trace envelope into the operator-norm bound used by the compact local-outer
region.  The PSD and nonnegative trace hypotheses stay visible because a
trace bound alone does not control an arbitrary nonsymmetric operator. -/

theorem localOuterInformationRegion_subset_closedBall_of_local_trace_bound
    {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) {r Γ : ℝ} (hr : 0 < r)
    (hPSD : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ,
      PositiveSemidefinite J)
    (htrace : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ,
      Matrix.trace (operatorMatrix p J) ≤ Γ) :
    localOuterInformationRegion R θ₀ ⊆ Metric.closedBall 0
      ((operatorMatrix p).symm.toContinuousLinearMap.opNorm * Γ) := by
  apply localOuterInformationRegion_subset_closedBall_of_local_norm_bound
    (p := p) R θ₀ hr
  intro θ hθ J hJ
  have hJnorm := finite_dimensional_operator_norm_le_trace J (hPSD θ hθ J hJ)
  exact hJnorm.trans (mul_le_mul_of_nonneg_left (htrace θ hθ J hJ)
    (ContinuousLinearMap.opNorm_nonneg _))

/-- A local trace envelope directly supplies the compactness required by the
local-outer risk limit.  The finite-dimensional PSD hypotheses remain
explicit; no trace bound is converted for nonsymmetric or infinite-dimensional
operators. -/
theorem localOuterInformationRegion_isCompact_of_local_trace_bound
    {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) {r Γ : ℝ} (hr : 0 < r)
    (hPSD : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ,
      PositiveSemidefinite J)
    (htrace : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ,
      Matrix.trace (operatorMatrix p J) ≤ Γ) :
    IsCompact (localOuterInformationRegion R θ₀) := by
  apply localOuterInformationRegion_isCompact_of_local_norm_bound
    (p := p) R θ₀ hr
  intro θ hθ J hJ
  have hJnorm := finite_dimensional_operator_norm_le_trace J (hPSD θ hθ J hJ)
  exact hJnorm.trans (mul_le_mul_of_nonneg_left (htrace θ hθ J hJ)
    (ContinuousLinearMap.opNorm_nonneg _))

/-! Positive semidefiniteness is preserved by the closure and convex-hull
operations in the definition of the local outer region.  The radius used
below is explicit: a local PSD hypothesis on one closed parameter ball is
enough because the region is an intersection over all positive radii. -/

theorem localOuterInformationRegion_positiveSemidefinite_of_local
    {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) {r : ℝ} (hr : 0 < r)
    (hPSD : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ,
      PositiveSemidefinite J) :
    ∀ J ∈ localOuterInformationRegion R θ₀, PositiveSemidefinite J := by
  have hconv : Convex ℝ
      {J : E p →L[ℝ] E p | PositiveSemidefinite J} := by
    intro A hA B hB a b ha hb hab
    rcases hA with ⟨hAadj, hAq⟩
    rcases hB with ⟨hBadj, hBq⟩
    constructor
    · simp only [map_add, map_smul, hAadj, hBadj]
    · intro h
      simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]
      exact add_nonneg (mul_nonneg ha (hAq h)) (mul_nonneg hb (hBq h))
  have hclosed : IsClosed
      {J : E p →L[ℝ] E p | PositiveSemidefinite J} :=
    positiveSemidefinite_isClosed
  intro J hJ
  have hJr : J ∈ closure (convexHull ℝ
      (⋃ θ ∈ Metric.closedBall θ₀ r, R θ)) :=
    (Set.mem_iInter.mp hJ) ⟨r, hr⟩
  have hbase : (⋃ θ ∈ Metric.closedBall θ₀ r, R θ) ⊆
      {J : E p →L[ℝ] E p | PositiveSemidefinite J} := by
    intro K hK
    obtain ⟨θ, hK⟩ := Set.mem_iUnion.mp hK
    obtain ⟨hθ, hK⟩ := Set.mem_iUnion.mp hK
    exact hPSD θ (Metric.mem_closedBall.mp hθ) K hK
  exact closure_minimal (convexHull_min hbase hconv) hclosed hJr

theorem localOuterInformationRegion_matrix_posSemidefinite_of_local
    {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) {r : ℝ} (hr : 0 < r)
    (hPSD : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ,
      PositiveSemidefinite J) :
    ∀ J ∈ localOuterInformationRegion R θ₀,
      (operatorMatrix p J).PosSemidef := by
  intro J hJ
  exact (operatorMatrix_posSemidef_iff J).mpr
    (localOuterInformationRegion_positiveSemidefinite_of_local
      (p := p) R θ₀ hr hPSD J hJ)

/-- The center region is contained in its local closed convex outer region. -/
theorem subset_localOuterInformationRegion {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) :
    R θ₀ ⊆ localOuterInformationRegion R θ₀ := by
  intro J hJ
  apply Set.mem_iInter.mpr
  intro η
  apply subset_closure
  apply subset_convexHull
  exact Set.mem_iUnion.mpr ⟨θ₀, Set.mem_iUnion.mpr
    ⟨by simpa using η.property.le, hJ⟩⟩

/-- A locally bounded family approaches its closed convex outer region.
No continuity or semicontinuity of the original region family is assumed. -/
theorem localOuterInformationRegion_matching_of_local_norm_bound
    {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) {r C : ℝ} (hr : 0 < r)
    (hbound : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ, ‖J‖ ≤ C) :
    ∀ ε > 0, ∃ δ > 0, ∀ θ, dist θ θ₀ ≤ δ → ∀ J ∈ R θ,
      ∃ K ∈ localOuterInformationRegion R θ₀, hilbertSchmidtNorm (J-K) < ε := by
  classical
  intro ε hε
  by_contra! hbad
  have hex (n : ℕ) := hbad (min r (((n : ℝ)+1)⁻¹))
    (lt_min hr (by positivity))
  choose θ hθ J hJ hfar using hex
  have hbounded (n : ℕ) : J n ∈ Metric.closedBall (0 : E p →L[ℝ] E p) C := by
    rw [mem_closedBall_zero_iff]
    exact hbound (θ n) ((hθ n).trans (min_le_left _ _)) (J n) (hJ n)
  obtain ⟨K, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E p →L[ℝ] E p) C).tendsto_subseq hbounded
  have hsmall : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hK : K ∈ localOuterInformationRegion R θ₀ := by
    apply Set.mem_iInter.mpr
    intro η
    apply isClosed_closure.mem_of_tendsto hlim
    filter_upwards [(hsmall.comp hφ.tendsto_atTop).eventually (gt_mem_nhds η.property)] with n hn
    apply subset_closure
    apply subset_convexHull
    apply Set.mem_iUnion.mpr
    refine ⟨θ (φ n), Set.mem_iUnion.mpr ⟨?_, hJ (φ n)⟩⟩
    exact ((hθ (φ n)).trans (min_le_right _ _)).trans hn.le
  have hzero : Tendsto (fun n => hilbertSchmidtNorm (J (φ n)-K)) atTop (𝓝 0) := by
    simpa only [sub_self, hilbertSchmidtNorm_zero, Function.comp_def] using
      continuous_hilbertSchmidtNorm.continuousAt.tendsto.comp (hlim.sub_const K)
  obtain ⟨n, hn⟩ := (hzero.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hfar (φ n) K hK)) hn

/-- The original local trace envelope supplies the required matching, including
singular information and zero trace, without a Fisher continuity condition. -/
theorem localOuterInformationRegion_matching_of_local_trace_bound
    {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) {r Γ : ℝ} (hr : 0 < r)
    (hPSD : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ, PositiveSemidefinite J)
    (htrace : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ,
      Matrix.trace (operatorMatrix p J) ≤ Γ) :
    ∀ ε > 0, ∃ δ > 0, ∀ θ, dist θ θ₀ ≤ δ → ∀ J ∈ R θ,
      ∃ K ∈ localOuterInformationRegion R θ₀, hilbertSchmidtNorm (J-K) < ε := by
  apply localOuterInformationRegion_matching_of_local_norm_bound R θ₀ hr
    (C := (operatorMatrix p).symm.toContinuousLinearMap.opNorm * Γ)
  intro θ hθ J hJ
  exact (finite_dimensional_operator_norm_le_trace J (hPSD θ hθ J hJ)).trans
    (mul_le_mul_of_nonneg_left (htrace θ hθ J hJ) (ContinuousLinearMap.opNorm_nonneg _))

/-- Actual prior averages approach the local outer region under a local trace
bound and concentration of the prior. Integrability is derived internally. -/
theorem localOuter_averageInformation_eventually_matching
    {T : Type*} [MeasurableSpace T] [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) {r Γ : ℝ} (hr : 0 < r)
    (hPSD : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ, PositiveSemidefinite J)
    (htrace : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ,
      Matrix.trace (operatorMatrix p J) ≤ Γ)
    (π : ℕ → MeasureTheory.Measure T) [∀ n, MeasureTheory.IsProbabilityMeasure (π n)]
    (hlocal : ∀ δ > 0, ∀ᶠ n in atTop, ∀ᵐ θ ∂π n, dist θ θ₀ ≤ δ)
    (J : ℕ → T → E p →L[ℝ] E p)
    (hJ : ∀ n, MeasureTheory.AEStronglyMeasurable (J n) (π n))
    (hregion : ∀ᶠ n in atTop, ∀ᵐ θ ∂π n, J n θ ∈ R θ) :
    ∀ ε > 0, ∀ᶠ n in atTop, MeasureTheory.Integrable (J n) (π n) ∧
      ∃ K ∈ localOuterInformationRegion R θ₀,
        hilbertSchmidtNorm ((∫ θ, J n θ ∂π n)-K) ≤ ε := by
  have hc := localOuterInformationRegion_isCompact_of_local_trace_bound R θ₀ hr hPSD htrace
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := localOuterInformationRegion_matching_of_local_trace_bound
    R θ₀ hr hPSD htrace ε hε
  filter_upwards [hlocal δ hδ, hregion] with n hn hnr
  have hm : ∀ᵐ θ ∂π n, ∃ K ∈ localOuterInformationRegion R θ₀,
      hilbertSchmidtNorm (J n θ-K) ≤ ε := by
    filter_upwards [hn, hnr] with θ hθ hrθ
    obtain ⟨K, hK, he⟩ := hd θ hθ (J n θ) hrθ
    exact ⟨K, hK, he.le⟩
  have hi := integrable_of_hilbertSchmidt_matching hc (hJ n) hm
  exact ⟨hi, integral_hilbertSchmidt_matching hc
    (localOuterInformationRegion_convex R θ₀) hi hm⟩

/-- The conditional efficiency constant associated with a local outer region.
It is the manuscript's one-half times the extended inverse-loss infimum. -/
def localOuterInformationConstant (W : Matrix (Fin p) (Fin p) ℝ)
    (S : Set (E p →L[ℝ] E p)) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ *
    (⨅ K : S, extendedInverseLoss W (operatorMatrix p K.1))

/-- Conditional local-outer risk lower bound.

This is the exact risk consequence of the existing compact-region singular
limit.  The information sequence need only approach the closed convex outer
region in Hilbert--Schmidt distance.  In particular, this theorem does not
claim that local Gamma boundedness alone supplies the required compactness,
nor does it provide the missing actual-model Bayes/minimax adapter. -/
theorem informationRegion_constant_le_risk_liminf
    (W : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosSemidef)
    (S : Set (E p →L[ℝ] E p)) (hS : IsCompact S)
    (hPSD : ∀ K ∈ S, (operatorMatrix p K).PosSemidef)
    (J : ℕ → E p →L[ℝ] E p)
    (hmatch : ∀ ε > 0, ∀ᶠ n in atTop, ∃ K ∈ S,
      hilbertSchmidtNorm (J n - K) ≤ ε)
    (B : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (hB : Tendsto B atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop,
      (operatorMatrix p (J n) + B n).PosDef)
    (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 (1 / 2 : ℝ)))
    (hcn : ∀ᶠ n in atTop, 0 ≤ c n)
    (risk : ℕ → ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop,
      ENNReal.ofReal (c n * finiteInverseLoss W
        (operatorMatrix p (J n) + B n)) ≤ risk n) :
    localOuterInformationConstant W S ≤ liminf risk atTop := by
  unfold localOuterInformationConstant
  have h := localInverseRisk_liminf W hW S hS hPSD J hmatch B hB hpos c
    (by norm_num) hc hcn risk hbound
  rw [show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num] at h
  exact h

/-- The same conditional bound with the manuscript's local outer region
written explicitly.  The compactness and PSD hypotheses are kept visible:
they are the obligations that a concrete model must discharge. -/
theorem localOuterInformationConstant_le_risk_liminf
    {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T)
    (W : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosSemidef)
    (hS : IsCompact (localOuterInformationRegion R θ₀))
    (hPSD : ∀ K ∈ localOuterInformationRegion R θ₀,
      (operatorMatrix p K).PosSemidef)
    (J : ℕ → E p →L[ℝ] E p)
    (hmatch : ∀ ε > 0, ∀ᶠ n in atTop, ∃ K ∈ localOuterInformationRegion R θ₀,
      hilbertSchmidtNorm (J n - K) ≤ ε)
    (B : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (hB : Tendsto B atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop,
      (operatorMatrix p (J n) + B n).PosDef)
    (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 (1 / 2 : ℝ)))
    (hcn : ∀ᶠ n in atTop, 0 ≤ c n)
    (risk : ℕ → ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop,
      ENNReal.ofReal (c n * finiteInverseLoss W
        (operatorMatrix p (J n) + B n)) ≤ risk n) :
    localOuterInformationConstant W (localOuterInformationRegion R θ₀) ≤
      liminf risk atTop := by
  exact informationRegion_constant_le_risk_liminf W hW
    (localOuterInformationRegion R θ₀) hS hPSD J hmatch B hB hpos c hc hcn risk hbound

/-- A directly usable local trace/PSD adapter for the conditional risk bound.

The local hypotheses are imposed only on one explicit positive-radius ball.
They produce both compactness and the PSD condition on the closed convex outer
region; the matching, positive-definite regularization, scaling, and risk
inequalities remain explicit hypotheses of the call. -/
theorem localOuterInformationConstant_le_risk_liminf_of_local_trace_bound
    {T : Type*} [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) {r Γ : ℝ} (hr : 0 < r)
    (hPSD : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ,
      PositiveSemidefinite J)
    (htrace : ∀ θ, dist θ θ₀ ≤ r → ∀ J ∈ R θ,
      Matrix.trace (operatorMatrix p J) ≤ Γ)
    (W : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosSemidef)
    (J : ℕ → E p →L[ℝ] E p)
    (hmatch : ∀ ε > 0, ∀ᶠ n in atTop, ∃ K ∈ localOuterInformationRegion R θ₀,
      hilbertSchmidtNorm (J n - K) ≤ ε)
    (B : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (hB : Tendsto B atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop,
      (operatorMatrix p (J n) + B n).PosDef)
    (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 (1 / 2 : ℝ)))
    (hcn : ∀ᶠ n in atTop, 0 ≤ c n)
    (risk : ℕ → ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop,
      ENNReal.ofReal (c n * finiteInverseLoss W
        (operatorMatrix p (J n) + B n)) ≤ risk n) :
    localOuterInformationConstant W (localOuterInformationRegion R θ₀) ≤
      liminf risk atTop := by
  exact localOuterInformationConstant_le_risk_liminf R θ₀ W hW
    (localOuterInformationRegion_isCompact_of_local_trace_bound
      (p := p) R θ₀ hr hPSD htrace)
    (localOuterInformationRegion_matrix_posSemidefinite_of_local
      (p := p) R θ₀ hr hPSD)
    J hmatch B hB hpos c hc hcn risk hbound

end FormalDP
