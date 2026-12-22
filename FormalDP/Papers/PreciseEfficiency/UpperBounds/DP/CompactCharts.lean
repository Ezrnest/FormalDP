import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactCountState
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountChannelReleaseRiskUniform
import FormalDP.PrivateStatistics.DPExpandingWindowCountRisk

/-!
# Finite near-optimal count charts

Projected risk continuity and uniform finite-sample risk transfer for
`lem:compact-finite-charts`.
The projection is the same for every input of a chart. All risk comparisons
refer to the actual postprocessed profile kernel.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction
open scoped Topology ENNReal RealInnerProductSpace
namespace FormalDP

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {κ : ℝ} {m : ℕ}

/-- The common output projection used by the finite chart construction. -/
def dpCompactProjectedKernel (L : ProfileKernel κ X (E m))
    (W : E m →L[ℝ] E m) (ρ : ℝ) : ProfileKernel κ X (E m) :=
  L.postprocess (weightedRadialClip W 0 ρ) (weightedRadialClip_measurable W 0 ρ)

/-- The real projected risk; the next identity identifies it with the
extended quadratic risk of the actual projected kernel. -/
def dpCompactProjectedRisk (L : ProfileKernel κ X (E m))
    (W : E m →L[ℝ] E m) (ρ : ℝ) (P : ProbabilityMeasure X) (θ : E m) : ℝ :=
  ∫ z, ⟪weightedRadialClip W 0 ρ z - θ,
    W (weightedRadialClip W 0 ρ z - θ)⟫ ∂((P : Measure X).bind L.kernel)

theorem dpCompactProjectedLoss_norm_le
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {ρ : ℝ} (hρ : 0 < ρ) (θ : E m) (hθ : weightedNorm W (θ - 0) ≤ ρ) :
    ‖countChannelReleaseUniform_projectedLossBCF W hW 0 hρ θ hθ‖ ≤ 4 * ρ ^ 2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro z
  obtain ⟨hz0, hz⟩ := countChannelReleaseUniform_projectedLoss_nonneg_le W hW 0 θ hρ.le hθ z
  simpa only [countChannelReleaseUniform_projectedLossBCF_apply, Real.norm_eq_abs,
    abs_of_nonneg hz0] using hz

omit [BorelSpace X] in
theorem dpCompactProjectedRisk_nonneg
    (L : ProfileKernel κ X (E m)) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) (ρ : ℝ) (P : ProbabilityMeasure X) (θ : E m) :
    0 ≤ dpCompactProjectedRisk L W ρ P θ :=
  integral_nonneg (fun _ => hW.2 _)

omit [BorelSpace X] in
/-- There is no `toReal` loss of infinite risk: projection makes the actual
risk finite, and its extended value is exactly the real integral. -/
theorem dpCompactProjectedRisk_ofReal
    (L : ProfileKernel κ X (E m)) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 < ρ)
    (P : ProbabilityMeasure X) (θ : E m) (hθ : weightedNorm W (θ - 0) ≤ ρ) :
    ENNReal.ofReal (dpCompactProjectedRisk L W ρ P θ) =
      profileRisk (dpCompactProjectedKernel L W ρ) P (quadraticLoss W θ) := by
  let F := countChannelReleaseUniform_projectedLossBCF W hW 0 hρ θ hθ
  have hi : Integrable (F : E m → ℝ) ((P : Measure X).bind L.kernel) := F.integrable _
  rw [show dpCompactProjectedRisk L W ρ P θ =
    ∫ z, F z ∂((P : Measure X).bind L.kernel) from rfl,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun z => hW.2 _))]
  rw [profileRisk]
  simp_rw [dpCompactProjectedKernel, ProfileKernel.postprocess_kernel,
    lintegral_map (measurable_quadraticLoss W θ) (weightedRadialClip_measurable W 0 ρ)]
  rw [Measure.lintegral_bind L.kernel.aemeasurable
    (F.continuous.measurable.ennreal_ofReal.aemeasurable)]
  rfl

omit [BorelSpace X] in
theorem dpCompactProjectedRisk_le_original
    (L : ProfileKernel κ X (E m)) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 < ρ)
    (P : ProbabilityMeasure X) (θ : E m) (hθ : weightedNorm W (θ - 0) ≤ ρ) :
    ENNReal.ofReal (dpCompactProjectedRisk L W ρ P θ) ≤
      profileRisk L P (quadraticLoss W θ) := by
  rw [dpCompactProjectedRisk_ofReal L W hW hρ P θ hθ, profileRisk, profileRisk]
  apply lintegral_mono
  intro x
  simp only [dpCompactProjectedKernel, ProfileKernel.postprocess_kernel]
  rw [lintegral_map (measurable_quadraticLoss W θ) (weightedRadialClip_measurable W 0 ρ)]
  exact lintegral_mono (quadraticLoss_weightedRadialClip_le W hW 0 ρ hρ.le θ hθ)

omit [BorelSpace X] in
/-- Target perturbations are controlled independently of the input law and
of the chosen profile kernel. -/
theorem dpCompactProjectedRisk_target_sub_le
    (L : ProfileKernel κ X (E m)) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 < ρ)
    (P : ProbabilityMeasure X) (θ η : E m)
    (hθ : weightedNorm W (θ - 0) ≤ ρ) (hη : weightedNorm W (η - 0) ≤ ρ) :
    |dpCompactProjectedRisk L W ρ P θ - dpCompactProjectedRisk L W ρ P η| ≤
      weightedNorm W (θ - η) * (4 * ρ + weightedNorm W (θ - η)) := by
  let F := countChannelReleaseUniform_projectedLossBCF W hW 0 hρ θ hθ
  let G := countChannelReleaseUniform_projectedLossBCF W hW 0 hρ η hη
  change |(∫ z, F z ∂((P : Measure X).bind L.kernel)) -
    ∫ z, G z ∂((P : Measure X).bind L.kernel)| ≤ _
  rw [← integral_sub (F.integrable _) (G.integrable _), ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const
    (μ := (P : Measure X).bind L.kernel) (f := fun z => F z - G z)
    (C := weightedNorm W (θ - η) * (4 * ρ + weightedNorm W (θ - η)))
    (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, F, G, countChannelReleaseUniform_projectedLossBCF_apply]
        using abs_projectedInner_sub_le W hW 0 hρ.le θ η z hθ hη)
  simpa using hb

/-- The projected-risk continuity argument is local in the input law and
target; the common target ball is retained. -/
theorem dpCompactProjectedRisk_continuousAt
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {κ : ℝ} {m : ℕ} {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    (L : ProfileKernel κ X (E m)) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {ρ : ℝ} (hρ : 0 < ρ) (P : α → ProbabilityMeasure X)
    (θ : α → E m) (x : α) (hP : ContinuousAt P x) (hθ : ContinuousAt θ x)
    (hball : ∀ a, weightedNorm W (θ a - 0) ≤ ρ) :
    ContinuousAt (fun a => dpCompactProjectedRisk L W ρ (P a) (θ a)) x := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro a hx
  let F := countChannelReleaseUniform_projectedLossBCF W hW 0 hρ (θ x) (hball x)
  have hout := profileKernelOutputProbabilityMeasure_tendsto L hκ hκ1
    (fun n => P (a n)) (P x) (hP.tendsto.comp hx)
  have hfixed := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hout F
  change Tendsto (fun n => dpCompactProjectedRisk L W ρ (P (a n)) (θ x)) atTop
    (𝓝 (dpCompactProjectedRisk L W ρ (P x) (θ x))) at hfixed
  have hnorm : Tendsto (fun n => weightedNorm W (θ (a n) - θ x)) atTop (𝓝 0) := by
    have hz : weightedNorm W (0 : E m) = 0 := by simp [weightedNorm]
    simpa only [Function.comp_def, sub_self, hz] using (weightedNorm_continuous W).continuousAt.tendsto.comp
      ((hθ.tendsto.comp hx).sub_const (θ x))
  have hzero : Tendsto (fun n => dpCompactProjectedRisk L W ρ (P (a n)) (θ (a n)) -
      dpCompactProjectedRisk L W ρ (P (a n)) (θ x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro n
      exact dpCompactProjectedRisk_target_sub_le L W hW hρ (P (a n))
        (θ (a n)) (θ x) (hball (a n)) (hball x)
    · simpa using hnorm.mul (tendsto_const_nhds.add hnorm)
  have hi := hzero.add hfixed
  simpa only [Function.comp_def, zero_add, sub_add_cancel] using hi

/-- Joint continuity of projected risk in a weakly continuous input law and
a continuously moving target. Only a common projection ball is needed. -/
theorem dpCompactProjectedRisk_continuous
    {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    (L : ProfileKernel κ X (E m)) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {ρ : ℝ} (hρ : 0 < ρ) (P : α → ProbabilityMeasure X) (hP : Continuous P)
    (θ : α → E m) (hθ : Continuous θ)
    (hball : ∀ a, weightedNorm W (θ a - 0) ≤ ρ) :
    Continuous (fun a => dpCompactProjectedRisk L W ρ (P a) (θ a)) := by
  exact continuous_iff_continuousAt.mpr (fun x => dpCompactProjectedRisk_continuousAt
    L hκ hκ1 W hW hρ P θ x hP.continuousAt hθ.continuousAt hball)

/-- Uniform projected-risk transfer, including kernels and targets selected
as functions of the parameter and sample size. The two sides always apply
the same selected kernel and target. -/
theorem dpCompactProjectedRisk_tendstoUniformlyOn
    {α : Type*} {S : Set α} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (L : ℕ → α → ProfileKernel κ X (E m))
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 < ρ)
    (P Q : ℕ → α → ProbabilityMeasure X) (θ : ℕ → α → E m)
    (hball : ∀ n a, weightedNorm W (θ n a - 0) ≤ ρ)
    (hPQ : TendstoUniformlyOn (fun n a => boundedLipschitzDist (P n a) (Q n a))
      (fun _ => 0) atTop S) :
    TendstoUniformlyOn (fun n a =>
      dpCompactProjectedRisk (L n a) W ρ (P n a) (θ n a) -
        dpCompactProjectedRisk (L n a) W ρ (Q n a) (θ n a))
      (fun _ => 0) atTop S := by
  exact profileKernel_integral_sub_tendstoUniformlyOn hκ hκ1 L P Q
    (fun n a => countChannelReleaseUniform_projectedLossBCF W hW 0 hρ (θ n a) (hball n a))
    (by positivity) (fun n a _ => dpCompactProjectedLoss_norm_le W hW hρ (θ n a) (hball n a)) hPQ

omit [BorelSpace X] in
/-- A chart is an actual postprocessed kernel supported in the common ball,
at every input, not just under a Gaussian input law. -/
theorem dpCompactProjectedKernel_ae_ball
    (L : ProfileKernel κ X (E m)) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) :
    ∀ᵐ z ∂(dpCompactProjectedKernel L W ρ).kernel x, weightedNorm W (z - 0) ≤ ρ := by
  rw [dpCompactProjectedKernel, ProfileKernel.postprocess_kernel]
  apply (ae_map_iff (weightedRadialClip_measurable W 0 ρ).aemeasurable ?_).mpr
  · exact Eventually.of_forall (weightedRadialClip_radius W hW 0 ρ hρ)
  · exact (measurableSet_le ((weightedNorm_continuous W).measurable.comp
      (measurable_id.sub_const 0)) measurable_const)

set_option maxHeartbeats 1000000 in
/-- Finite near-optimal charts for a compact continuously varying family of
experiments and targets. The hypothesis is a minimax value bound, not a
supplied near-optimal kernel or risk certificate. The count-model wrapper
below supplies the input continuity and common target ball. -/
theorem exists_dpCompact_projected_charts
    {T H : Type*} [TopologicalSpace T] [FirstCountableTopology T] [CompactSpace T]
    [TopologicalSpace H] [FirstCountableTopology H] [CompactSpace H]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : T → H → ProbabilityMeasure X) (hP : Continuous (Function.uncurry P))
    (θ : T → H → E m) (hθ : Continuous (Function.uncurry θ))
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ t h, weightedNorm W (θ t h - 0) ≤ ρ)
    (C : T → ℝ) (hC : Continuous C) (hC0 : ∀ t, 0 ≤ C t)
    (hvalue : ∀ t, dpExpandingWindowValue κ (P t)
      (fun h => quadraticLoss W (θ t h)) univ ≤ ENNReal.ofReal (C t))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (s : Finset T) (V : T → Set T) (L : T → ProfileKernel κ X (E m)),
      (∀ t, IsOpen (V t)) ∧ (∀ t, t ∈ V t) ∧
      (∀ t, ∃ j ∈ s, t ∈ V j) ∧
      (∀ j t, t ∈ V j → ∀ h,
        dpCompactProjectedRisk (L j) W ρ (P t h) (θ t h) ≤ C t + ξ) := by
  classical
  have hnear (t : T) : ∃ L : ProfileKernel κ X (E m),
      ∀ h, dpCompactProjectedRisk L W ρ (P t h) (θ t h) < C t + ξ / 2 := by
    have hlt : dpExpandingWindowValue κ (P t) (fun h => quadraticLoss W (θ t h)) univ <
        ENNReal.ofReal (C t + ξ / 2) :=
      (hvalue t).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hC0 t])).mpr (by linarith))
    obtain ⟨L, hL⟩ := dpExpandingWindow_exists_risk_lt hlt
    refine ⟨L, fun h => ?_⟩
    have hp := dpExpandingWindowPointRisk_le_risk (κ := κ) (K := L)
      (input := P t) (loss := fun h => quadraticLoss W (θ t h)) (H := univ) (mem_univ h)
    rw [dpExpandingWindowPointRisk, ← profileRisk_eq_bind L (P t h)
      (quadraticLoss W (θ t h)) (measurable_quadraticLoss W (θ t h))] at hp
    have hb := (dpCompactProjectedRisk_le_original L W hW hρ (P t h) (θ t h) (hball t h)).trans hp
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hC0 t])).mp (hb.trans_lt hL)
  choose L hL using hnear
  have hlocal (j : T) : ∃ V : Set T, IsOpen V ∧ j ∈ V ∧
      ∀ t ∈ V, ∀ h, dpCompactProjectedRisk (L j) W ρ (P t h) (θ t h) < C t + ξ := by
    have hr := dpCompactProjectedRisk_continuous (L j) hκ hκ1 W hW hρ
      (Function.uncurry P) hP (Function.uncurry θ) hθ (fun a => hball a.1 a.2)
    have hopen : IsOpen {a : T × H |
        dpCompactProjectedRisk (L j) W ρ (P a.1 a.2) (θ a.1 a.2) < C a.1 + ξ} :=
      isOpen_lt hr ((hC.comp continuous_fst).add continuous_const)
    have hpoint : ∀ h ∈ (univ : Set H), ∀ᶠ a : T × H in 𝓝 (j, h),
        dpCompactProjectedRisk (L j) W ρ (P a.1 a.2) (θ a.1 a.2) < C a.1 + ξ := by
      intro h _
      apply hopen.mem_nhds
      change dpCompactProjectedRisk (L j) W ρ (P j h) (θ j h) < C j + ξ
      linarith [hL j h]
    have he : ∀ᶠ t in 𝓝 j, ∀ h, dpCompactProjectedRisk (L j) W ρ (P t h) (θ t h) < C t + ξ := by
      have hi := (isCompact_univ : IsCompact (univ : Set H)).eventually_forall_of_forall_eventually
        (x₀ := j) (P := fun t h => dpCompactProjectedRisk (L j) W ρ (P t h) (θ t h) < C t + ξ) hpoint
      simpa only [mem_univ, forall_true_left] using hi
    obtain ⟨V, hVsub, hV, hj⟩ := mem_nhds_iff.mp he
    exact ⟨V, hV, hj, fun t ht h => hVsub ht h⟩
  choose V hV hj hbound using hlocal
  obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (univ : Set T)).elim_finite_subcover
    V hV (fun t _ => mem_iUnion.mpr ⟨t, hj t⟩)
  refine ⟨s, V, L, hV, hj, ?_, ?_⟩
  · intro t
    simpa only [mem_iUnion, exists_prop] using hs (mem_univ t)
  · intro j t ht h
    exact (hbound j t ht h).le

set_option maxHeartbeats 1000000 in
/-- The original half-L¹ direction windows admit finite near-optimal count
charts. `hfull` is uniform full column rank in its quantitative form. The
single projection coefficient `c` is chosen before the radius and accuracy,
and the chart neighborhoods are open in the ambient parameter space.
This proves the Gaussian assertion of `lem:compact-finite-charts`. -/
theorem exists_dpCompact_count_charts {d p : ℕ}
    (q : E p → CategoricalParameter d) (B : E p → E p →L[ℝ] E d)
    (J : E p → E p →L[ℝ] E m) {K : Set (E p)} (hK : IsCompact K)
    (hq : ContinuousOn q K) (hB : ContinuousOn B K) (hJ : ContinuousOn J K)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M * ‖countStateCenteredEmbedding (B t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K, dpExpandingWindowValue κ (dpCompactCountInput q B lam t)
      (fun h => quadraticLoss W (J t h)) univ ≤ ENNReal.ofReal (C t)) :
    ∃ c > 0, ∀ R ≥ 0, ∀ ξ > 0,
      ∃ (s : Finset K) (V : K → Set (E p))
        (L : K → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m)),
        (∀ t ∈ K, ∀ h, ‖h‖ ≤ M * R → weightedNorm W (J t h - 0) ≤ c * (1 + R)) ∧
        (∀ j, IsOpen (V j) ∧ (j : E p) ∈ V j) ∧
        (∀ t ∈ K, ∃ j ∈ s, t ∈ V j) ∧
        (∀ j t, t ∈ K → t ∈ V j → ∀ h,
          ‖countStateCenteredEmbedding (B t h)‖ ≤ R →
          profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + R)))
            (dpCompactCountInput q B lam t h) (quadraticLoss W (J t h)) ≤
              ENNReal.ofReal (C t + ξ)) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hJ
  let A := Real.sqrt ‖W‖ * max 0 D * M
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A + 1, by positivity, ?_⟩
  intro R hR ξ hξ
  let H : Set (E p) := Metric.closedBall 0 (M * R)
  letI : CompactSpace H := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let ρ := (A + 1) * (1 + R)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hball (t : K) (h : H) : weightedNorm W (J t h - 0) ≤ ρ := by
    have hh : ‖(h : E p)‖ ≤ M * R := by
      simpa only [H, Metric.mem_closedBall, dist_zero_right] using h.property
    have hJt : ‖J t‖ ≤ max 0 D := (hD t t.property).trans (le_max_right _ _)
    rw [sub_zero]
    calc weightedNorm W (J t h) ≤ Real.sqrt ‖W‖ * ‖J t h‖ := weightedNorm_le_opNorm W _
      _ ≤ Real.sqrt ‖W‖ * (‖J t‖ * ‖(h : E p)‖) := by
        gcongr
        exact (J t).le_opNorm h
      _ ≤ Real.sqrt ‖W‖ * (max 0 D * (M * R)) := by gcongr
      _ = A * R := by dsimp [A]; ring
      _ ≤ ρ := by dsimp [ρ]; nlinarith
  let P : K → H → ProbabilityMeasure (CountChannelCentered (Option (Fin d))) :=
    fun t h => dpCompactCountInput q B lam t h
  let θ : K → H → E m := fun t h => J t h
  have hPc : Continuous (Function.uncurry P) := by
    have hc := dpCompactCountInput_continuous (fun t : K => q t) hq.restrict
      (fun t : K => B t) hB.restrict hlam
    have hinc : Continuous (fun th : K × H => (th.1, (th.2 : E p))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    convert hc.comp hinc using 1
    funext th
    rfl
  have hθc : Continuous (Function.uncurry θ) := by
    have hJc : Continuous (fun th : K × H => J th.1) := hJ.restrict.comp continuous_fst
    have hhc : Continuous (fun th : K × H => (th.2 : E p)) :=
      continuous_subtype_val.comp continuous_snd
    exact hJc.clm_apply hhc
  have hval (t : K) : dpExpandingWindowValue κ (P t)
      (fun h => quadraticLoss W (θ t h)) univ ≤ ENNReal.ofReal (C t) := by
    apply le_trans _ (hvalue t t.property)
    unfold dpExpandingWindowValue
    apply iInf_mono
    intro L
    unfold dpExpandingWindowRisk
    apply iSup_le
    intro h
    apply iSup_le
    intro _
    exact dpExpandingWindowPointRisk_le_risk (κ := κ) (K := L)
      (input := dpCompactCountInput q B lam t)
      (loss := fun h => quadraticLoss W (J t h)) (H := univ) (mem_univ (h : E p))
  obtain ⟨s, V, L, hV, hj, hcover, hrisk⟩ := exists_dpCompact_projected_charts hκ hκ1
    P hPc θ hθc W hW hρ hball (fun t : K => C t) hC.restrict
    (fun t => hC0 t t.property) hval hξ
  have hopen (j : K) : ∃ O : Set (E p), IsOpen O ∧ Subtype.val ⁻¹' O = V j :=
    isOpen_induced_iff.mp (hV j)
  choose O hO hOV using hopen
  refine ⟨s, O, L, ?_, ?_, ?_, ?_⟩
  · intro t ht h hh
    have hm : h ∈ H := by simpa only [H, Metric.mem_closedBall, dist_zero_right] using hh
    exact hball ⟨t, ht⟩ ⟨h, hm⟩
  · intro j
    refine ⟨hO j, ?_⟩
    have hm : j ∈ Subtype.val ⁻¹' O j := by rw [hOV]; exact hj j
    exact hm
  · intro t ht
    obtain ⟨j, hjs, hjt⟩ := hcover ⟨t, ht⟩
    exact ⟨j, hjs, show (⟨t, ht⟩ : K) ∈ Subtype.val ⁻¹' O j by rw [hOV]; exact hjt⟩
  · intro j t ht hjt h hh
    have hhh : h ∈ H := by
      simp only [H, Metric.mem_closedBall, dist_zero_right]
      exact (hfull t ht h).trans (mul_le_mul_of_nonneg_left hh hM)
    have hv : (⟨t, ht⟩ : K) ∈ V j := by rw [← hOV]; exact hjt
    have hr := hrisk j ⟨t, ht⟩ hv ⟨h, hhh⟩
    rw [← dpCompactProjectedRisk_ofReal (L j) W hW hρ _ _ (hball ⟨t, ht⟩ ⟨h, hhh⟩)]
    exact ENNReal.ofReal_le_ofReal hr

/-- Actual calibrated count input from a block, centered at the public chart
center and evaluated at its local alternative. -/
def dpCompactCountSample {d p : ℕ} (q : E p → CategoricalParameter d)
    (κ ε δ : ℝ) (n : ℕ) (t h : E p) :
    ProbabilityMeasure (CountChannelCentered (Option (Fin d))) :=
  countChannelStateLaw
    ⟨categoricalLaw (q (t + Real.sqrt (dpSigmaSq n ε δ) • h)), inferInstance⟩
    (fun _ => dpCalibratedEta κ ε δ) (categoricalWeight (q t).val)
    (categoricalWeight_sum (q t).val) n

set_option maxHeartbeats 600000 in
/-- The actual calibrated count experiment transfers the projected risks
uniformly over the compact center/direction set and the whole chart family.
No convergence or finiteness of the index family is needed: all kernels have
the same profile modulus and all losses have the same projection bound.
This is the finite-sample assertion of `lem:compact-finite-charts`. -/
theorem dpCompact_countChart_risk_uniform {d p : ℕ} {ι : Type*}
    (q : E p → CategoricalParameter d) {U K H : Set (E p)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hH : IsCompact H)
    (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {lam : ℝ} (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (J : E p → E p →L[ℝ] E m) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ t ∈ K, ∀ h ∈ H, weightedNorm W (J t h - 0) ≤ ρ) :
    TendstoUniformlyOn (fun n (a : ι × (K × H)) =>
      dpCompactProjectedRisk (L a.1) W ρ
        (dpCompactCountSample q κ (ε n) (δ n) (b n) a.2.1 a.2.2) (J a.2.1 a.2.2) -
      dpCompactProjectedRisk (L a.1) W ρ
        (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam a.2.1 a.2.2)
        (J a.2.1 a.2.2)) (fun _ => 0) atTop univ := by
  have hstate := dpCompact_countChannelState_uniform q hU hq hK hKU hH b
    (a := 1) (by norm_num) hb ε δ hκ hκ1 hε hδ hτ hshare hlambda
  let P := fun n (a : ι × (K × H)) => dpCompactCountSample q κ (ε n) (δ n) (b n) a.2.1 a.2.2
  let Q := fun (_ : ℕ) (a : ι × (K × H)) =>
    dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam a.2.1 a.2.2
  have hPQ : TendstoUniformlyOn (fun n a => boundedLipschitzDist (P n a) (Q n a))
      (fun _ => 0) atTop univ := by
    rw [Metric.tendstoUniformlyOn_iff] at hstate ⊢
    intro e he
    filter_upwards [hstate e he] with n hn a _
    have hi := hn ((a.2.1 : E p), (a.2.2 : E p)) ⟨a.2.1.property, a.2.2.property⟩
    simpa only [P, Q, dpCompactCountSample, dpCompactCountInput, one_mul] using hi
  exact dpCompactProjectedRisk_tendstoUniformlyOn hκ hκ1 (fun _ a => L a.1) W hW hρ
    P Q (fun _ a => J a.2.1 a.2.2)
    (fun _ a => hball a.2.1 a.2.1.property a.2.2 a.2.2.property) hPQ

set_option maxHeartbeats 1000000 in
/-- Complete finite near-optimal count-chart lemma: the same finite family
has bounded outputs, the Gaussian risk bound, and its uniform `o(1)`
finite-sample bound on the original direction windows. C¹ probability and
target maps suffice for this step of the manuscript's C² assumptions.
The comparison constant is the global all-directions profile minimax value;
it is not replaced by an independently supplied risk limit. -/
theorem exists_dpCompact_count_charts_with_sample_risk {d p : ℕ}
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    ∃ c > 0, ∀ R ≥ 0, ∀ ξ > 0,
      ∃ (s : Finset K) (V : K → Set (E p))
        (L : K → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m)),
        (∀ j, IsOpen (V j) ∧ (j : E p) ∈ V j) ∧
        (∀ t ∈ K, ∃ j ∈ s, t ∈ V j) ∧
        (∀ j x, ∀ᵐ z ∂(dpCompactProjectedKernel (L j) W (c * (1 + R))).kernel x,
          weightedNorm W (z - 0) ≤ c * (1 + R)) ∧
        (∀ j t, t ∈ K → t ∈ V j → ∀ h,
          ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖ ≤ R →
          profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + R)))
            (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t h)
            (quadraticLoss W (fderiv ℝ ψ t h)) ≤ ENNReal.ofReal (C t + ξ)) ∧
        (∀ e > 0, ∀ᶠ n in atTop, ∀ j t, t ∈ K → t ∈ V j → ∀ h,
          ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖ ≤ R →
          profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + R)))
            (dpCompactCountSample q κ (ε n) (δ n) (b n) t h)
            (quadraticLoss W (fderiv ℝ ψ t h)) ≤ ENNReal.ofReal (C t + ξ + e)) := by
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  have hqc : ContinuousOn q K := by
    rw [continuousOn_iff_continuous_restrict]
    exact ((hq.continuousOn.mono hKU).restrict).subtype_mk (fun t => (q t).property)
  have hBc := (hq.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  have hJc := (hψ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  obtain ⟨c, hc, hcharts⟩ := exists_dpCompact_count_charts q
    (fderiv ℝ (fun t => (q t).val)) (fderiv ℝ ψ) hK hqc hBc hJc hM hfull
    hκ hκ1 hlam W hW C hC hC0 hvalue
  refine ⟨c, hc, ?_⟩
  intro R hR ξ hξ
  obtain ⟨s, V, L, hball, hV, hcover, hlim⟩ := hcharts R hR ξ hξ
  have hρ : 0 < c * (1 + R) := mul_pos hc (by linarith)
  refine ⟨s, V, L, hV, hcover,
    (fun j x => dpCompactProjectedKernel_ae_ball (L j) W hW hρ.le x), hlim, ?_⟩
  let H : Set (E p) := Metric.closedBall 0 (M * R)
  have htarget : ∀ t ∈ K, ∀ h ∈ H, weightedNorm W (fderiv ℝ ψ t h - 0) ≤ c * (1 + R) := by
    intro t ht h hh
    apply hball t ht h
    simpa only [H, Metric.mem_closedBall, dist_zero_right] using hh
  have hu := dpCompact_countChart_risk_uniform q hU hq hK hKU
    (show IsCompact H from isCompact_closedBall _ _) b hb ε δ hκ hκ1 hε hδ hτ hshare hlambda
    L (fderiv ℝ ψ) W hW hρ htarget
  rw [Metric.tendstoUniformlyOn_iff] at hu
  intro e he
  filter_upwards [hu e he] with n hn j t ht hjt h hh
  have hmem : h ∈ H := by
    simp only [H, Metric.mem_closedBall, dist_zero_right]
    exact (hfull t ht h).trans (mul_le_mul_of_nonneg_left hh hM)
  have hθ := htarget t ht h hmem
  have hdiff := hn (j, (⟨t, ht⟩, ⟨h, hmem⟩)) (mem_univ _)
  simp only [Real.dist_eq, zero_sub, abs_neg] at hdiff
  have hl := hlim j t ht hjt h hh
  rw [← dpCompactProjectedRisk_ofReal (L j) W hW hρ _ _ hθ] at hl ⊢
  have hlreal : dpCompactProjectedRisk (L j) W (c * (1 + R))
      (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t h)
      (fderiv ℝ ψ t h) ≤ C t + ξ :=
    (ENNReal.ofReal_le_ofReal_iff (by linarith [hC0 t ht])).mp hl
  apply ENNReal.ofReal_le_ofReal
  have hupper := (le_abs_self _).trans_lt hdiff
  linarith

end FormalDP
