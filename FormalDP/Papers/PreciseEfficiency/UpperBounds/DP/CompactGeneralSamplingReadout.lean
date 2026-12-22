import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactSamplingReadout
import FormalDP.Statistics.Experiments.FinitePartitionCharts

/-!
# Bounded measurable sampling readouts from the actual model

The effective readout construction in the sampling branch of
`thm:compact-general-efficiency`, following
`eq:compact-general-sampling-chart-risk`. Shrinking the finite atlas gives
compact chart closures, uniformly bounded readouts, and measurable global
extensions. Only the selected positive center is extended; the true cell
coordinates remain those of the original model.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix RealInnerProductSpace Topology
namespace FormalDP
namespace C1DensityScoreModel
variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  {μ : Measure X} {p m : ℕ} {U : Set (E p)} (M : C1DensityScoreModel μ U)

/-- The actual finite sampling atlas supplies measurable positive centers and
uniformly bounded measurable readouts on the pilot space. Selected readouts
calibrate the raw model derivative and attain the partition Fisher trace.
No rank condition is imposed on the target; true cell masses away from the
selected center need not be positive. -/
theorem exists_compact_sampling_readouts
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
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
      (hf : ∀ a, Measurable (f a)) (s : Finset K)
      (q : (i : s) → K → CategoricalParameter (d i.val))
      (T : (i : s) → K → CountChannelCentered (Option (Fin (d i.val))) →L[ℝ] E m)
      (j : K → s) (B : ℝ),
      (∀ i, Measurable (q i)) ∧ (∀ i, Measurable (T i)) ∧ Measurable j ∧ 0 ≤ B ∧
      (∀ i t, ‖T i t‖ ≤ B) ∧
      (∀ t, (q (j t) t).val = M.partitionCoordinates (f (j t).val) (hf (j t).val) t.val) ∧
      (∀ t h, T (j t) t (countStateCenteredEmbedding
        (fderiv ℝ (M.partitionCoordinates (f (j t).val) (hf (j t).val)) t.val h)) =
          fderiv ℝ ψ t.val h) ∧
      (∀ t, let L := (T (j t) t).comp countStateCenteredLinearEmbedding
        Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix L *
          categoricalCovariance (M.partitionCoordinates (f (j t).val) (hf (j t).val) t.val) *
          (rectangularOperatorMatrix L).transpose)) ≤ C t.val + ξ) := by
  classical
  obtain ⟨d, f, hf, O, q, _, hO, haO, hOU, hq, hval, _, _, hinj, hrisk, _⟩ :=
    M.exists_sampling_partition_charts hC2 ψ hψ W hK hKU hI C hC hCeq hξ
  have hnb (a : K) : ∃ r > 0, Metric.ball a.val r ⊆ O a :=
    Metric.mem_nhds_iff.mp ((hO a).mem_nhds (haO a))
  choose r hr hrO using hnb
  let V : K → Set (E p) := fun a => Metric.ball a.val (r a / 2)
  let D : K → Set (E p) := fun a => K ∩ Metric.closedBall a.val (r a / 2)
  have hDO (a : K) : D a ⊆ O a := fun _ ht =>
    hrO a (Metric.closedBall_subset_ball (by linarith [hr a]) ht.2)
  have hDc (a : K) : IsCompact (D a) := hK.inter_right Metric.isClosed_closedBall
  have hV (a : K) : IsOpen (V a) := Metric.isOpen_ball
  have haV (a : K) : a.val ∈ V a := Metric.mem_ball_self (by linarith [hr a])
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV (fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, haV ⟨t, ht⟩⟩)
  let Vs : s → Set K := fun i => Subtype.val ⁻¹' V i.val
  have hVs (i : s) : MeasurableSet (Vs i) := (hV i.val).measurableSet.preimage measurable_subtype_coe
  have hcover (t : K) : ∃ i : s, t ∈ Vs i := by
    obtain ⟨a, ha, ht⟩ := (show ∃ a ∈ s, t.val ∈ V a by
      simpa only [mem_iUnion, exists_prop] using hs t.property)
    exact ⟨⟨a, ha⟩, ht⟩
  obtain ⟨j, hj, hjV⟩ := dpCompact_exists_measurable_chart_selection Vs hVs hcover
  let Ds : s → Set K := fun i => Subtype.val ⁻¹' D i.val
  have hDs (i : s) : MeasurableSet (Ds i) :=
    (hDc i.val).measurableSet.preimage measurable_subtype_coe
  have htD (t : K) : t ∈ Ds (j t) := ⟨t.property, Metric.ball_subset_closedBall (hjV t)⟩
  have hTc (a : K) : ContinuousOn (dpCompactModelReadout (q a) ψ) (O a) :=
    dpCompactModelReadout_continuousOn (q a) ψ (hO a) ((hq a).of_le (by norm_num))
      (hψ.mono (hOU a)) (hinj a)
  have hbound (i : s) : ∃ B : ℝ, ∀ t ∈ D i.val, ‖dpCompactModelReadout (q i.val) ψ t‖ ≤ B :=
    (hDc i.val).exists_bound_of_continuousOn ((hTc i.val).mono (hDO i.val))
  choose b hb using hbound
  let B : ℝ := ∑ i : s, max (b i) 0
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have hbi (i : s) : b i ≤ B :=
    (le_max_left _ _).trans (Finset.single_le_sum (fun a _ => le_max_right (b a) 0) (Finset.mem_univ i))
  let qs : (i : s) → K → CategoricalParameter (d i.val) := fun i =>
    (Ds i).piecewise (fun t => q i.val t.val) (fun _ => q i.val i.val.val)
  let Ts : (i : s) → K → CountChannelCentered (Option (Fin (d i.val))) →L[ℝ] E m :=
    fun i => (Ds i).piecewise (fun t => dpCompactModelReadout (q i.val) ψ t.val) (fun _ => 0)
  have hqs (i : s) : Measurable (qs i) := by
    apply ContinuousOn.measurable_piecewise _ continuousOn_const (hDs i)
    rw [continuousOn_iff_continuous_restrict]
    exact ((((hq i.val).continuousOn.mono (hDO i.val)).comp continuous_subtype_val.continuousOn
      (fun t ht => ht)).restrict).subtype_mk (fun t => (q i.val t.val.val).property)
  have hTs (i : s) : Measurable (Ts i) :=
    (((hTc i.val).mono (hDO i.val)).comp continuous_subtype_val.continuousOn
      (fun t ht => ht)).measurable_piecewise continuousOn_const (hDs i)
  have hTval (t : K) : Ts (j t) t = dpCompactModelReadout (q (j t).val) ψ t.val :=
    piecewise_eq_of_mem _ _ _ (htD t)
  have hqval (t : K) : qs (j t) t = q (j t).val t.val :=
    piecewise_eq_of_mem _ _ _ (htD t)
  have hraw (t : K) : (fun u => (q (j t).val u).val) =ᶠ[𝓝 t.val]
      M.partitionCoordinates (f (j t).val) (hf (j t).val) :=
    (show ∀ᶠ u in 𝓝 t.val, u ∈ O (j t).val from
      (hO (j t).val).mem_nhds (hDO (j t).val (htD t))).mono
      (fun u hu => hval (j t).val u hu)
  refine ⟨d, f, hf, s, qs, Ts, j, B, hqs, hTs, hj, hB, ?_, ?_, ?_, ?_⟩
  · intro i t
    by_cases ht : t ∈ Ds i
    · rw [show Ts i t = dpCompactModelReadout (q i.val) ψ t.val from piecewise_eq_of_mem _ _ _ ht]
      exact (hb i t.val ht).trans (hbi i)
    · rw [show Ts i t = 0 from piecewise_eq_of_notMem _ _ _ ht, norm_zero]
      exact hB
  · intro t
    rw [hqval t]
    exact hval (j t).val t.val (hDO (j t).val (htD t))
  · intro t h
    rw [hTval t, ← (hraw t).fderiv_eq]
    exact dpCompactEfficientReadout_derivative _ _ _ (hinj (j t).val t.val (hDO _ (htD t))) h
  · intro t
    dsimp only
    rw [hTval t, ← hval (j t).val t.val (hDO _ (htD t))]
    unfold dpCompactModelReadout
    rw [dpCompactEfficientReadout_covariance _ _ _ (hinj (j t).val t.val (hDO _ (htD t)))]
    have he := M.partitionParameter_information_eq (f (j t).val) (hf (j t).val)
      (hO (j t).val) (q (j t).val) (hval (j t).val) (hDO _ (htD t))
    change Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix (fderiv ℝ ψ t.val) *
      (dpCompactEfficientInformation _ _)⁻¹ * (rectangularOperatorMatrix (fderiv ℝ ψ t.val)).transpose)) ≤ _
    rw [show dpCompactEfficientInformation (q (j t).val t.val)
      (fderiv ℝ (fun u => (q (j t).val u).val) t.val) =
        M.partitionInformation (f (j t).val) (hf (j t).val) t.val from he]
    simpa only [partitionTargetRisk, Matrix.mul_assoc] using
      hrisk (j t).val t.val (hDO _ (htD t)) t.property

end C1DensityScoreModel
end FormalDP
