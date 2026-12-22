import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactGeneralCharts
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CountPartitionRisk
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.AllRegime
import FormalDP.Statistics.Experiments.FinitePartitionCharts

/-!
# Actual general-model finite-partition profile charts

For `lem:compact-general-charts` and `eq:compact-general-chart-risk`,
identify the canonical partition
value with the actual count-chart value, select positive partitions only
after fixing the original score window, and assemble a finite cover of
near-optimal projected kernels. Shrunk charts control the same actual count
releases uniformly, with exact original-observation risk and privacy.
Gaussian completion at a fixed block fraction and the actual nonlinear
target remainder use the same atlas. All finite λ, including zero, are retained.
The final two-stage estimator and compact efficiency equality are separate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP.C1DensityScoreModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p m d : ℕ}
  {U : Set (E p)} (M : C1DensityScoreModel μ U)

/-- The count chart has exactly the canonical finite-partition value on the
original score window, over the full profile-kernel class. -/
theorem countChart_value_eq_canonicalPartition
    (t : U) (f : X → Option (Fin d)) (hf : Measurable f)
    (q : E p → CategoricalParameter d) {V : Set (E p)} (hV : IsOpen V) (ht : t.val ∈ V)
    (hq : ∀ u ∈ V, (q u).val = M.partitionCoordinates f hf u)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam R : ℝ≥0)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    let M₀ := M.toCentralL1 t
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun u => (q u).val)) lam t.val)
      (fun h => quadraticLoss W (J h)) {h | M.scoreTangentNorm t.val h ≤ (R : ℝ)} =
    dpCanonicalPartitionConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W f hf R := by
  intro M₀ A
  have he : (fun u => (q u).val) =ᶠ[𝓝 t.val] M.partitionCoordinates f hf :=
    (show ∀ᶠ u in 𝓝 t.val, u ∈ V from hV.mem_nhds ht).mono (fun u hu => hq u hu)
  have hB : fderiv ℝ (fun u => (q u).val) t.val = M₀.partitionDerivative f hf := by
    rw [he.fderiv_eq, (M.partitionCoordinates_hasFDerivAt f hf t).fderiv]
    rfl
  have hnorm (h : E p) : ‖A h‖ = M.scoreTangentNorm t.val h := by
    rw [dpAmbientScoreMap_norm, M.scoreTangentNorm_eq t h]
    rfl
  have hwin : {h | M.scoreTangentNorm t.val h ≤ (R : ℝ)} = {h | ‖A h‖ ≤ (R : ℝ)} := by
    ext h
    simp only [mem_setOf_eq, hnorm]
  have hpos : M.partitionCoordinates f hf t.val ∈ openCategoricalSimplex d := by
    rw [← hq t.val ht]
    exact (q t.val).property
  have hqt : q t.val = ⟨M.partitionCoordinates f hf t.val, hpos⟩ := Subtype.ext (hq t.val ht)
  have hlaw : M₀.centerLaw.map f = categoricalLaw (q t.val) := by
    rw [hqt]
    exact (M.partitionCoordinates_law f hf t hpos).symm
  have hG := dpPartitionGaussianLaw_of_law M₀.centerLaw f hf (q t.val) hlaw
  rw [hwin]
  change dpExpandingWindowValue κ
    (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q t.val)) lam
      (Real.sqrt (1 + (lam : ℝ))) (fderiv ℝ (fun u => (q u).val) t.val h)).map
        countStateCenteredEmbedding_measurable.aemeasurable)
    (fun h z => quadraticLoss W (J h) z) {h | ‖A h‖ ≤ (R : ℝ)} = _
  rw [countWindowValue_eq_partitionProfileConstant hκ hκ1 A (q t.val)
    (fderiv ℝ (fun u => (q u).val) t.val) J W lam R, hB,
    M₀.countPartitionDerivative_eq_scoreMap f hf]
  unfold dpCanonicalPartitionConstant dpPartitionProfileConstant dpPartitionWindowRisk dpProjectiveConditionalRisk
  rw [hG]


/-- After fixing the original window, select a positive actual partition
and profile kernel from the canonical variational value, then extend the
same projected kernel to a neighborhood of the anchor. -/
theorem exists_finiteProfile_partition_chart
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam R : ℝ≥0)
    (C : E p → ℝ) (hC : ContinuousOn C K) (t₀ : K) (hC0 : 0 ≤ C t₀.val)
    (hvalue : let t : U := ⟨t₀.val, hKU t₀.property⟩
      let M₀ := M.toCentralL1 t
      let A := dpAmbientScoreMap M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
        (fderiv ℝ ψ t₀.val) W ≤ ENNReal.ofReal (C t₀.val))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
      weightedNorm W (fderiv ℝ ψ t h - 0) ≤ ρ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (d : ℕ) (f : X → Option (Fin d)) (hf : Measurable f)
      (V : Set (E p)) (q : E p → CategoricalParameter d)
      (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m)),
      IsOpen V ∧ t₀.val ∈ V ∧ V ⊆ U ∧
      ContDiffOn ℝ 2 (fun t => (q t).val) V ∧
      (∀ t ∈ V, (q t).val = M.partitionCoordinates f hf t) ∧
      (∀ t : U, t.val ∈ V → categoricalLaw (q t.val) =
        (μ.withDensity (fun x => M.density t.val x)).map f) ∧
      (∀ t ∈ K, t ∈ V → ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
        dpCompactProjectedRisk L W ρ
          (dpCompactCountInput q (fderiv ℝ (fun u => (q u).val)) lam t h)
          (fderiv ℝ ψ t h) < C t + ξ) := by
  let t : U := ⟨t₀.val, hKU t₀.property⟩
  let M₀ := M.toCentralL1 t
  let A := dpAmbientScoreMap M₀.centerLaw M₀.score
    (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
  let I := {par : DPFinitePartition X // ∀ b, M₀.centerLaw (par.f ⁻¹' {b}) ≠ 0}
  have hv := hvalue
  change dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
    (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
    (fderiv ℝ ψ t₀.val) W ≤ ENNReal.ofReal (C t₀.val) at hv
  rw [dpCanonicalProjectiveConstant_eq_positive _ _ _ _ _ _ _ _ _ hκ hκ1] at hv
  have hfixed : (⨅ par : I,
      dpCanonicalPartitionConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
        (fderiv ℝ ψ t₀.val) W par.val.f par.val.measurable_f R) ≤ ENNReal.ofReal (C t₀.val) :=
    (le_iSup (fun r : ℝ≥0 => ⨅ par : I,
      dpCanonicalPartitionConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
        (fderiv ℝ ψ t₀.val) W par.val.f par.val.measurable_f r) R).trans hv
  have hlt := hfixed.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < C t₀.val + ξ / 2) |>.mpr
    (by linarith : C t₀.val < C t₀.val + ξ / 2))
  obtain ⟨par, hpar⟩ := iInf_lt_iff.mp hlt
  obtain ⟨V, q, hV, htV, hVU, hq, heq, hlaw⟩ := M.exists_partitionParameter_chart hC2
    par.val.f par.val.measurable_f t par.property
  have hvEq := M.countChart_value_eq_canonicalPartition t par.val.f par.val.measurable_f
    q hV htV heq hκ hκ1 lam R (fderiv ℝ ψ t₀.val) W
  have hcount : dpExpandingWindowValue κ
      (dpCompactCountInput q (fderiv ℝ (fun u => (q u).val)) lam t₀.val)
      (fun h => quadraticLoss W (fderiv ℝ ψ t₀.val h))
      {h | M.scoreTangentNorm t₀.val h ≤ (R : ℝ)} < ENNReal.ofReal (C t₀.val + ξ / 2) := by
    rw [hvEq]
    exact hpar
  obtain ⟨L, hL⟩ := dpExpandingWindow_exists_risk_lt hcount
  have hanchor : ∀ h, M.scoreTangentNorm t₀.val h ≤ (R : ℝ) →
      dpCompactProjectedRisk L W ρ
        (dpCompactCountInput q (fderiv ℝ (fun u => (q u).val)) lam t₀.val h)
        (fderiv ℝ ψ t₀.val h) < C t₀.val + ξ := by
    intro h hh
    have hp := dpExpandingWindowPointRisk_le_risk (κ := κ) (K := L)
      (input := dpCompactCountInput q (fderiv ℝ (fun u => (q u).val)) lam t₀.val)
      (loss := fun h => quadraticLoss W (fderiv ℝ ψ t₀.val h))
      (H := {h | M.scoreTangentNorm t₀.val h ≤ (R : ℝ)}) hh
    rw [dpExpandingWindowPointRisk, ← profileRisk_eq_bind L _ _
      (measurable_quadraticLoss W (fderiv ℝ ψ t₀.val h))] at hp
    have hl := (dpCompactProjectedRisk_le_original L W hW hρ _ _
      (hball t₀.val t₀.property h hh)).trans hp
    have hr := (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < C t₀.val + ξ / 2)).mp (hl.trans_lt hL)
    linarith
  have hJ := (hψ.continuousOn_fderiv_of_isOpen M.open_domain le_rfl).mono hKU
  obtain ⟨O, hO, htO, hOV, hrisk⟩ := M.countProfile_chart_neighborhood hK hKU hI
    q hV (hq.of_le (by norm_num)) (fderiv ℝ ψ) hJ C hC t₀ htV hκ hκ1 lam.property
    L W hW hρ R ξ hball hanchor
  exact ⟨par.val.d, par.val.f, par.val.measurable_f, O, q, L,
    hO, htO, hOV.trans hVU, hq.mono hOV,
    (fun u hu => heq u (hOV hu)), (fun u hu => hlaw u (hOV hu)), hrisk⟩


/-- Finite positive-partition charts for the actual general-model canonical
constant. The common projection coefficient is selected before the direction
radius and accuracy; the partitions are selected only after that radius.
This is the finite-λ Gaussian assertion of `lem:compact-general-charts`,
including λ=0. It does not yet assert a finite-sample risk bound. -/
theorem exists_finiteProfile_partition_charts
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t : U, t.val ∈ K →
      let M₀ := M.toCentralL1 t
      let A := dpAmbientScoreMap M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
        (fderiv ℝ ψ t.val) W ≤ ENNReal.ofReal (C t.val)) :
    ∃ c > 0, ∀ R : ℝ≥0, ∀ ξ > 0,
      ∃ (d : K → ℕ) (f : (j : K) → X → Option (Fin (d j))) (hf : ∀ j, Measurable (f j))
        (V : K → Set (E p)) (q : (j : K) → E p → CategoricalParameter (d j))
        (L : (j : K) → ProfileKernel κ (CountChannelCentered (Option (Fin (d j)))) (E m))
        (s : Finset K),
        (∀ j, IsOpen (V j) ∧ j.val ∈ V j ∧ V j ⊆ U) ∧
        (∀ j, ContDiffOn ℝ 2 (fun t => (q j t).val) (V j)) ∧
        (∀ j t, t ∈ V j → (q j t).val = M.partitionCoordinates (f j) (hf j) t) ∧
        (∀ j (t : U), t.val ∈ V j → categoricalLaw (q j t.val) =
          (μ.withDensity (fun x => M.density t.val x)).map (f j)) ∧
        (∀ t ∈ K, ∃ j ∈ s, t ∈ V j) ∧
        (∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
          weightedNorm W (fderiv ℝ ψ t h - 0) ≤ c * (1 + (R : ℝ))) ∧
        (∀ j x, ∀ᵐ z ∂(dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ)))).kernel x,
          weightedNorm W (z - 0) ≤ c * (1 + (R : ℝ))) ∧
        (∀ j t, t ∈ K → t ∈ V j → ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
          profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ))))
            (dpCompactCountInput (q j) (fderiv ℝ (fun u => (q j u).val)) lam t h)
            (quadraticLoss W (fderiv ℝ ψ t h)) ≤ ENNReal.ofReal (C t + ξ)) := by
  classical
  have hJ := (hψ.continuousOn_fderiv_of_isOpen M.open_domain le_rfl).mono hKU
  obtain ⟨D, hD, hDbound⟩ := M.scoreTangentNorm_target_bound hK hKU hI (fderiv ℝ ψ) hJ
  let c := Real.sqrt ‖W‖ * D + 1
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro R ξ hξ
  have hρ : 0 < c * (1 + (R : ℝ)) := mul_pos hc (by positivity)
  have hball : ∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
      weightedNorm W (fderiv ℝ ψ t h - 0) ≤ c * (1 + (R : ℝ)) := by
    intro t ht h hh
    rw [sub_zero]
    calc weightedNorm W (fderiv ℝ ψ t h) ≤ Real.sqrt ‖W‖ * ‖fderiv ℝ ψ t h‖ :=
        weightedNorm_le_opNorm W _
      _ ≤ Real.sqrt ‖W‖ * (D * (1 + (R : ℝ))) :=
        mul_le_mul_of_nonneg_left (hDbound R R.property t ht h hh) (Real.sqrt_nonneg _)
      _ ≤ c * (1 + (R : ℝ)) := by dsimp [c]; nlinarith [R.property]
  have hex (t₀ : K) := M.exists_finiteProfile_partition_chart hC2 hK hKU hI ψ hψ W hW
    hκ hκ1 lam R C hC t₀ (hC0 _ t₀.property)
    (hvalue ⟨t₀.val, hKU t₀.property⟩ t₀.property) hρ hball hξ
  choose d f hf V q L hV htV hVU hq heq hlaw hrisk using hex
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV (by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, htV ⟨t, ht⟩⟩)
  refine ⟨d, f, hf, V, q, L, s, (fun j => ⟨hV j, htV j, hVU j⟩), hq, heq, hlaw,
    ?_, hball, ?_, ?_⟩
  · intro t ht
    simpa only [mem_iUnion, exists_prop] using hs ht
  · intro j x
    exact dpCompactProjectedKernel_ae_ball (L j) W hW hρ.le x
  · intro j t ht hj h hh
    rw [← dpCompactProjectedRisk_ofReal (L j) W hW hρ _ _ (hball t ht h hh)]
    exact ENNReal.ofReal_le_ofReal (hrisk j t ht hj h hh).le

/-- The same finite atlas controls actual calibrated counts uniformly. Each
chart is shrunk before taking a finite subcover so its compact closure lies
in the probability chart's regularity domain. The local alternatives have
the original model's pushforward law eventually, uniformly on the atlas. -/
theorem exists_finiteProfile_partition_charts_with_sample_risk
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t : U, t.val ∈ K →
      let M₀ := M.toCentralL1 t
      let A := dpAmbientScoreMap M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
        (fderiv ℝ ψ t.val) W ≤ ENNReal.ofReal (C t.val))
    (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ c > 0, ∀ R : ℝ≥0, ∀ ξ > 0,
      ∃ (d : K → ℕ) (f : (j : K) → X → Option (Fin (d j))) (hf : ∀ j, Measurable (f j))
        (V : K → Set (E p)) (q : (j : K) → E p → CategoricalParameter (d j))
        (L : (j : K) → ProfileKernel κ (CountChannelCentered (Option (Fin (d j)))) (E m))
        (s : Finset K),
        (∀ j, IsOpen (V j) ∧ j.val ∈ V j ∧ V j ⊆ U) ∧
        (∀ j, ContDiffOn ℝ 2 (fun t => (q j t).val) (V j)) ∧
        (∀ j t, t ∈ V j → (q j t).val = M.partitionCoordinates (f j) (hf j) t) ∧
        (∀ j (t : U), t.val ∈ V j → categoricalLaw (q j t.val) =
          (μ.withDensity (fun x => M.density t.val x)).map (f j)) ∧
        (∀ t ∈ K, ∃ j ∈ s, t ∈ V j) ∧
        (∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
          weightedNorm W (fderiv ℝ ψ t h - 0) ≤ c * (1 + (R : ℝ))) ∧
        (∀ j x, ∀ᵐ z ∂(dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ)))).kernel x,
          weightedNorm W (z - 0) ≤ c * (1 + (R : ℝ))) ∧
        (∀ j t, t ∈ K → t ∈ V j → ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
          profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ))))
            (dpCompactCountInput (q j) (fderiv ℝ (fun u => (q j u).val)) lam t h)
            (quadraticLoss W (fderiv ℝ ψ t h)) ≤ ENNReal.ofReal (C t + ξ)) ∧
        (∀ᶠ n in atTop, ∀ j ∈ s, ∀ t ∈ K, t ∈ V j → ∀ h,
          M.scoreTangentNorm t h ≤ (R : ℝ) →
          let θ := t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h
          θ ∈ U ∧ categoricalLaw (q j θ) =
            (μ.withDensity (fun x => M.density θ x)).map (f j)) ∧
        (∀ e > 0, ∀ᶠ n in atTop, ∀ j ∈ s, ∀ t ∈ K, t ∈ V j → ∀ h,
          M.scoreTangentNorm t h ≤ (R : ℝ) →
          profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ))))
            (dpCompactCountSample (q j) κ (ε n) (δ n) (b n) t h)
            (quadraticLoss W (fderiv ℝ ψ t h)) ≤ ENNReal.ofReal (C t + ξ + e)) := by
  classical
  obtain ⟨c, hc, hcharts⟩ := M.exists_finiteProfile_partition_charts hC2 hK hKU hI
    ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue
  refine ⟨c, hc, ?_⟩
  intro R ξ hξ
  obtain ⟨d, f, hf, O, q, L, _, hO, hq, heq, hlaw, _, hball, hsupp, hlim⟩ := hcharts R ξ hξ
  have hnb (j : K) : ∃ r > 0, Metric.ball j.val r ⊆ O j :=
    Metric.mem_nhds_iff.mp ((hO j).1.mem_nhds (hO j).2.1)
  choose r hr hrO using hnb
  let V : K → Set (E p) := fun j => Metric.ball j.val (r j / 2)
  let D : K → Set (E p) := fun j => K ∩ Metric.closedBall j.val (r j / 2)
  have hDO (j : K) : D j ⊆ O j := fun _ ht =>
    hrO j (Metric.closedBall_subset_ball (by linarith [hr j]) ht.2)
  have hVO (j : K) : V j ⊆ O j :=
    (Metric.ball_subset_ball (by linarith [hr j])).trans (hrO j)
  have hV (j : K) : IsOpen (V j) := Metric.isOpen_ball
  have hjV (j : K) : j.val ∈ V j := Metric.mem_ball_self (by linarith [hr j])
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV (by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, hjV ⟨t, ht⟩⟩)
  have hDc (j : K) : IsCompact (D j) := hK.inter_right Metric.isClosed_closedBall
  have hDU (j : K) : D j ⊆ U := inter_subset_left.trans hKU
  have hDI (j : K) (t : U) (ht : t.val ∈ D j) := hI t ht.1
  have hρ : 0 < c * (1 + (R : ℝ)) := mul_pos hc (by positivity)
  have hu (j : K) := M.countProfile_chart_risk_uniform (hDc j) (hDU j) (hDI j)
    (q j) (hO j).1 ((hq j).of_le (by norm_num)) (hDO j)
    b hb ε δ hκ hκ1 hε hδ hτ hshare hlambda (L j) (fderiv ℝ ψ) W hW hρ R
    (fun t ht h hh => hball t ht.1 h hh)
  obtain ⟨_, _, hσ, _, _⟩ := dpCalibratedEta_block_scale_limits b (by norm_num : (0 : ℝ) < 1)
    hb ε δ hκ hκ1 hε hδ hτ hshare hlambda
  have hdom (j : K) := M.scoreTangentNorm_eventually_add_mem (hDc j) (hDU j) (hDI j)
    (hO j).1 (hDO j) _ hσ R
  refine ⟨d, f, hf, V, q, L, s,
    (fun j => ⟨hV j, hjV j, (hVO j).trans (hO j).2.2⟩),
    (fun j => (hq j).mono (hVO j)),
    (fun j t ht => heq j t (hVO j ht)),
    (fun j t ht => hlaw j t (hVO j ht)), ?_, hball, hsupp,
    (fun j t ht hj h hh => hlim j t ht (hVO j hj) h hh), ?_, ?_⟩
  · intro t ht
    simpa only [mem_iUnion, exists_prop] using hs ht
  · apply (eventually_all_finset s).mpr
    intro j _
    filter_upwards [hdom j] with n hn t ht hj h hh
    have hθ := hn t ⟨ht, Metric.ball_subset_closedBall hj⟩ h hh
    have hθU := (hO j).2.2 hθ
    exact ⟨hθU, hlaw j ⟨_, hθU⟩ hθ⟩
  · intro e he
    apply (eventually_all_finset s).mpr
    intro j _
    filter_upwards [hu j e he] with n hn t ht hj h hh
    have hdiff := hn t ⟨ht, Metric.ball_subset_closedBall hj⟩ h hh
    have hθ := hball t ht h hh
    have hl := hlim j t ht (hVO j hj) h hh
    rw [← dpCompactProjectedRisk_ofReal (L j) W hW hρ _ _ hθ] at hl ⊢
    have hlreal : dpCompactProjectedRisk (L j) W (c * (1 + (R : ℝ)))
        (dpCompactCountInput (q j) (fderiv ℝ (fun u => (q j u).val)) lam t h)
        (fderiv ℝ ψ t h) ≤ C t + ξ :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith [hC0 t ht])).mp hl
    apply ENNReal.ofReal_le_ofReal
    have hupp := (le_abs_self _).trans_lt hdiff
    linarith

/-- The same finite heterogeneous partition atlas has uniform actual
Gaussian-completed count risk at any fixed positive main-block fraction.
The output correction is retained exactly, and the original score window is
chosen before the partitions and their possibly different dimensions. -/
theorem exists_finiteProfile_partition_charts_with_completed_risk
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t : U, t.val ∈ K →
      let M₀ := M.toCentralL1 t
      let A := dpAmbientScoreMap M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
        (fderiv ℝ ψ t.val) W ≤ ENNReal.ofReal (C t.val))
    (b : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ c > 0, ∀ R : ℝ≥0, ∀ ξ > 0,
      ∃ (d : K → ℕ) (f : (j : K) → X → Option (Fin (d j))) (hf : ∀ j, Measurable (f j))
        (V : K → Set (E p)) (q : (j : K) → E p → CategoricalParameter (d j))
        (L : (j : K) → ProfileKernel κ (CountChannelCentered (Option (Fin (d j)))) (E m))
        (s : Finset K),
        (∀ j, IsOpen (V j) ∧ j.val ∈ V j ∧ V j ⊆ U) ∧
        (∀ j, ContDiffOn ℝ 2 (fun t => (q j t).val) (V j)) ∧
        (∀ j t, t ∈ V j → (q j t).val = M.partitionCoordinates (f j) (hf j) t) ∧
        (∀ j (t : U), t.val ∈ V j → categoricalLaw (q j t.val) =
          (μ.withDensity (fun x => M.density t.val x)).map (f j)) ∧
        (∀ t ∈ K, ∃ j ∈ s, t ∈ V j) ∧
        (∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
          weightedNorm W (fderiv ℝ ψ t h - 0) ≤ c * (1 + (R : ℝ))) ∧
        (∀ j x, ∀ᵐ z ∂(dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ)))).kernel x,
          weightedNorm W (z - 0) ≤ c * (1 + (R : ℝ))) ∧
        (∀ j t, t ∈ K → t ∈ V j → ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
          profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ))))
            (dpCompactCountInput (q j) (fderiv ℝ (fun u => (q j u).val)) lam t h)
            (quadraticLoss W (fderiv ℝ ψ t h)) ≤ ENNReal.ofReal (C t + ξ)) ∧
        (∀ᶠ n in atTop, ∀ j ∈ s, ∀ t ∈ K, t ∈ V j → ∀ h,
          M.scoreTangentNorm t h ≤ (R : ℝ) →
          let θ := t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h
          θ ∈ U ∧ categoricalLaw (q j θ) =
            (μ.withDensity (fun x => M.density θ x)).map (f j)) ∧
        (∀ e > 0, ∀ᶠ n in atTop, ∀ j ∈ s, ∀ t ∈ K, t ∈ V j → ∀ h,
          M.scoreTangentNorm t h ≤ (R : ℝ) →
          profileRisk ((dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ)))).postprocess
              (fun z => dpBlockOutputScale a lam • z) (by fun_prop))
            (dpCompactCompletedCountSample (q j) κ (ε n) (δ n) (b n) a lam t h)
            (quadraticLoss W (fderiv ℝ ψ t h)) ≤
              ENNReal.ofReal (dpBlockOutputScale a lam ^ 2 * (C t + ξ + e))) := by
  classical
  have hbpos := dpBlockOutputScale_pos ha.le lam.coe_nonneg
  have hbinv : (dpBlockOutputScale a lam)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_dpBlockOutputScale ha.le ha1 lam.coe_nonneg)
  have hshrink (t h : E p) :
      M.scoreTangentNorm t ((dpBlockOutputScale a lam)⁻¹ • h) ≤ M.scoreTangentNorm t h := by
    unfold scoreTangentNorm
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) hbinv) (by norm_num)
  obtain ⟨c, hc, hcharts⟩ := M.exists_finiteProfile_partition_charts hC2 hK hKU hI
    ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue
  refine ⟨c, hc, ?_⟩
  intro R ξ hξ
  obtain ⟨d, f, hf, O, q, L, _, hO, hq, heq, hlaw, _, hball, hsupp, hlim⟩ := hcharts R ξ hξ
  have hnb (j : K) : ∃ r > 0, Metric.ball j.val r ⊆ O j :=
    Metric.mem_nhds_iff.mp ((hO j).1.mem_nhds (hO j).2.1)
  choose r hr hrO using hnb
  let V : K → Set (E p) := fun j => Metric.ball j.val (r j / 2)
  let D : K → Set (E p) := fun j => K ∩ Metric.closedBall j.val (r j / 2)
  have hDO (j : K) : D j ⊆ O j := fun _ ht =>
    hrO j (Metric.closedBall_subset_ball (by linarith [hr j]) ht.2)
  have hVO (j : K) : V j ⊆ O j :=
    (Metric.ball_subset_ball (by linarith [hr j])).trans (hrO j)
  have hV (j : K) : IsOpen (V j) := Metric.isOpen_ball
  have hjV (j : K) : j.val ∈ V j := Metric.mem_ball_self (by linarith [hr j])
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV (by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, hjV ⟨t, ht⟩⟩)
  have hDc (j : K) : IsCompact (D j) := hK.inter_right Metric.isClosed_closedBall
  have hDU (j : K) : D j ⊆ U := inter_subset_left.trans hKU
  have hDI (j : K) (t : U) (ht : t.val ∈ D j) := hI t ht.1
  have hρ : 0 < c * (1 + (R : ℝ)) := mul_pos hc (by positivity)
  have hu (j : K) := M.countProfile_completed_chart_risk_uniform (hDc j) (hDU j) (hDI j)
    (q j) (hO j).1 ((hq j).of_le (by norm_num)) (hDO j)
    b ha ha1 hb ε δ hκ hκ1 hε hδ hτ hshare hlambda (L j) (fderiv ℝ ψ) W hW hρ R
    (fun t ht h hh => hball t ht.1 h hh)
  obtain ⟨_, _, hσ, _, _⟩ := dpCalibratedEta_block_scale_limits b ha
    hb ε δ hκ hκ1 hε hδ hτ hshare hlambda
  have hdom (j : K) := M.scoreTangentNorm_eventually_add_mem (hDc j) (hDU j) (hDI j)
    (hO j).1 (hDO j) _ hσ R
  refine ⟨d, f, hf, V, q, L, s,
    (fun j => ⟨hV j, hjV j, (hVO j).trans (hO j).2.2⟩),
    (fun j => (hq j).mono (hVO j)),
    (fun j t ht => heq j t (hVO j ht)),
    (fun j t ht => hlaw j t (hVO j ht)), ?_, hball, hsupp,
    (fun j t ht hj h hh => hlim j t ht (hVO j hj) h hh), ?_, ?_⟩
  · intro t ht
    simpa only [mem_iUnion, exists_prop] using hs ht
  · apply (eventually_all_finset s).mpr
    intro j _
    filter_upwards [hdom j] with n hn t ht hj h hh
    have hθ := hn t ⟨ht, Metric.ball_subset_closedBall hj⟩ h hh
    have hθU := (hO j).2.2 hθ
    exact ⟨hθU, hlaw j ⟨_, hθU⟩ hθ⟩
  · intro e he
    apply (eventually_all_finset s).mpr
    intro j _
    filter_upwards [hu j e he] with n hn t ht hj h hh
    have hdiff := hn t ⟨ht, Metric.ball_subset_closedBall hj⟩ h hh
    have hwindow := (hshrink t h).trans hh
    have hθ := hball t ht ((dpBlockOutputScale a lam)⁻¹ • h) hwindow
    have hl := hlim j t ht (hVO j hj) ((dpBlockOutputScale a lam)⁻¹ • h) hwindow
    rw [← dpCompactProjectedRisk_ofReal (L j) W hW hρ _ _ hθ] at hl
    have hlreal : dpCompactProjectedRisk (L j) W (c * (1 + (R : ℝ)))
        (dpCompactCountInput (q j) (fderiv ℝ (fun u => (q j u).val)) lam t
          ((dpBlockOutputScale a lam)⁻¹ • h))
        (fderiv ℝ ψ t ((dpBlockOutputScale a lam)⁻¹ • h)) ≤ C t + ξ :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith [hC0 t ht])).mp hl
    have hraw : profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ))))
        (dpCompactCompletedCountSample (q j) κ (ε n) (δ n) (b n) a lam t h)
        (quadraticLoss W (fderiv ℝ ψ t ((dpBlockOutputScale a lam)⁻¹ • h))) ≤
          ENNReal.ofReal (C t + ξ + e) := by
      rw [← dpCompactProjectedRisk_ofReal (L j) W hW hρ _ _ hθ]
      apply ENNReal.ofReal_le_ofReal
      have hupp := (le_abs_self _).trans_lt hdiff
      linarith
    rw [← dpBlockOutputScale_target (fderiv ℝ ψ t) ha.le lam.coe_nonneg h,
      profileRisk_postprocess_smul]
    exact (mul_le_mul' le_rfl hraw).trans_eq (ENNReal.ofReal_mul (sq_nonneg _)).symm


/-- Actual nonlinear-target risk on the same completed finite atlas. The
model supplies the uniform target remainder; no conditional risk certificate
or positive rank of the target or partition derivative is assumed. -/
theorem exists_finiteProfile_partition_charts_with_target_risk
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t : U, t.val ∈ K →
      let M₀ := M.toCentralL1 t
      let A := dpAmbientScoreMap M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
        (fderiv ℝ ψ t.val) W ≤ ENNReal.ofReal (C t.val))
    (b : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ c > 0, ∀ R : ℝ≥0, ∀ ξ > 0,
      ∃ (d : K → ℕ) (f : (j : K) → X → Option (Fin (d j))) (hf : ∀ j, Measurable (f j))
        (V : K → Set (E p)) (q : (j : K) → E p → CategoricalParameter (d j))
        (L : (j : K) → ProfileKernel κ (CountChannelCentered (Option (Fin (d j)))) (E m))
        (s : Finset K),
        (∀ j, IsOpen (V j) ∧ j.val ∈ V j ∧ V j ⊆ U) ∧
        (∀ j, ContDiffOn ℝ 2 (fun t => (q j t).val) (V j)) ∧
        (∀ j t, t ∈ V j → (q j t).val = M.partitionCoordinates (f j) (hf j) t) ∧
        (∀ j (t : U), t.val ∈ V j → categoricalLaw (q j t.val) =
          (μ.withDensity (fun x => M.density t.val x)).map (f j)) ∧
        (∀ t ∈ K, ∃ j ∈ s, t ∈ V j) ∧
        (∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
          weightedNorm W (fderiv ℝ ψ t h - 0) ≤ c * (1 + (R : ℝ))) ∧
        (∀ j x, ∀ᵐ z ∂(dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ)))).kernel x,
          weightedNorm W (z - 0) ≤ c * (1 + (R : ℝ))) ∧
        (∀ j t, t ∈ K → t ∈ V j → ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
          profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ))))
            (dpCompactCountInput (q j) (fderiv ℝ (fun u => (q j u).val)) lam t h)
            (quadraticLoss W (fderiv ℝ ψ t h)) ≤ ENNReal.ofReal (C t + ξ)) ∧
        (∀ᶠ n in atTop, ∀ j ∈ s, ∀ t ∈ K, t ∈ V j → ∀ h,
          M.scoreTangentNorm t h ≤ (R : ℝ) →
          let θ := t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h
          θ ∈ U ∧ categoricalLaw (q j θ) =
            (μ.withDensity (fun x => M.density θ x)).map (f j)) ∧
        (∀ e > 0, ∀ᶠ n in atTop, ∀ j ∈ s, ∀ t ∈ K, t ∈ V j → ∀ h,
          M.scoreTangentNorm t h ≤ (R : ℝ) →
          profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ))))
            (dpCompactCompletedCountSample (q j) κ (ε n) (δ n) (b n) a lam t h)
            (fun z => quadraticLoss W
              (ψ (t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h))
              (ψ t + (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) * dpBlockOutputScale a lam) • z)) ≤
            ENNReal.ofReal (dpSigmaSq (b n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C t + ξ + e)) + (e + e ^ 2)))) := by
  obtain ⟨c, hc, hcharts⟩ := M.exists_finiteProfile_partition_charts_with_completed_risk
    hC2 hK hKU hI ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue b ha ha1 hb
    ε δ hε hδ hτ hshare hlambda
  obtain ⟨A, hA, hbound⟩ := M.scoreTangentNorm_uniform_radius hK hKU hI
  obtain ⟨hbtop, _, hσ, _, _⟩ := dpCalibratedEta_block_scale_limits b ha hb ε δ hκ hκ1
    hε hδ hτ hshare hlambda
  have hσpos : ∀ᶠ n in atTop, 0 < Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) := by
    filter_upwards [hbtop.eventually (eventually_gt_atTop 0)] with n hn
    have hnR : 0 < (b n : ℝ) := by exact_mod_cast hn
    apply Real.sqrt_pos.mpr
    unfold dpSigmaSq
    positivity
  refine ⟨c, hc, ?_⟩
  intro R ξ hξ
  obtain ⟨d, f, hf, V, q, L, s, hV, hq, heq, hlaw, hcover, hball, hsupp, hlim, hdom, hrisk⟩ :=
    hcharts R ξ hξ
  refine ⟨d, f, hf, V, q, L, s, hV, hq, heq, hlaw, hcover, hball, hsupp, hlim, hdom, ?_⟩
  intro e he
  have hgap := dpCompact_target_remainder ψ M.open_domain hψ hK hKU W _ hσ hσpos
    (mul_nonneg hA.le R.coe_nonneg) e he
  filter_upwards [hrisk e he, hgap, hσpos] with n hn hrem hnσ
  intro j hj t ht hjt h hh
  have hnorm : ‖h‖ ≤ A * (R : ℝ) :=
    (hbound t ht h).trans (mul_le_mul_of_nonneg_left hh hA.le)
  have htarg : ψ t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) •
      ((Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)))⁻¹ •
        (ψ (t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h) - ψ t)) =
      ψ (t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h) := by
    rw [smul_smul, mul_inv_cancel₀ hnσ.ne', one_smul, add_sub_cancel]
  have hphysical := dpCompact_profile_affine_target_risk_le
    (dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ))))
    (dpCompactCompletedCountSample (q j) κ (ε n) (δ n) (b n) a lam t h) W hW (ψ t)
    ((Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)))⁻¹ •
      (ψ (t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h) - ψ t))
    (fderiv ℝ ψ t h) (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)))
    (dpBlockOutputScale a lam) he.le (hrem t ht h hnorm)
  rw [htarg] at hphysical
  have hl := hn j hj t ht hjt h hh
  apply hphysical.trans
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) ^ 2) *
        (ENNReal.ofReal (1 + e) * ENNReal.ofReal (dpBlockOutputScale a lam ^ 2 * (C t + ξ + e)) +
          ENNReal.ofReal (e + e ^ 2)) :=
      mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hl) le_rfl)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + e),
        ← ENNReal.ofReal_add (by positivity [hC0 t ht]) (by positivity),
        ← ENNReal.ofReal_mul (sq_nonneg _),
        Real.sq_sqrt (by unfold dpSigmaSq; positivity)]

/-- The finite charts are actual releases of the original records: the same
partition mechanisms are globally private at every finite budget and have
uniform actual iid quadratic risk on the original moving score windows.
This proves the finite-λ release assertion of `lem:compact-general-charts`;
the loss here is the chart's linearized target, before two-stage assembly. -/
theorem exists_finiteProfile_partition_releases
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t : U, t.val ∈ K →
      let M₀ := M.toCentralL1 t
      let A := dpAmbientScoreMap M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
        (fderiv ℝ ψ t.val) W ≤ ENNReal.ofReal (C t.val))
    (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ c > 0, ∀ R : ℝ≥0, ∀ ξ > 0,
      ∃ (d : K → ℕ) (f : (j : K) → X → Option (Fin (d j))) (hf : ∀ j, Measurable (f j))
        (V : K → Set (E p)) (q : (j : K) → E p → CategoricalParameter (d j))
        (L : (j : K) → ProfileKernel κ (CountChannelCentered (Option (Fin (d j)))) (E m))
        (s : Finset K),
        (∀ j, IsOpen (V j) ∧ j.val ∈ V j ∧ V j ⊆ U) ∧
        (∀ t ∈ K, ∃ j ∈ s, t ∈ V j) ∧
        (∀ j x, ∀ᵐ z ∂(dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ)))).kernel x,
          weightedNorm W (z - 0) ≤ c * (1 + (R : ℝ))) ∧
        (∀ j n t, IsApproxDP
          (dpCompactPartitionRelease (n := b n) (L j) (q j t) (f j) (hf j)
            (ε n) (δ n) W (c * (1 + (R : ℝ)))) (ε n) (δ n)) ∧
        (∀ e > 0, ∀ᶠ n in atTop, ∀ j ∈ s, ∀ t ∈ K, t ∈ V j → ∀ h,
          M.scoreTangentNorm t h ≤ (R : ℝ) →
          let θ := t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h
          θ ∈ U ∧ quadraticRisk
            (dpCompactPartitionRelease (n := b n) (L j) (q j t) (f j) (hf j)
              (ε n) (δ n) W (c * (1 + (R : ℝ))))
            (iidLaw (μ.withDensity (fun x => M.density θ x)) (b n)) W (fderiv ℝ ψ t h)
            ≤ ENNReal.ofReal (C t + ξ + e)) := by
  obtain ⟨c, hc, hcharts⟩ := M.exists_finiteProfile_partition_charts_with_sample_risk
    hC2 hK hKU hI ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue b hb ε δ hε hδ hτ hshare hlambda
  refine ⟨c, hc, ?_⟩
  intro R ξ hξ
  obtain ⟨d, f, hf, V, q, L, s, hV, _, _, _, hcover, _, hsupp, _, hvalid, hrisk⟩ :=
    hcharts R ξ hξ
  refine ⟨d, f, hf, V, q, L, s, hV, hcover, hsupp, ?_, ?_⟩
  · intro j n t
    exact dpCompactPartitionRelease_isApproxDP (L j) (q j t) (f j) (hf j)
      hκ hκ1 (hε n) (hδ n) W _
  · intro e he
    filter_upwards [hvalid, hrisk e he] with n hn hnR j hj t ht htV h hh
    obtain ⟨hθ, hP⟩ := hn j hj t ht htV h hh
    haveI := M.probability ⟨_, hθ⟩
    refine ⟨hθ, ?_⟩
    rw [dpCompactPartitionRelease_quadraticRisk (L j) (q j) (f j) (hf j)
      (ε n) (δ n) t h _ hP.symm W _ (fderiv ℝ ψ t h)]
    exact hnR j hj t ht htV h hh

end FormalDP.C1DensityScoreModel

namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p m : ℕ}
  {U : Set (E p)} (M : DQMDensityModel μ U)

/-- General-model finite-λ charts expressed directly with the same DQM
model and `allRegimeEfficiencyConstant` used by local efficiency. The
benchmark equality identifies the actual constant; no partition, kernel,
output limit, or risk certificate is supplied. -/
theorem exists_compact_finiteProfile_partition_releases
    (hC2 : ContDiffOn ℝ 2 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hCeq : ∀ t : U, t.val ∈ K →
      M.allRegimeEfficiencyConstant t κ lam (fderiv ℝ ψ t.val) W = ENNReal.ofReal (C t.val))
    (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ c > 0, ∀ R : ℝ≥0, ∀ ξ > 0,
      ∃ (d : K → ℕ) (f : (j : K) → X → Option (Fin (d j))) (hf : ∀ j, Measurable (f j))
        (V : K → Set (E p)) (q : (j : K) → E p → CategoricalParameter (d j))
        (L : (j : K) → ProfileKernel κ (CountChannelCentered (Option (Fin (d j)))) (E m))
        (s : Finset K),
        (∀ j, IsOpen (V j) ∧ j.val ∈ V j ∧ V j ⊆ U) ∧
        (∀ t ∈ K, ∃ j ∈ s, t ∈ V j) ∧
        (∀ j x, ∀ᵐ z ∂(dpCompactProjectedKernel (L j) W (c * (1 + (R : ℝ)))).kernel x,
          weightedNorm W (z - 0) ≤ c * (1 + (R : ℝ))) ∧
        (∀ j n t, IsApproxDP
          (dpCompactPartitionRelease (n := b n) (L j) (q j t) (f j) (hf j)
            (ε n) (δ n) W (c * (1 + (R : ℝ)))) (ε n) (δ n)) ∧
        (∀ e > 0, ∀ᶠ n in atTop, ∀ j ∈ s, ∀ t ∈ K, t ∈ V j → ∀ h,
          (‖fderiv ℝ M.densityL1Map t h‖ / 2) ≤ (R : ℝ) →
          let θ := t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h
          θ ∈ U ∧ quadraticRisk
            (dpCompactPartitionRelease (n := b n) (L j) (q j t) (f j) (hf j)
              (ε n) (δ n) W (c * (1 + (R : ℝ))))
            (iidLaw (μ.withDensity (fun x => M.density θ x)) (b n)) W (fderiv ℝ ψ t h)
            ≤ ENNReal.ofReal (C t + ξ + e)) := by
  let N := M.toC1DensityScoreModel (hC2.of_le (by norm_num))
  apply N.exists_finiteProfile_partition_releases hC2 hK hKU hI ψ hψ W hW hκ hκ1 lam
    C hC hC0 _ b hb ε δ hε hδ hτ hshare hlambda
  intro t ht
  rw [← hCeq t ht, allRegimeEfficiencyConstant_coe]
  rfl

end FormalDP.DQMDensityModel
