import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactSamplingRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactPilot
import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactRisk

/-!
# Compact finite-alphabet attainment at the sampling endpoint

The sampling branch of `thm:compact-finite-alphabet-efficiency` uses one
actual model-derived estimator with a negligible private pilot block.
Both compact risk upper bounds and their full-mechanism minimax upper
bounds follow from its uniform full-sample physical risk.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {d p m : ℕ} {κ : ℝ}

set_option maxHeartbeats 1200000 in
/-- The sampling endpoint has one actual original-budget private estimator
sequence with uniform compact risk at the model's efficient covariance.
The negligible pilot block, its fourth-moment rate and the main release are
all constructed internally, preserving the original full-sample scale.
The sampling construction uses one prescribed anchor in both the pilot
and the final output at every zero-calibration index. Positive-scale releases
and the actual asymptotic pilot bound are preserved. -/
theorem exists_dpCompact_sampling_uniform_upper_with_zeroCalibration
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 2 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 2 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) (anchor : K) :
    ∃ Est : (n : ℕ) → EstimatorKernel (Option (Fin d)) n m,
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      (∀ n, dpCalibratedEta κ (ε n) (δ n) = 0 →
        Est n = Mechanism.deterministic (fun _ => ψ anchor.val) measurable_const) ∧
      ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
        mechanismRisk (Est n) (iidLaw (categoricalLaw (q θ.val)) n)
            (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) *
            (Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ θ θ) + e)) := by
  classical
  have hq1 : ContDiffOn ℝ 1 (fun t => (q t).val) U := hq.of_le (by norm_num)
  have hψ1 : ContDiffOn ℝ 1 ψ U := hψ.of_le (by norm_num)
  obtain ⟨b, hble, _, _, hfrac, rawPilot, hrawPrivate, hrawMom⟩ :=
    exists_dpCompact_categorical_pilot_negligible q hK hne (hq.continuousOn.mono hKU)
      Linv hinv ε δ hκ hκ1 hε hδ hγ0 hτ hshare
  have hη := dpCompact_calibratedEta_eventually_ne_zero ε δ hκ hκ1 hε hδ hγ0 hτ hshare
  let pilot := fun n => dpCompactZeroScale (dpCalibratedEta κ (ε n) (δ n)) anchor (rawPilot n)
  have hprivate (n : ℕ) : IsApproxDP (pilot n) (ε n) (δ n) :=
    dpCompactZeroScale_isApproxDP _ _ _ (hε n) (hδ n) (hrawPrivate n)
  have hmom : ∀ e > 0, ∀ᶠ n in atTop,
      (⨆ θ : K, mechanismRisk (pilot n) (iidLaw (categoricalLaw (q θ.val)) (b n))
        (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * e) := by
    intro e he
    filter_upwards [hrawMom e he, hη] with n hn hηn
    simpa only [pilot, dpCompactZeroScale_of_ne_zero hηn] using hn
  let c := fun n => n - b n
  have hcfrac : Tendsto (fun n => (c n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    dpRemainingBlock_fraction_tendsto b hble hfrac
  obtain ⟨hctop, hctau⟩ := dpBlock_resources_tendsto c zero_lt_one hcfrac ε δ hτ
  let η := fun n => dpCalibratedEta κ (ε n) (δ n)
  let E := fun n => dpCompactModelSamplingEstimator (n₂ := c n) q ψ hU hKU hq1 hψ1 hfull
    (pilot n) κ (η n)
  have hsize (n : ℕ) : b n + c n = n := Nat.add_sub_of_le (hble n)
  let Est := fun n => dpCompactZeroScale (dpCalibratedEta κ (ε n) (δ n))
    (ψ anchor.val) ((E n).castSize (hsize n))
  refine ⟨Est, ?_, (fun n hn => by simp [Est, hn, dpCompactZeroScale]), ?_⟩
  · intro n
    apply dpCompactZeroScale_isApproxDP _ _ _ (hε n) (hδ n)
    exact (E n).castSize_isApproxDP _
      (dpCompactModelSamplingEstimator_isApproxDP q ψ hU hKU hq1 hψ1 hfull
        (pilot n) hκ hκ1 (hε n) (hδ n) (hprivate n))
  obtain ⟨D, hD, V, hV, hbound⟩ :=
    dpCompactModelSamplingEstimator_risk_le q ψ hU hK hKU hq hψ hfull W hW κ
  let C : K → ℝ := fun θ => Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ θ θ)
  have hC : Continuous C := (continuous_const.matrix_mul
    ((dpCompactModelSamplingCovariance_continuous q ψ hU hKU hq1 hψ1 hfull).comp
      (continuous_id.prodMk continuous_id))).matrix_trace
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B0, hCB⟩ := isCompact_univ.exists_bound_of_continuousOn hC.continuousOn
  let B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  have hC0 (θ : K) : 0 ≤ C θ := dpCompactModelSamplingCovariance_trace_nonneg q ψ W hW θ θ
  have hCB' (θ : K) : C θ ≤ B :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      (hCB θ (mem_univ θ)).trans (le_max_left B0 0))
  let s := fun n => dpSigmaSq n (ε n) (δ n)
  let u := fun n => (c n : ℝ)⁻¹
  let v := fun n => (((c n : ℝ) * η n)⁻¹) ^ 2
  let r := fun n => u n / s n
  let w := fun n => v n / s n
  obtain ⟨hr, hw⟩ := dpBlock_samplingRiskWeights c zero_lt_one hcfrac ε δ
    hκ hκ1 hε hδ hγ0 hτ hshare hlambda
  change Tendsto r atTop (𝓝 ((1 : ℝ)⁻¹)) at hr
  simp only [inv_one] at hr
  change Tendsto w atTop (𝓝 0) at hw
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hctop)
  have hdev : Tendsto (fun n => |r n - 1| * B) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul] using
      ((hr.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).mul_const B
  have hnoise : Tendsto (fun n => w n * V) atTop (𝓝 0) := by
    simpa only [zero_mul] using hw.mul_const V
  have hscale := dpPilot_calibratedScale_eventually c ε δ hκ hκ1 hε hδ hctop hγ0 hctau hshare
  intro e he
  obtain ⟨A, hA, hboundA⟩ := hbound (e / 8) (by positivity)
  let G := A + D + 1
  have hG : 0 < G := by dsimp [G]; linarith
  let ξ := e / (4 * G)
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hg : Tendsto (fun n => u n * A + D) atTop (𝓝 D) := by
    simpa only [zero_mul, zero_add] using (hu.mul_const A).add_const D
  filter_upwards [hmom ξ hξ, hdev.eventually (eventually_lt_nhds (by positivity : 0 < e / 4)),
    hnoise.eventually (eventually_lt_nhds (by positivity : 0 < e / 4)),
    hr.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)),
    hg.eventually (eventually_lt_nhds (show D < G by dsimp [G]; linarith)),
    hscale, eventually_gt_atTop (0 : ℕ)] with n hn hdevn hnoisen hrn hgn hscalen hnpos
  intro θ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hs : 0 < s n := by dsimp [s]; unfold dpSigmaSq; positivity
  have hu0 : 0 ≤ u n := by dsimp [u]; positivity
  have hv0 : 0 ≤ v n := sq_nonneg _
  have hg0 : 0 ≤ u n * A + D := by positivity
  have hpilot : mechanismRisk (pilot n) (iidLaw (categoricalLaw (q θ.val)) (b n))
      (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)) ≤ ENNReal.ofReal (s n * ξ) :=
    (le_iSup (fun θ : K => mechanismRisk (pilot n)
      (iidLaw (categoricalLaw (q θ.val)) (b n))
      (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) θ).trans hn
  have hmain := hboundA (b n) (c n) (pilot n) (η n) hscalen.2.1.ne' θ θ.property
  change mechanismRisk (E n) (iidLaw (categoricalLaw (q θ.val)) (b n + c n))
      (quadraticLoss W (ψ θ.val)) ≤
    ENNReal.ofReal (u n * (C θ + e / 8)) + ENNReal.ofReal (v n * V) +
      ENNReal.ofReal (u n * A + D) * _ at hmain
  have hcov : r n * (C θ + e / 8) ≤ C θ + e / 2 := by
    have hh := mul_le_mul_of_nonneg_right (le_abs_self (r n - 1)) (hC0 θ)
    have hb' := mul_le_mul_of_nonneg_left (hCB' θ) (abs_nonneg (r n - 1))
    have hr' := mul_le_mul_of_nonneg_right hrn.le (show 0 ≤ e / 8 by positivity)
    nlinarith
  have hbias : (u n * A + D) * ξ ≤ e / 4 := by
    have hh := mul_le_mul_of_nonneg_right hgn.le hξ.le
    have heq : G * ξ = e / 4 := by dsimp [ξ]; field_simp
    rwa [heq] at hh
  have hnum : u n * (C θ + e / 8) + v n * V + (u n * A + D) * (s n * ξ) ≤
      s n * (C θ + e) := by
    have hh : r n * (C θ + e / 8) + w n * V + (u n * A + D) * ξ ≤ C θ + e := by
      linarith [hcov, hnoisen.le, hbias]
    have hh' := mul_le_mul_of_nonneg_left hh hs.le
    dsimp [r, w] at hh'
    field_simp [hs.ne'] at hh' ⊢
    nlinarith
  have hηn : dpCalibratedEta κ (ε n) (δ n) ≠ 0 := by
    intro he
    have hp := hscalen.2.1
    change 0 < (c n : ℝ) * dpCalibratedEta κ (ε n) (δ n) at hp
    rw [he, mul_zero] at hp
    exact lt_irrefl 0 hp
  change mechanismRisk (dpCompactZeroScale _ _ ((E n).castSize (hsize n))) _ _ ≤ _
  rw [dpCompactZeroScale_of_ne_zero hηn]
  rw [Mechanism.castSize_iidRisk]
  calc
    _ ≤ ENNReal.ofReal (u n * (C θ + e / 8)) + ENNReal.ofReal (v n * V) +
        ENNReal.ofReal (u n * A + D) * ENNReal.ofReal (s n * ξ) :=
      hmain.trans (add_le_add le_rfl (mul_le_mul' le_rfl hpilot))
    _ = ENNReal.ofReal (u n * (C θ + e / 8) + v n * V + (u n * A + D) * (s n * ξ)) := by
      have hCθ := hC0 θ
      rw [← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hnum

/-- The compact sampling upper bound with its original public signature. -/
theorem exists_dpCompact_sampling_uniform_upper
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 2 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 2 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ∃ Est : (n : ℕ) → EstimatorKernel (Option (Fin d)) n m,
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
        mechanismRisk (Est n) (iidLaw (categoricalLaw (q θ.val)) n)
            (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) *
            (Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ θ θ) + e)) := by
  classical
  let anchor : K := ⟨hne.choose, hne.choose_spec⟩
  obtain ⟨Est, hp, _, hr⟩ :=
    exists_dpCompact_sampling_uniform_upper_with_zeroCalibration q ψ hU hK hne hKU hq hψ
      Linv hinv hfull hκ hκ1 W hW ε δ hε hδ hγ0 hτ hshare hlambda anchor
  exact ⟨Est, hp, hr⟩

/-- The same sampling estimator attains both compact upper bounds. The benchmark
must equal the model efficient covariance, and positivity is used only for
relative normalization. -/
theorem exists_dpCompact_sampling_maxRisk_upper
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 2 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 2 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ}
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t ∈ K, C t =
      Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ t t))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel (Option (Fin d)) n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        (∀ e > 0, ∀ᶠ n in atTop,
          dpCompactRelativeMaxRisk (fun θ => categoricalLaw (q θ)) ψ K C W n (ε n) (δ n)
            (Est n) ≤ ENNReal.ofReal (1 + e)) ∧
        (∀ e > 0, ∀ᶠ n in atTop,
          ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
            worstCaseQuadraticRisk (fun θ => categoricalLaw (q θ)) ψ (Est n) W K ≤
              ENNReal.ofReal (C θmax + e)) := by
  obtain ⟨Est, hprivate, hupper0⟩ := exists_dpCompact_sampling_uniform_upper q ψ hU hK hne hKU
    hq hψ Linv hinv hfull hκ hκ1 W hW ε δ hε hδ hγ0 hτ hshare hlambda
  have hupper (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop, ∀ θ : K,
      mechanismRisk (Est n) (iidLaw (categoricalLaw (q θ.val)) n)
        (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e)) := by
    filter_upwards [hupper0 e he] with n hn
    intro θ
    simpa only [← hCeq θ θ.property] using hn θ
  obtain ⟨θmin, hminK, hmin⟩ := hK.exists_isMinOn hne hC
  obtain ⟨θmax, hmaxK, hmax⟩ := hK.exists_isMaxOn hne hC
  refine ⟨θmax, hmaxK, hmax, Est, hprivate, ?_, ?_⟩
  · intro e he
    filter_upwards [hupper (e * C θmin) (mul_pos he (hCpos θmin hminK)),
      eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    have hs : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      unfold dpSigmaSq; positivity
    apply dpCompactRelativeMaxRisk_le_of_pointwise _ ψ K C W (Est n) hs hCpos
    intro θ hθ
    apply (hn ⟨θ, hθ⟩).trans
    apply ENNReal.ofReal_le_ofReal
    have hi := mul_le_mul_of_nonneg_left (hmin hθ) he.le
    nlinarith
  · intro e he
    filter_upwards [hupper e he, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    have hs : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      unfold dpSigmaSq; positivity
    apply dpCompact_scaled_maxRisk_le_of_pointwise _ ψ K W (Est n) hs
    intro θ hθ
    exact (hn ⟨θ, hθ⟩).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (add_le_add (hmax hθ) le_rfl) hs.le))

/-- Sampling-endpoint upper bounds for both compact minimax criteria, attained by the
same sequence of original-budget private estimators. No risk finiteness is
assumed, and the suprema over the compact set precede the sample limit.
These are the upper halves of `eq:compact-finite-relative-risk` and
`eq:compact-finite-minimax-risk`. -/
theorem exists_dpCompact_sampling_limsup_upper
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 2 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 2 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ}
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t ∈ K, C t =
      Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ t t))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel (Option (Fin d)) n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        (limsup (fun n => dpCompactRelativeMaxRisk (fun θ => categoricalLaw (q θ))
          ψ K C W n (ε n) (δ n) (Est n)) atTop ≤ 1) ∧
        (limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => categoricalLaw (q θ)) ψ (Est n) W K) atTop ≤
            ENNReal.ofReal (C θmax)) ∧
        (limsup (fun n => dpCompactRelativeMinimaxRisk (fun θ => categoricalLaw (q θ))
          ψ K C W n (ε n) (δ n)) atTop ≤ 1) ∧
        (limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W K) atTop ≤
            ENNReal.ofReal (C θmax)) := by
  obtain ⟨θmax, hmaxK, hmax, Est, hprivate, hrelative, habsolute⟩ :=
    exists_dpCompact_sampling_maxRisk_upper q ψ hU hK hne hKU hq hψ Linv hinv hfull
      hκ hκ1 W hW C hC hCpos hCeq ε δ hε hδ hγ0 hτ hshare hlambda
  have hlim {r : ℕ → ℝ≥0∞} {D : ℝ}
      (h : ∀ e > 0, ∀ᶠ n in atTop, r n ≤ ENNReal.ofReal (D + e)) :
      limsup r atTop ≤ ENNReal.ofReal D := by
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (D + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal D)) := by
      apply ENNReal.continuous_ofReal.tendsto D |>.comp
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add D
    exact ge_of_tendsto ht (Eventually.of_forall fun k =>
      limsup_le_of_le (by isBoundedDefault) (h _ (by positivity)))
  have hrel : limsup (fun n => dpCompactRelativeMaxRisk (fun θ => categoricalLaw (q θ))
      ψ K C W n (ε n) (δ n) (Est n)) atTop ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using hlim hrelative
  have habs := hlim habsolute
  refine ⟨θmax, hmaxK, hmax, Est, hprivate, hrel, habs, ?_, ?_⟩
  · apply le_trans (limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)) hrel
    exact Eventually.of_forall fun n => iInf_le_of_le ⟨Est n, hprivate n⟩ le_rfl
  · apply le_trans (limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)) habs
    exact Eventually.of_forall fun n => mul_le_mul_right
      (approxDPMinimaxRisk_le (fun θ => categoricalLaw (q θ)) ψ (Est n) (hprivate n) W K) _


end FormalDP
