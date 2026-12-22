import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactGeneralSamplingRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactPilot
import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactRisk

/-!
# Compact general-model sampling attainment

The actual full-sample upper construction in the sampling branch of
`thm:compact-general-efficiency`. A negligible private pilot and a common
atlas-tolerance schedule control the complete original-record risk. The
same sequence gives the relative and absolute compact upper bounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace FormalDP.C1DensityScoreModel
variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  {μ : Measure X} {p m d : ℕ} {U : Set (E p)} (M : C1DensityScoreModel μ U)

set_option maxHeartbeats 1200000 in
/-- The same full-sample estimator attains the compact sampling upper bound
at each fixed atlas tolerance. Its pilot and block sizes are constructed.
The sampling construction uses one prescribed anchor in both the pilot
and the final output at every zero-calibration index. Positive-scale releases
and the actual asymptotic pilot bound are preserved. -/
theorem exists_compact_sampling_fixedTolerance_upper_with_zeroCalibration
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K → PositiveDefinite (fisherInformation (M.score θ)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ θ ∈ K, 0 ≤ C θ)
    (hCeq : ∀ θ : U, θ.val ∈ K → C θ.val = Matrix.trace (operatorMatrix m W *
      rectangularOperatorMatrix (fderiv ℝ ψ θ.val) *
      (operatorMatrix p (fisherInformation (M.score θ)))⁻¹ *
      (rectangularOperatorMatrix (fderiv ℝ ψ θ.val)).transpose))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    {ξ : ℝ} (hξ : 0 < ξ) (anchor : K) :
    ∃ Est : (n : ℕ) → EstimatorKernel X n m,
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      (∀ n, dpCalibratedEta κ (ε n) (δ n) = 0 →
        Est n = Mechanism.deterministic (fun _ => ψ anchor.val) measurable_const) ∧
      ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
        mechanismRisk (Est n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
            (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + ξ + e)) := by
  classical
  obtain ⟨F, hF, D, hD, V, hV, hbound⟩ := M.exists_compact_sampling_risk_family
    hC2 ψ hψ W hW hK hKU hI hκ hκ1 C hC hCeq hξ
  obtain ⟨b, hble, _, _, hfrac, rawPilot, hrawPrivate, hrawMom⟩ :=
    exists_dpCompact_pilot_negligible_of_bounded (fun θ => μ.withDensity (fun x => M.density θ x))
      Φ hΦ hΦbound hK hne (fun θ hθ => M.probability ⟨θ, hKU hθ⟩) hΦcont Linv hinv
      ε δ hκ hκ1 hε hδ hγ0 hτ hshare
  have hη := dpCompact_calibratedEta_eventually_ne_zero ε δ hκ hκ1 hε hδ hγ0 hτ hshare
  let pilot := fun n => dpCompactZeroScale (dpCalibratedEta κ (ε n) (δ n)) anchor (rawPilot n)
  have hprivate (n : ℕ) : IsApproxDP (pilot n) (ε n) (δ n) :=
    dpCompactZeroScale_isApproxDP _ _ _ (hε n) (hδ n) (hrawPrivate n)
  have hmom : ∀ e > 0, ∀ᶠ n in atTop,
      (⨆ θ : K, mechanismRisk (pilot n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (b n))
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
  let E := fun n => F (b n) (c n) (pilot n) (ε n) (δ n)
  have hsize (n : ℕ) : b n + c n = n := Nat.add_sub_of_le (hble n)
  let Est := fun n => dpCompactZeroScale (dpCalibratedEta κ (ε n) (δ n))
    (ψ anchor.val) ((E n).castSize (hsize n))
  refine ⟨Est, ?_, (fun n hn => by simp [Est, hn, dpCompactZeroScale]), ?_⟩
  · intro n
    apply dpCompactZeroScale_isApproxDP _ _ _ (hε n) (hδ n)
    exact (E n).castSize_isApproxDP _
      (hF (b n) (c n) (pilot n) (ε n) (δ n) (hε n) (hδ n) (hprivate n))
  let Cbar : K → ℝ := fun θ => C θ.val + ξ
  have hCbar : Continuous Cbar := hC.restrict.add continuous_const
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B0, hCB⟩ := isCompact_univ.exists_bound_of_continuousOn hCbar.continuousOn
  let B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  have hCbar0 (θ : K) : 0 ≤ Cbar θ := add_nonneg (hC0 θ θ.property) hξ.le
  have hCB' (θ : K) : Cbar θ ≤ B :=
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
  let ζ := e / (4 * G)
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hg : Tendsto (fun n => u n * A + D) atTop (𝓝 D) := by
    simpa only [zero_mul, zero_add] using (hu.mul_const A).add_const D
  filter_upwards [hmom ζ hζ, hdev.eventually (eventually_lt_nhds (by positivity : 0 < e / 4)),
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
  have hpilot : mechanismRisk (pilot n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (b n))
      (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)) ≤ ENNReal.ofReal (s n * ζ) :=
    (le_iSup (fun θ : K => mechanismRisk (pilot n)
      (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (b n))
      (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) θ).trans hn
  have hmain := hboundA (b n) (c n) (pilot n) (ε n) (δ n) hscalen.2.1.ne' θ
  change mechanismRisk (E n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (b n + c n))
      (quadraticLoss W (ψ θ.val)) ≤
    ENNReal.ofReal (u n * (Cbar θ + e / 8)) + ENNReal.ofReal (v n * V) +
      ENNReal.ofReal (u n * A + D) * _ at hmain
  have hcov : r n * (Cbar θ + e / 8) ≤ Cbar θ + e / 2 := by
    have hh := mul_le_mul_of_nonneg_right (le_abs_self (r n - 1)) (hCbar0 θ)
    have hb' := mul_le_mul_of_nonneg_left (hCB' θ) (abs_nonneg (r n - 1))
    have hr' := mul_le_mul_of_nonneg_right hrn.le (show 0 ≤ e / 8 by positivity)
    nlinarith
  have hbias : (u n * A + D) * ζ ≤ e / 4 := by
    have hh := mul_le_mul_of_nonneg_right hgn.le hζ.le
    have heq : G * ζ = e / 4 := by dsimp [ζ]; field_simp
    rwa [heq] at hh
  have hnum : u n * (Cbar θ + e / 8) + v n * V + (u n * A + D) * (s n * ζ) ≤
      s n * (Cbar θ + e) := by
    have hh : r n * (Cbar θ + e / 8) + w n * V + (u n * A + D) * ζ ≤ Cbar θ + e := by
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
    _ ≤ ENNReal.ofReal (u n * (Cbar θ + e / 8)) + ENNReal.ofReal (v n * V) +
        ENNReal.ofReal (u n * A + D) * ENNReal.ofReal (s n * ζ) :=
      hmain.trans (add_le_add le_rfl (mul_le_mul' le_rfl hpilot))
    _ = ENNReal.ofReal (u n * (Cbar θ + e / 8) + v n * V + (u n * A + D) * (s n * ζ)) := by
      have hCθ := hCbar0 θ
      rw [← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hnum

/-- The compact sampling upper bound with its original public signature. -/
theorem exists_compact_sampling_fixedTolerance_upper
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K → PositiveDefinite (fisherInformation (M.score θ)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ θ ∈ K, 0 ≤ C θ)
    (hCeq : ∀ θ : U, θ.val ∈ K → C θ.val = Matrix.trace (operatorMatrix m W *
      rectangularOperatorMatrix (fderiv ℝ ψ θ.val) *
      (operatorMatrix p (fisherInformation (M.score θ)))⁻¹ *
      (rectangularOperatorMatrix (fderiv ℝ ψ θ.val)).transpose))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ Est : (n : ℕ) → EstimatorKernel X n m,
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
        mechanismRisk (Est n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
            (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + ξ + e)) := by
  classical
  let anchor : K := ⟨hne.choose, hne.choose_spec⟩
  obtain ⟨Est, hp, _, hr⟩ :=
    M.exists_compact_sampling_fixedTolerance_upper_with_zeroCalibration hC2 hK hne hKU hI ψ hψ W hW
      hκ hκ1 C hC hC0 hCeq Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare hlambda hξ anchor
  exact ⟨Est, hp, hr⟩

/-- One common atlas-tolerance schedule gives the actual n-record compact
sampling upper bound. The estimator is chosen before the final tolerance. -/
theorem exists_compact_sampling_uniform_upper_with_zeroCalibration
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K → PositiveDefinite (fisherInformation (M.score θ)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ θ ∈ K, 0 ≤ C θ)
    (hCeq : ∀ θ : U, θ.val ∈ K → C θ.val = Matrix.trace (operatorMatrix m W *
      rectangularOperatorMatrix (fderiv ℝ ψ θ.val) *
      (operatorMatrix p (fisherInformation (M.score θ)))⁻¹ *
      (rectangularOperatorMatrix (fderiv ℝ ψ θ.val)).transpose))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (anchor : K) :
    ∃ Est : (n : ℕ) → EstimatorKernel X n m,
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      (∀ n, dpCalibratedEta κ (ε n) (δ n) = 0 →
        Est n = Mechanism.deterministic (fun _ => ψ anchor.val) measurable_const) ∧
      ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
        mechanismRisk (Est n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
            (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e)) := by
  classical
  let v : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hv (k : ℕ) : 0 < v k := by dsimp [v]; positivity
  have hvt : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfixed (k : ℕ) := M.exists_compact_sampling_fixedTolerance_upper_with_zeroCalibration hC2 hK hne hKU hI
    ψ hψ W hW hκ hκ1 C hC hC0 hCeq Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ
    hγ0 hτ hshare hlambda (hv k) anchor
  choose Est hprivate hzero hupper using hfixed
  have hstage (k : ℕ) : ∀ᶠ n in atTop, ∀ θ : K,
      mechanismRisk (Est k n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
        (quadraticLoss W (ψ θ.val)) ≤
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + (v k + v k))) := by
    simpa only [add_assoc] using hupper k (v k) (hv k)
  obtain ⟨k, hk, hdiag⟩ := exists_eventual_diagonal
    (fun k n => ∀ θ : K,
      mechanismRisk (Est k n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
        (quadraticLoss W (ψ θ.val)) ≤
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + (v k + v k)))) hstage
  refine ⟨fun n => Est (k n) n, fun n => hprivate (k n) n, fun n hn => hzero (k n) n hn, ?_⟩
  have herr : Tendsto (fun n => v (k n) + v (k n)) atTop (𝓝 0) := by
    simpa only [zero_add, Function.comp_def] using (hvt.add hvt).comp hk
  intro e he
  filter_upwards [hdiag, herr.eventually (eventually_lt_nhds he)] with n hn hen
  intro θ
  exact (hn θ).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hen.le) (by unfold dpSigmaSq; positivity)))

/-- The original signature projects from the same prescribed-anchor construction. -/
theorem exists_compact_sampling_uniform_upper
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K → PositiveDefinite (fisherInformation (M.score θ)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ θ ∈ K, 0 ≤ C θ)
    (hCeq : ∀ θ : U, θ.val ∈ K → C θ.val = Matrix.trace (operatorMatrix m W *
      rectangularOperatorMatrix (fderiv ℝ ψ θ.val) *
      (operatorMatrix p (fisherInformation (M.score θ)))⁻¹ *
      (rectangularOperatorMatrix (fderiv ℝ ψ θ.val)).transpose))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    :
    ∃ Est : (n : ℕ) → EstimatorKernel X n m,
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
        mechanismRisk (Est n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
            (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e)) := by
  classical
  let anchor : K := ⟨hne.choose, hne.choose_spec⟩
  obtain ⟨Est, hp, _, hr⟩ :=
    M.exists_compact_sampling_uniform_upper_with_zeroCalibration hC2 hK hne hKU hI ψ hψ W hW
      hκ hκ1 C hC hC0 hCeq Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare hlambda anchor
  exact ⟨Est, hp, hr⟩

/-- Relative and absolute compact upper bounds attained by the same sampling
estimator sequence, with positivity needed only for relative risk. -/
theorem exists_compact_sampling_maxRisk_upper
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ θ : U, θ.val ∈ K → C θ.val = Matrix.trace (operatorMatrix m W *
      rectangularOperatorMatrix (fderiv ℝ ψ θ.val) *
      (operatorMatrix p (fisherInformation (M.score θ)))⁻¹ *
      (rectangularOperatorMatrix (fderiv ℝ ψ θ.val)).transpose))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel X n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        (∀ e > 0, ∀ᶠ n in atTop,
          dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ K C W n (ε n) (δ n)
            (Est n) ≤ ENNReal.ofReal (1 + e)) ∧
        (∀ e > 0, ∀ᶠ n in atTop,
          ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
            worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) W K ≤
              ENNReal.ofReal (C θmax + e)) := by
  obtain ⟨Est, hprivate, hupper⟩ := M.exists_compact_sampling_uniform_upper
    hC2 hK hne hKU hI ψ hψ W hW hκ hκ1 C hC (fun t ht => (hCpos t ht).le)
    hCeq Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare hlambda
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

/-- Relative and absolute limsup bounds for the same actual estimator and
for the infimum over all globally private mechanisms. -/
theorem exists_compact_sampling_limsup_upper
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ θ : U, θ.val ∈ K → C θ.val = Matrix.trace (operatorMatrix m W *
      rectangularOperatorMatrix (fderiv ℝ ψ θ.val) *
      (operatorMatrix p (fisherInformation (M.score θ)))⁻¹ *
      (rectangularOperatorMatrix (fderiv ℝ ψ θ.val)).transpose))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel X n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        (limsup (fun n => dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n) (Est n)) atTop ≤ 1) ∧
        (limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) W K) atTop ≤
            ENNReal.ofReal (C θmax)) ∧
        (limsup (fun n => dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n)) atTop ≤ 1) ∧
        (limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ε n) (δ n) W K) atTop ≤
            ENNReal.ofReal (C θmax)) := by
  obtain ⟨θmax, hmaxK, hmax, Est, hprivate, hrelative, habsolute⟩ :=
    M.exists_compact_sampling_maxRisk_upper hC2 hK hne hKU hI ψ hψ W hW hκ hκ1 C hC hCpos
      hCeq Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hγ0 hτ hshare hlambda
  have hlim {r : ℕ → ℝ≥0∞} {D : ℝ}
      (h : ∀ e > 0, ∀ᶠ n in atTop, r n ≤ ENNReal.ofReal (D + e)) :
      limsup r atTop ≤ ENNReal.ofReal D := by
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (D + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal D)) := by
      apply ENNReal.continuous_ofReal.tendsto D |>.comp
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add D
    exact ge_of_tendsto ht (Eventually.of_forall fun k =>
      limsup_le_of_le (by isBoundedDefault) (h _ (by positivity)))
  have hrel : limsup (fun n => dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
      ψ K C W n (ε n) (δ n) (Est n)) atTop ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using hlim hrelative
  have habs := hlim habsolute
  refine ⟨θmax, hmaxK, hmax, Est, hprivate, hrel, habs, ?_, ?_⟩
  · apply le_trans (limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)) hrel
    exact Eventually.of_forall fun n => iInf_le_of_le ⟨Est n, hprivate n⟩ le_rfl
  · apply le_trans (limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)) habs
    exact Eventually.of_forall fun n => mul_le_mul_right
      (approxDPMinimaxRisk_le (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) (hprivate n) W K) _

end FormalDP.C1DensityScoreModel
