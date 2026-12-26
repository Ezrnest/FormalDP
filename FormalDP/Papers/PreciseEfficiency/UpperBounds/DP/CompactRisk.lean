import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactRelease
import FormalDP.Analysis.LocalInverse

/-!
# Risk of the Gaussian-completed compact DP estimator

The fixed-chart risk transfer and localization remainder used in the finite
λ proof of `thm:compact-finite-alphabet-efficiency`. The count input, noise,
pilot law and output kernel are those of the actual two-block mechanism.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace
namespace FormalDP

variable {d p m : ℕ} {κ : ℝ}

/-- A common Euclidean localization radius controls the manuscript's original
half-L¹ chart radius. This upper bound uses continuity of the probability
derivative, whereas full rank is used for the opposite window inclusion. -/
theorem dpCompact_count_derivative_bound (q : E p → CategoricalParameter d)
    {U K : Set (E p)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B > 0, ∀ t ∈ K, ∀ h : E p,
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖ ≤ B * ‖h‖ := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((hq.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  have hzero : countStateCenteredEmbedding (0 : E d) = 0 := by
    apply Subtype.ext
    funext i
    cases i <;> simp [countStateCenteredEmbedding]
  refine ⟨(d : ℝ) * max D 0 + 1, by positivity, ?_⟩
  intro t ht h
  have he := (countStateCenteredEmbedding_lipschitz (d := d)).dist_le_mul
    (fderiv ℝ (fun t => (q t).val) t h) 0
  rw [hzero, dist_zero_right, dist_zero_right] at he
  have hd : ‖fderiv ℝ (fun t => (q t).val) t h‖ ≤ max D 0 * ‖h‖ :=
    ((fderiv ℝ (fun t => (q t).val) t).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right ((hD t ht).trans (le_max_left _ _)) (norm_nonneg _))
  calc
    _ ≤ (d : ℝ) * ‖fderiv ℝ (fun t => (q t).val) t h‖ := by
      simpa only [NNReal.coe_natCast] using he
    _ ≤ (d : ℝ) * (max D 0 * ‖h‖) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ ((d : ℝ) * max D 0 + 1) * ‖h‖ := by nlinarith [norm_nonneg h]

/-- The quadratic bad-event envelope needs a single target increment bound.
It follows from neighborhood C¹ smoothness, without convexity of the compact
parameter set and without a supplied Lipschitz certificate. -/
theorem dpCompact_target_lipschitz (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hK : IsCompact K) (hKU : K ⊆ U) (W : E m →L[ℝ] E m) :
    ∃ D ≥ 0, ∀ t ∈ K, ∀ θ ∈ K,
      weightedNorm W (ψ t - ψ θ) ≤ D * ‖t - θ‖ := by
  obtain ⟨L, hL⟩ := compact_contDiff_lipschitzOn hU hψ hK hKU
  refine ⟨Real.sqrt ‖W‖ * L, by positivity, ?_⟩
  intro t ht θ hθ
  have hi : ‖ψ t - ψ θ‖ ≤ L * ‖t - θ‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul t ht θ hθ
  calc
    _ ≤ Real.sqrt ‖W‖ * ‖ψ t - ψ θ‖ := weightedNorm_le_opNorm W _
    _ ≤ Real.sqrt ‖W‖ * (L * ‖t - θ‖) := mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Neighborhood C¹ regularity gives the normalized weighted target gap
uniformly on compact moving centers and fixed bounded direction windows. -/
theorem dpCompact_target_remainder (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hK : IsCompact K) (hKU : K ⊆ U) (W : E m →L[ℝ] E m)
    (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 0))
    (hσpos : ∀ᶠ n in atTop, 0 < σ n) {R : ℝ} (hR : 0 ≤ R) :
    ∀ e > 0, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ h : E p, ‖h‖ ≤ R →
      weightedNorm W ((σ n)⁻¹ • (ψ (t + σ n • h) - ψ t) - fderiv ℝ ψ t h) ≤ e := by
  intro e he
  have hc : 0 < Real.sqrt ‖W‖ + 1 := by positivity
  filter_upwards [compact_contDiff_normalized_remainder hU hψ hK hKU σ hσ hσpos hR
    (e / (Real.sqrt ‖W‖ + 1)) (div_pos he hc)] with n hn
  intro t ht h hh
  calc
    _ ≤ Real.sqrt ‖W‖ * ‖(σ n)⁻¹ • (ψ (t + σ n • h) - ψ t) - fderiv ℝ ψ t h‖ :=
      weightedNorm_le_opNorm W _
    _ ≤ Real.sqrt ‖W‖ * (e / (Real.sqrt ‖W‖ + 1)) :=
      mul_le_mul_of_nonneg_left (hn t ht h hh) (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt ‖W‖ + 1) * (e / (Real.sqrt ‖W‖ + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg he.le hc.le)
    _ = e := by field_simp

/-- The actual completed count state at a local alternative, in the original
zero-sum half-L¹ space. The Gaussian variance is `(1-a)λ`. -/
def dpCompactCompletedCountSample (q : E p → CategoricalParameter d)
    (κ ε δ : ℝ) (n : ℕ) (a lam : ℝ) (t h : E p) :
    ProbabilityMeasure (CountChannelCentered (Option (Fin d))) :=
  (countStateCompletedLaw (q (t + Real.sqrt (dpSigmaSq n ε δ) • h))
    (q t) (dpCalibratedEta κ ε δ) n a lam).map
      countStateCenteredEmbedding

/-- Completed count states transfer projected risk uniformly over all charts
and compact center/direction sets. The Gaussian chart is evaluated at `h/b_a`;
the finite-sample law still uses the original alternative `t+σ₂h`. -/
theorem dpCompact_completed_countChart_risk_uniform {ι : Type*}
    (q : E p → CategoricalParameter d) {U K H : Set (E p)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hH : IsCompact H)
    (b : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {lam : ℝ} (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (J : E p → E p →L[ℝ] E m) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ t ∈ K, ∀ h ∈ H,
      weightedNorm W (J t ((dpBlockOutputScale a lam)⁻¹ • h) - 0) ≤ ρ) :
    TendstoUniformlyOn (fun n (z : ι × (K × H)) =>
      dpCompactProjectedRisk (L z.1) W ρ
        (dpCompactCompletedCountSample q κ (ε n) (δ n) (b n) a lam z.2.1 z.2.2)
        (J z.2.1 ((dpBlockOutputScale a lam)⁻¹ • (z.2.2 : E p))) -
      dpCompactProjectedRisk (L z.1) W ρ
        (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam z.2.1
          ((dpBlockOutputScale a lam)⁻¹ • (z.2.2 : E p)))
        (J z.2.1 ((dpBlockOutputScale a lam)⁻¹ • (z.2.2 : E p))))
      (fun _ => 0) atTop univ := by
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  have hstate := dpCompact_countChannelState_completed_uniform q hU hq hK hKU hH
    b ha ha1 hb ε δ hκ hκ1 hε hδ hτ hshare hlambda
  let P := fun n (z : ι × (K × H)) =>
    dpCompactCompletedCountSample q κ (ε n) (δ n) (b n) a lam z.2.1 z.2.2
  let Q := fun (_ : ℕ) (z : ι × (K × H)) =>
    dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam z.2.1
      ((dpBlockOutputScale a lam)⁻¹ • (z.2.2 : E p))
  have hPQ : TendstoUniformlyOn (fun n z => boundedLipschitzDist (P n z) (Q n z))
      (fun _ => 0) atTop univ := by
    rw [Metric.tendstoUniformlyOn_iff] at hstate ⊢
    intro e he
    filter_upwards [hstate e he] with n hn z _
    have hi := hn ((z.2.1 : E p), (z.2.2 : E p)) ⟨z.2.1.property, z.2.2.property⟩
    simpa only [P, Q, dpCompactCompletedCountSample, dpCompactCountInput,
      countStateLimitLaw_completed_mean _ _ ha.le hlam] using hi
  exact dpCompactProjectedRisk_tendstoUniformlyOn hκ hκ1 (fun _ z => L z.1) W hW hρ
    P Q (fun _ z => J z.2.1 ((dpBlockOutputScale a lam)⁻¹ • (z.2.2 : E p)))
    (fun _ z => hball z.2.1 z.2.1.property z.2.2 z.2.2.property) hPQ

set_option maxHeartbeats 1000000 in
/-- Finite near-optimal charts for a main block of any fixed positive fraction
at most one. The same projected kernels have their Gaussian bound and, after
covariance completion and readout correction, actual risk at most
`b_a² (C(t)+ξ+e)` uniformly on the original half-L¹ direction windows.
All state and risk limits are derived from the actual budget and count laws. -/
theorem exists_dpCompact_completed_count_charts {d p : ℕ}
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
    (b : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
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
          profileRisk ((dpCompactProjectedKernel (L j) W (c * (1 + R))).postprocess
              (fun z => dpBlockOutputScale a lam • z) (by fun_prop))
            (dpCompactCompletedCountSample q κ (ε n) (δ n) (b n) a lam t h)
            (quadraticLoss W (fderiv ℝ ψ t h)) ≤
              ENNReal.ofReal (dpBlockOutputScale a lam ^ 2 * (C t + ξ + e))) := by
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  have hbpos := dpBlockOutputScale_pos ha.le hlam
  have hbinv : (dpBlockOutputScale a lam)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_dpBlockOutputScale ha.le ha1 hlam)
  have hshrink (h : E p) : ‖(dpBlockOutputScale a lam)⁻¹ • h‖ ≤ ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) hbinv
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
  have htarget : ∀ t ∈ K, ∀ h ∈ H,
      weightedNorm W (fderiv ℝ ψ t ((dpBlockOutputScale a lam)⁻¹ • h) - 0) ≤ c * (1 + R) := by
    intro t ht h hh
    apply hball t ht
    exact (hshrink h).trans (by simpa only [H, Metric.mem_closedBall, dist_zero_right] using hh)
  have hu := dpCompact_completed_countChart_risk_uniform q hU hq hK hKU
    (show IsCompact H from isCompact_closedBall _ _) b ha ha1 hb ε δ hκ hκ1 hε hδ hτ
    hshare hlambda L (fderiv ℝ ψ) W hW hρ htarget
  rw [Metric.tendstoUniformlyOn_iff] at hu
  intro e he
  filter_upwards [hu e he] with n hn j t ht hjt h hh
  have hmem : h ∈ H := by
    simp only [H, Metric.mem_closedBall, dist_zero_right]
    exact (hfull t ht h).trans (mul_le_mul_of_nonneg_left hh hM)
  have hwindow : ‖countStateCenteredEmbedding
      (fderiv ℝ (fun t => (q t).val) t ((dpBlockOutputScale a lam)⁻¹ • h))‖ ≤ R := by
    rw [map_smul, countStateCenteredEmbedding_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hbinv).trans hh
  have hθ := htarget t ht h hmem
  have hdiff := hn (j, (⟨t, ht⟩, ⟨h, hmem⟩)) (mem_univ _)
  simp only [Real.dist_eq, zero_sub, abs_neg] at hdiff
  have hl := hlim j t ht hjt ((dpBlockOutputScale a lam)⁻¹ • h) hwindow
  rw [← dpCompactProjectedRisk_ofReal (L j) W hW hρ _ _ hθ] at hl
  have hlreal : dpCompactProjectedRisk (L j) W (c * (1 + R))
      (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t
        ((dpBlockOutputScale a lam)⁻¹ • h))
      (fderiv ℝ ψ t ((dpBlockOutputScale a lam)⁻¹ • h)) ≤ C t + ξ :=
    (ENNReal.ofReal_le_ofReal_iff (by linarith [hC0 t ht])).mp hl
  have hraw : profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + R)))
      (dpCompactCompletedCountSample q κ (ε n) (δ n) (b n) a lam t h)
      (quadraticLoss W (fderiv ℝ ψ t ((dpBlockOutputScale a lam)⁻¹ • h))) ≤
        ENNReal.ofReal (C t + ξ + e) := by
    rw [← dpCompactProjectedRisk_ofReal (L j) W hW hρ _ _ hθ]
    apply ENNReal.ofReal_le_ofReal
    have hupper := (le_abs_self _).trans_lt hdiff
    linarith
  rw [← dpBlockOutputScale_target (fderiv ℝ ψ t) ha.le hlam h,
    profileRisk_postprocess_smul]
  exact (mul_le_mul' le_rfl hraw).trans_eq (ENNReal.ofReal_mul (sq_nonneg _)).symm

/-- Replacing a normalized linear target by its actual nonlinear target
costs only its weighted Taylor gap. The physical scale is restored exactly,
including zero scale; the output multiplier is the same one used in the
completed chart bound above. -/
theorem dpCompact_profile_affine_target_risk_le {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X]
    (L : ProfileKernel κ X (E m)) (P : ProbabilityMeasure X)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (s u v : E m) (σ c : ℝ) {e : ℝ} (he : 0 ≤ e)
    (hgap : weightedNorm W (u - v) ≤ e) :
    profileRisk L P (fun z => quadraticLoss W (s + σ • u) (s + (σ * c) • z)) ≤
      ENNReal.ofReal (σ ^ 2) *
        (ENNReal.ofReal (1 + e) *
          profileRisk (L.postprocess (fun z => c • z) (by fun_prop)) P (quadraticLoss W v) +
            ENNReal.ofReal (e + e ^ 2)) := by
  have hscale (z : E m) :
      quadraticLoss W (s + σ • u) (s + (σ * c) • z) =
        ENNReal.ofReal (σ ^ 2) * quadraticLoss W u (c • z) := by
    calc
      _ = quadraticLoss W (σ • u) (σ • (c • z)) := by
        simp only [quadraticLoss, smul_smul, add_sub_add_left_eq_sub]
      _ = _ := by
        simpa only [centeredScaledReadout, sub_zero] using
          centeredScaledReadout_quadraticLoss 0 u (c • z) σ W
  have hm (w : E m) : Measurable (fun z : E m => quadraticLoss W w (c • z)) :=
    (measurable_quadraticLoss W w).comp ((measurable_const (a := c)).fun_smul measurable_id)
  have hv : profileRisk (L.postprocess (fun z => c • z) (by fun_prop)) P
      (quadraticLoss W v) = ∫⁻ z, quadraticLoss W v (c • z) ∂((P : Measure X).bind L.kernel) := by
    unfold profileRisk
    simp_rw [ProfileKernel.postprocess_kernel,
      lintegral_map (measurable_quadraticLoss W v)
        (show Measurable (fun z : E m => c • z) by fun_prop)]
    rw [Measure.lintegral_bind L.kernel.aemeasurable (hm v).aemeasurable]
  have hphysical : Measurable (fun z : E m =>
      quadraticLoss W (s + σ • u) (s + (σ * c) • z)) :=
    (measurable_quadraticLoss W (s + σ • u)).comp
      ((measurable_const (a := s)).fun_add ((measurable_const (a := σ * c)).fun_smul measurable_id))
  rw [profileRisk_eq_bind L P _ hphysical, hv]
  simp_rw [hscale]
  rw [lintegral_const_mul _ (hm u)]
  exact mul_le_mul' le_rfl (lintegral_quadraticLoss_target_le
    (μ := (P : Measure X).bind L.kernel) hW
    (show Measurable (fun z : E m => c • z) by fun_prop) he hgap)

/-- Bounded chart outputs control physical squared loss even when the pilot
center is outside the local chart window. No target-in-ball hypothesis is
needed here. This is the quadratic envelope used on localization failure. -/
theorem dpCompactProjectedRisk_affine_le {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (L : ProfileKernel κ X (E m)) (P : ProbabilityMeasure X)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (s t : E m) (c : ℝ) :
    profileRisk (dpCompactProjectedKernel L W ρ) P
      (fun z => quadraticLoss W t (s + c • z)) ≤
        ENNReal.ofReal (2 * weightedNorm W (s - t) ^ 2 + 2 * c ^ 2 * ρ ^ 2) := by
  have hpoint (z : E m) (hz : weightedNorm W (z - 0) ≤ ρ) :
      quadraticLoss W t (s + c • z) ≤
        ENNReal.ofReal (2 * weightedNorm W (s - t) ^ 2 + 2 * c ^ 2 * ρ ^ 2) := by
    obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
    simp only [sub_zero, weightedNorm_gram] at hz ⊢
    rw [quadraticLoss, gram_inner, real_inner_self_eq_norm_sq]
    have he : s + c • z - t = (s - t) + c • z := by abel
    have hn : ‖Q (s + c • z - t)‖ ≤ ‖Q (s - t)‖ + |c| * ρ := by
      rw [he, map_add, map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (abs_nonneg c))
    apply ENNReal.ofReal_le_ofReal
    have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hab : (|c| * ρ) ^ 2 = c ^ 2 * ρ ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖Q (s - t)‖ - |c| * ρ)]
  unfold profileRisk
  calc
    _ ≤ ∫⁻ x, ∫⁻ _z,
        ENNReal.ofReal (2 * weightedNorm W (s - t) ^ 2 + 2 * c ^ 2 * ρ ^ 2)
        ∂(dpCompactProjectedKernel L W ρ).kernel x ∂(P : Measure X) := by
      apply lintegral_mono
      intro x
      apply lintegral_mono_ae
      filter_upwards [dpCompactProjectedKernel_ae_ball L W hW hρ x] with z hz
      exact hpoint z hz
    _ = _ := by simp

/-- The full physical risk of the actual projected two-stage estimator is
bounded by the pilot-average local bound and an explicit fourth-moment tail.
The only supplied risk inequality is on the localization event; the bad-event
envelope and actual iid-block integration are derived here. -/
theorem dpCompactTwoStageEstimator_projected_risk_le
    {T ι : Type*} [MeasurableSpace T] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] {n₁ n₂ : ℕ}
    (M : Mechanism (Option (Fin d)) T n₁)
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j) (a lam : ℝ) (hv : 0 ≤ (1 - a) * lam)
    (η c : ℝ) (ψ : T → E m) (hψ : Measurable ψ) (r : CategoricalParameter d)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {ρ R D : ℝ} (hρ : 0 ≤ ρ) (hR : 0 < R) (θ : E m)
    (d₀ : T → ℝ) (hd₀ : Measurable d₀)
    (hcenter : ∀ t, weightedNorm W (ψ t - θ) ≤ D * d₀ t)
    (g : T → ℝ≥0∞) (hg : Measurable g)
    (hgood : ∀ t, d₀ t ≤ R →
      profileRisk (dpCompactProjectedKernel (L (j t)) W ρ)
        ((countStateCompletedLaw r (q t) η n₂ a lam).map
          countStateCenteredEmbedding)
        (fun z => quadraticLoss W θ (ψ t + c • z)) ≤ g t) :
    mechanismRisk (dpCompactTwoStageEstimator (n₂ := n₂) M q hq
      (fun i => dpCompactProjectedKernel (L i) W ρ) j hj ((1 - a) * lam) hv η c ψ hψ)
      (iidLaw (categoricalLaw r) (n₁ + n₂)) (quadraticLoss W θ) ≤
        (∫⁻ t, g t ∂iidOutputLaw M (categoricalLaw r)) +
          ENNReal.ofReal (2 * D ^ 2 / R ^ 2 + (2 * c ^ 2 * ρ ^ 2) / R ^ 4) *
            ∫⁻ t, ENNReal.ofReal (d₀ t ^ 4) ∂iidOutputLaw M (categoricalLaw r) := by
  rw [dpCompactTwoStageEstimator_mechanismRisk M q hq _ j hj a lam hv η c ψ hψ r
    _ (measurable_quadraticLoss W θ)]
  apply lintegral_le_localRisk_add_fourthMoment _ _ g hg d₀ hd₀ hR
    (by positivity : 0 ≤ 2 * D ^ 2) (by positivity : 0 ≤ 2 * c ^ 2 * ρ ^ 2) hgood
  intro t _
  apply (dpCompactProjectedRisk_affine_le (L (j t)) _ W hW hρ (ψ t) θ c).trans
  apply ENNReal.ofReal_le_ofReal
  have hs := pow_le_pow_left₀ (weightedNorm_nonneg W (ψ t - θ)) (hcenter t) 2
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The actual completed charts estimate the nonlinear target on every fixed
original half-L¹ window. Both the Taylor error and count risk transfer are
derived from the model and budget assumptions, using the same finite family.
The physical risk retains its exact second-block squared scale. -/
theorem exists_dpCompact_completed_target_charts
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
    (b : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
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
        (∀ e > 0, ∀ᶠ n in atTop, ∀ j t, t ∈ K → t ∈ V j → ∀ h,
          ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖ ≤ R →
          profileRisk (dpCompactProjectedKernel (L j) W (c * (1 + R)))
            (dpCompactCompletedCountSample q κ (ε n) (δ n) (b n) a lam t h)
            (fun z => quadraticLoss W
              (ψ (t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h))
              (ψ t + (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) * dpBlockOutputScale a lam) • z)) ≤
            ENNReal.ofReal (dpSigmaSq (b n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C t + ξ + e)) + (e + e ^ 2)))) := by
  obtain ⟨c, hc, hcharts⟩ := exists_dpCompact_completed_count_charts q ψ hU hK hKU hq hψ
    hM hfull hκ hκ1 W hW C hC hC0 hvalue b ha ha1 hb ε δ hε hδ hτ hshare hlambda
  obtain ⟨hbtop, _, hσ, _, _⟩ := dpCalibratedEta_block_scale_limits b ha hb ε δ hκ hκ1
    hε hδ hτ hshare hlambda
  have hσpos : ∀ᶠ n in atTop, 0 < Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) := by
    filter_upwards [hbtop.eventually (eventually_gt_atTop 0)] with n hn
    have hnR : 0 < (b n : ℝ) := by exact_mod_cast hn
    apply Real.sqrt_pos.mpr
    unfold dpSigmaSq
    positivity
  refine ⟨c, hc, ?_⟩
  intro R hR ξ hξ
  obtain ⟨s, V, L, hV, hcover, hsupport, _, hrisk⟩ := hcharts R hR ξ hξ
  refine ⟨s, V, L, hV, hcover, hsupport, ?_⟩
  intro e he
  have hgap := dpCompact_target_remainder ψ hU hψ hK hKU W _ hσ hσpos
    (mul_nonneg hM hR) e he
  filter_upwards [hrisk e he, hgap, hσpos] with n hn hrem hnσ
  intro j t ht hjt h hh
  have hnorm : ‖h‖ ≤ M * R :=
    (hfull t ht h).trans (mul_le_mul_of_nonneg_left hh hM)
  have htarg : ψ t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) •
      ((Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)))⁻¹ •
        (ψ (t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h) - ψ t)) =
      ψ (t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h) := by
    rw [smul_smul, mul_inv_cancel₀ hnσ.ne', one_smul, add_sub_cancel]
  have hphysical := dpCompact_profile_affine_target_risk_le
    (dpCompactProjectedKernel (L j) W (c * (1 + R)))
    (dpCompactCompletedCountSample q κ (ε n) (δ n) (b n) a lam t h) W hW (ψ t)
    ((Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)))⁻¹ •
      (ψ (t + Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) • h) - ψ t))
    (fderiv ℝ ψ t h) (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)))
    (dpBlockOutputScale a lam) he.le (hrem t ht h hnorm)
  rw [htarg] at hphysical
  have hl := hn j t ht hjt h hh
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

end FormalDP
