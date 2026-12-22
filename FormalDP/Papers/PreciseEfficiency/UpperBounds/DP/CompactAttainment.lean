import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactPilot
import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactRisk

/-!
# Actual compact DP risk assembly

The finite-λ two-stage construction in
`thm:compact-finite-alphabet-efficiency`. The pilot, chart selection and
conditional release are selected together; the risk bound is for their
actual iid composition, uniformly over the compact parameter set.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace FormalDP

variable {d p m : ℕ} {κ : ℝ}

/-- The exact construction transported to the manuscript's floor split on
n original records, retaining the same pilot program at that block size. -/
def DPCompactFiniteSplitConstruction
    (q : E p → CategoricalParameter d) (ψ : E p → E m) (W : E m →L[ℝ] E m)
    (κ lam a R : ℝ) {K : Set (E p)} {ε δ : ℕ → ℝ}
    (F : DPCompactPilotFamily (fun θ => categoricalLaw (q θ)) K ε δ)
    (Est : (n : ℕ) → Mechanism (Option (Fin d)) (E m) n) : Prop :=
  ∃ (ha : 0 ≤ a) (Q : (n : ℕ) → Mechanism (Option (Fin d)) (E m)
      (dpPilotBlock a n + dpMainBlock a n)),
    DPCompactFiniteConstruction q ψ W κ lam a R (dpPilotBlock a) (dpMainBlock a) ε δ
      (fun n => F.pilot n (dpPilotBlock a n)) Q ∧
    ∀ n, Est n = (Q n).castSize (dpPilotBlock_add_mainBlock ha n)

set_option maxHeartbeats 1600000 in
/-- Assemble the actual finite atlas around a preselected pilot program. The
exact count construction and full risk bound use that same program. -/
theorem exists_dpCompact_twoStage_risk_bound_with_family
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam a : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (u b : ℕ → ℕ) (ha : 0 < a) (ha1 : a < 1)
    (hu : Tendsto (fun n => (u n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - a)))
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (F : DPCompactPilotFamily (fun θ => categoricalLaw (q θ)) K ε δ) :
    ∃ c > 0, ∃ B > 0, ∃ D ≥ 0, ∀ R > 0, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism (Option (Fin d)) (E m) (u n + b n),
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        DPCompactFiniteConstruction q ψ W κ lam a R u b ε δ (fun n => F.pilot n (u n)) E ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (categoricalLaw (q θ.val)) (u n + b n))
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (b n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2))) +
            ENNReal.ofReal
              (2 * D ^ 2 / (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) * R / B) ^ 2 +
                (2 * (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) * dpBlockOutputScale a lam) ^ 2 *
                  (c * (1 + R)) ^ 2) /
                    (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) * R / B) ^ 4) *
              ENNReal.ofReal (F.momentConstant * ((u n : ℝ)⁻¹ ^ 2 +
                ((u n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4)) := by
  classical
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  obtain ⟨hutop, hutau, _, _, _⟩ := dpBlock_scale_limits u (sub_pos.mpr ha1) hu
    ε δ hε hδ hτ hlambda
  obtain ⟨hbtop, _, _, _, _⟩ := dpBlock_scale_limits b ha hb ε δ hε hδ hτ hlambda
  let pilot := fun n => F.pilot n (u n)
  have hprivate := fun n => F.isPrivate n (u n)
  let A := F.momentConstant
  have hA := F.momentConstant_nonneg
  have hmom := F.fourthMoment u hutop hutau
  have hconstant := F.benchmark hK (fun _ _ => inferInstance) u hutop hutau
  obtain ⟨c, hc, hcharts⟩ := exists_dpCompact_completed_target_charts q ψ hU hK hKU hq hψ
    hM hfull hκ hκ1 W hW C hC hC0 hvalue b ha ha1.le hb ε δ hε hδ hτ hshare hlambda
  obtain ⟨B, hB, hderiv⟩ := dpCompact_count_derivative_bound q hU hq hK hKU
  obtain ⟨D, hD, htarget⟩ := dpCompact_target_lipschitz ψ hU hψ hK hKU W
  refine ⟨c, hc, B, hB, D, hD, ?_⟩
  intro R hR ξ hξ
  obtain ⟨s, V, L, hV, hcover, _, hlocal⟩ := hcharts R hR.le ξ hξ
  let Vs : s → Set K := fun i => Subtype.val ⁻¹' V i.val
  have hVs (i : s) : MeasurableSet (Vs i) :=
    (hV i.val).1.measurableSet.preimage measurable_subtype_coe
  have hcovers (t : K) : ∃ i : s, t ∈ Vs i := by
    obtain ⟨i, hi, ht⟩ := hcover t.val t.property
    exact ⟨⟨i, hi⟩, ht⟩
  obtain ⟨j, hj, hjV⟩ := dpCompact_exists_measurable_chart_selection Vs hVs hcovers
  let Ls := fun i : s => L i.val
  let ρ := c * (1 + R)
  have hρ : 0 < ρ := mul_pos hc (by linarith)
  have hqK : Measurable (fun t : K => q t.val) := by
    exact (((hq.continuousOn.mono hKU).restrict).subtype_mk
      (fun t => (q t.val).property)).measurable
  have hψK : Measurable (fun t : K => ψ t.val) := (hψ.continuousOn.mono hKU).restrict.measurable
  have hCK : Measurable (fun t : K => ENNReal.ofReal (C t.val)) :=
    hC.restrict.measurable.ennreal_ofReal
  have hv : 0 ≤ (1 - a) * lam := mul_nonneg (sub_nonneg.mpr ha1.le) hlam
  let σ := fun n => Real.sqrt (dpSigmaSq (b n) (ε n) (δ n))
  let β := dpBlockOutputScale a lam
  let Est := fun n => dpCompactTwoStageEstimator (n₂ := b n) (pilot n) (fun t => q t.val) hqK
    (fun i => dpCompactProjectedKernel (Ls i) W ρ) j hj ((1 - a) * lam) hv
    (dpCalibratedEta κ (ε n) (δ n)) (σ n * β) (fun t => ψ t.val) hψK
  refine ⟨Est, ?_, ?_, ?_⟩
  · intro n
    exact dpCompactTwoStageEstimator_isApproxDP (pilot n) _ hqK _ j hj _ hv _ _ hψK
      hκ hκ1 (hε n) (hδ n) (hprivate n)
  · exact ⟨s, Ls, j, hj, c, hc, hqK, hψK, hv, fun n => rfl⟩
  intro e he
  filter_upwards [hlocal e he, hconstant C hC hC0 e he, hmom,
    hbtop.eventually (eventually_gt_atTop 0)] with n hn hcn hmn hbn
  intro θ
  have hσ : 0 < σ n := by
    apply Real.sqrt_pos.mpr
    have hbR : 0 < (b n : ℝ) := by exact_mod_cast hbn
    unfold dpSigmaSq
    positivity
  have hσsq : σ n ^ 2 = dpSigmaSq (b n) (ε n) (δ n) :=
    Real.sq_sqrt (by unfold dpSigmaSq; positivity)
  let μ := iidOutputLaw (pilot n) (categoricalLaw (q θ.val))
  have hid (f : K → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ t, f t ∂μ) = mechanismRisk (pilot n)
        (iidLaw (categoricalLaw (q θ.val)) (u n)) f := by
    rw [show μ = iidOutputLaw (pilot n) (categoricalLaw (q θ.val)) from rfl,
      iidOutputLaw, Measure.lintegral_bind (pilot n).kernel.aemeasurable hf.aemeasurable]
    rfl
  have hmean : (∫⁻ t : K, ENNReal.ofReal (C t.val) ∂μ) ≤ ENNReal.ofReal (C θ.val + e) := by
    rw [hid _ hCK]
    exact hcn θ
  have hmoment : (∫⁻ t : K, ENNReal.ofReal (dist t.val θ.val ^ 4) ∂μ) ≤
      ENNReal.ofReal (A * ((u n : ℝ)⁻¹ ^ 2 +
        ((u n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4)) := by
    rw [hid _ (by fun_prop)]
    exact (le_iSup (fun θ : K => mechanismRisk (pilot n)
      (iidLaw (categoricalLaw (q θ.val)) (u n))
        (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) θ).trans hmn
  let α := σ n ^ 2 * (1 + e) * β ^ 2
  let z := σ n ^ 2 * ((1 + e) * β ^ 2 * (ξ + e) + (e + e ^ 2))
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  let g : K → ℝ≥0∞ := fun t => ENNReal.ofReal α * ENNReal.ofReal (C t.val) + ENNReal.ofReal z
  have hg : Measurable g := (hCK.const_mul _).add measurable_const
  have hgood (t : K) (ht : dist t.val θ.val ≤ σ n * R / B) :
      profileRisk (dpCompactProjectedKernel (Ls (j t)) W ρ)
        ((countStateCompletedLaw (q θ.val) (q t.val) (dpCalibratedEta κ (ε n) (δ n))
          (b n) a lam).map countStateCenteredEmbedding_measurable.aemeasurable)
        (fun z => quadraticLoss W (ψ θ.val) (ψ t.val + (σ n * β) • z)) ≤ g t := by
    let h := (σ n)⁻¹ • (θ.val - t.val)
    have heq : t.val + σ n • h = θ.val := by
      dsimp [h]
      rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, add_sub_cancel]
    have hnorm : ‖h‖ = dist t.val θ.val / σ n := by
      dsimp only [h]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
      rw [← dist_eq_norm, dist_comm θ.val t.val, div_eq_mul_inv, mul_comm]
    have hwin : ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t.val h)‖ ≤ R := by
      apply (hderiv t.val t.property h).trans
      rw [hnorm, ← mul_div_assoc, div_le_iff₀ hσ]
      have ht' := (le_div_iff₀ hB).mp ht
      nlinarith
    have hi := hn (j t).val t.val t.property (hjV t) h hwin
    change profileRisk _ (dpCompactCompletedCountSample q κ (ε n) (δ n) (b n) a lam t.val h :
      Measure (CountChannelCentered (Option (Fin d))))
      (fun z => quadraticLoss W (ψ (t.val + σ n • h)) (ψ t.val + (σ n * β) • z)) ≤ _ at hi
    unfold dpCompactCompletedCountSample at hi
    change profileRisk _ ((countStateCompletedLaw (q (t.val + σ n • h)) (q t.val)
      (dpCalibratedEta κ (ε n) (δ n)) (b n) a lam).map
        countStateCenteredEmbedding_measurable.aemeasurable :
        Measure (CountChannelCentered (Option (Fin d))))
      (fun z => quadraticLoss W (ψ (t.val + σ n • h)) (ψ t.val + (σ n * β) • z)) ≤ _ at hi
    rw [heq] at hi
    apply hi.trans_eq
    dsimp [g]
    rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_add (mul_nonneg hα (hC0 t.val t.property)) hz]
    congr 1
    dsimp [α, z, β]
    rw [hσsq]
    ring
  have htotal := dpCompactTwoStageEstimator_projected_risk_le (pilot n) _ hqK Ls j hj a lam hv
    (dpCalibratedEta κ (ε n) (δ n)) (σ n * β) _ hψK (q θ.val) W hW hρ.le
    (div_pos (mul_pos hσ hR) hB) (ψ θ.val) (fun t => dist t.val θ.val) (by fun_prop)
    (fun t => by simpa only [dist_eq_norm] using htarget t.val t.property θ.val θ.property)
    g hg hgood
  have hgmean : (∫⁻ t, g t ∂μ) ≤ ENNReal.ofReal (dpSigmaSq (b n) (ε n) (δ n) *
      ((1 + e) * (β ^ 2 * (C θ.val + ξ + 2 * e)) + (e + e ^ 2))) := by
    dsimp [g]
    rw [lintegral_add_left (hCK.const_mul _),
      lintegral_const_mul _ hCK, lintegral_const,
      measure_univ, mul_one]
    apply (add_le_add (mul_le_mul' le_rfl hmean) le_rfl).trans_eq
    rw [← ENNReal.ofReal_mul hα,
      ← ENNReal.ofReal_add (mul_nonneg hα (by linarith [hC0 θ.val θ.property])) hz]
    congr 1
    dsimp [α, z]
    rw [hσsq]
    ring
  exact htotal.trans (add_le_add hgmean (mul_le_mul' le_rfl hmoment))

set_option maxHeartbeats 1600000 in
/-- Normalize the tail of the same certified two-stage construction. The
pilot moment constant remains fixed as block fractions and windows vary. -/
theorem exists_dpCompact_twoStage_uniform_bound_with_family
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam a : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (u b : ℕ → ℕ) (ha : 0 < a) (ha1 : a < 1)
    (hu : Tendsto (fun n => (u n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - a)))
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (F : DPCompactPilotFamily (fun θ => categoricalLaw (q θ)) K ε δ) :
    ∃ H ≥ 0, ∀ R ≥ 1, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism (Option (Fin d)) (E m) (u n + b n),
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        DPCompactFiniteConstruction q ψ W κ lam a R u b ε δ (fun n => F.pilot n (u n)) E ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (categoricalLaw (q θ.val)) (u n + b n))
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (b n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2) + H / R ^ 2)) := by
  obtain ⟨c, hc, B, hB, D, hD, hest⟩ := exists_dpCompact_twoStage_risk_bound_with_family q ψ
    hU hK hKU hq hψ hM hfull hκ hκ1 W hW C hC hC0 hvalue
    u b ha ha1 hu hb ε δ hε hδ hτ hshare hlambda F
  let A := F.momentConstant
  have hA := F.momentConstant_nonneg
  let f := ((1 - a) / a) / 2
  have hf : 0 < f := div_pos (div_pos (sub_pos.mpr ha1) ha) (by norm_num)
  have hbr : Tendsto (fun n => (b n : ℝ)) atTop atTop := by
    refine (hb.pos_mul_atTop ha tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)
  have hr : Tendsto (fun n => (u n : ℝ) / (b n : ℝ)) atTop (𝓝 ((1 - a) / a)) := by
    apply (hu.div hb ha.ne').congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ), hbr.eventually (eventually_gt_atTop 0)] with n hn hbn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    change (u n : ℝ) / (n : ℝ) / ((b n : ℝ) / (n : ℝ)) = (u n : ℝ) / (b n : ℝ)
    field_simp
  have huf : ∀ᶠ n in atTop, 0 < b n ∧ f * (b n : ℝ) ≤ (u n : ℝ) := by
    have hfq : f < (1 - a) / a := by dsimp [f]; linarith [div_pos (sub_pos.mpr ha1) ha]
    filter_upwards [hbr.eventually (eventually_gt_atTop 0),
      hr.eventually (eventually_gt_nhds hfq)] with n hbn hun
    refine ⟨by exact_mod_cast hbn, ?_⟩
    exact (le_div_iff₀ hbn).mp hun.le
  let A' := A * (f⁻¹ ^ 2 + f⁻¹ ^ 4)
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  let H := A' * (2 * D ^ 2 * B ^ 2 + 8 * dpBlockOutputScale a lam ^ 2 * c ^ 2 * B ^ 4)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H, hH, ?_⟩
  intro R hR ξ hξ
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨Est, hprivate, hconstruction, hrisk⟩ := hest R hR0 ξ hξ
  refine ⟨Est, hprivate, hconstruction, ?_⟩
  intro e he
  filter_upwards [hrisk e he, huf] with n hn hun
  intro θ
  let σ := Real.sqrt (dpSigmaSq (b n) (ε n) (δ n))
  have hσ : 0 < σ := by
    apply Real.sqrt_pos.mpr
    have hbR : 0 < (b n : ℝ) := by exact_mod_cast hun.1
    unfold dpSigmaSq
    positivity
  have hσsq : σ ^ 2 = dpSigmaSq (b n) (ε n) (δ n) :=
    Real.sq_sqrt (by unfold dpSigmaSq; positivity)
  have hmoment : A * ((u n : ℝ)⁻¹ ^ 2 + ((u n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4) ≤ A' * σ ^ 4 := by
    have hi := mul_le_mul_of_nonneg_left
      (dpPilot_fourthMoment_scale_bound hun.1 hf hun.2 (ε n) (δ n)) hA
    have hid : A' * σ ^ 4 = A * ((f⁻¹ ^ 2 + f⁻¹ ^ 4) * dpSigmaSq (b n) (ε n) (δ n) ^ 2) := by
      rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσsq]
      dsimp [A']; ring
    exact hi.trans_eq hid.symm
  let T := 2 * D ^ 2 / (σ * R / B) ^ 2 +
    (2 * (σ * dpBlockOutputScale a lam) ^ 2 * (c * (1 + R)) ^ 2) / (σ * R / B) ^ 4
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have htail : ENNReal.ofReal T * ENNReal.ofReal
      (A * ((u n : ℝ)⁻¹ ^ 2 + ((u n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4)) ≤
        ENNReal.ofReal (dpSigmaSq (b n) (ε n) (δ n) * (H / R ^ 2)) := by
    rw [← ENNReal.ofReal_mul hT]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left hmoment hT).trans
    simpa only [hσsq] using dpCompact_twoStage_tail_le hσ hB hR hA' D c (dpBlockOutputScale a lam)
  apply (hn θ).trans
  apply (add_le_add le_rfl htail).trans_eq
  rw [← ENNReal.ofReal_add]
  · congr 1; ring
  · rw [← hσsq]; positivity [hC0 θ.val θ.property]
  · rw [← hσsq]; positivity

set_option maxHeartbeats 1600000 in
/-- The original floor split preserves the exact finite-chart construction
and its common pilot, privacy and uniform full-sample risk bound. -/
theorem exists_dpCompact_fixedSplit_risk_bound_with_family
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam a : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (ha : 0 < a) (ha1 : a < 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (F : DPCompactPilotFamily (fun θ => categoricalLaw (q θ)) K ε δ) :
    ∃ H ≥ 0, ∀ R ≥ 1, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism (Option (Fin d)) (E m) n,
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        DPCompactFiniteSplitConstruction q ψ W κ lam a R F E ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (categoricalLaw (q θ.val)) n)
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (dpMainBlock a n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2) + H / R ^ 2)) := by
  obtain ⟨H, hH, hbound⟩ := exists_dpCompact_twoStage_uniform_bound_with_family q ψ hU hK hKU
    hq hψ hM hfull hκ hκ1 W hW C hC hC0 hvalue
    (dpPilotBlock a) (dpMainBlock a) ha ha1 (dpPilotBlock_fraction_tendsto ha1.le)
    (dpMainBlock_fraction_tendsto ha.le ha1.le) ε δ hε hδ hτ hshare hlambda F
  refine ⟨H, hH, ?_⟩
  intro R hR ξ hξ
  obtain ⟨Est, hprivate, hconstruction, hrisk⟩ := hbound R hR ξ hξ
  let E := fun n => (Est n).castSize (dpPilotBlock_add_mainBlock ha.le n)
  refine ⟨E, fun n => (Est n).castSize_isApproxDP _ (hprivate n),
    ⟨ha.le, Est, hconstruction, fun n => rfl⟩, ?_⟩
  intro e he
  filter_upwards [hrisk e he] with n hn θ
  simpa only [E, Mechanism.castSize_iidRisk] using hn θ

set_option maxHeartbeats 1600000 in
/-- Joint finite-alphabet realization of `eq:compact-finite-estimator`,
`eq:compact-pilot-block-choice` and `eq:compact-pilot-diagonal`. The model
internally selects one pilot program, the finite chart releases, monotone
windows and one monotone sample-stage index. That same selected release has
original-budget privacy and the full-sample uniform nonlinear-target upper
bound; that same pilot has the normalized actual fourth-risk limit. -/
theorem exists_dpCompact_finite_uniform_upper_with_construction
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    ∃ F : DPCompactPilotFamily (fun θ => categoricalLaw (q θ)) K ε δ,
      let Construction := fun a R Est => DPCompactFiniteSplitConstruction q ψ W κ lam a R F Est
    ∃ R : ℕ → ℝ, (∀ j, 1 ≤ R j) ∧ Monotone R ∧ Tendsto R atTop atTop ∧
      Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ 2 / R j) atTop (𝓝 0) ∧
      ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
        Tendsto (fun n => dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) atTop atTop ∧
        Tendsto (fun n => dpTau (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) (ε n) (δ n))
          atTop atTop ∧
        Tendsto (fun n => (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) / (n : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)) * R (k n) ^ 2) atTop (𝓝 0) ∧
        ∃ Est : ℕ → (n : ℕ) → Mechanism (Option (Fin d)) (E m) n,
          (∀ j : ℕ, Construction (1 - 1 / ((j : ℝ) + 2)) (R j) (Est j)) ∧
          (∀ j n, IsApproxDP (Est j n) (ε n) (δ n)) ∧
          (∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
            mechanismRisk (Est (k n) n) (iidLaw (categoricalLaw (q θ.val)) n)
              (quadraticLoss W (ψ θ.val)) ≤
              ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e))) ∧
          Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2)⁻¹) *
            (⨆ θ : K, mechanismRisk (F.pilot n (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (iidLaw (categoricalLaw (q θ.val)) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)))) atTop (𝓝 0) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  obtain ⟨F⟩ := exists_dpCompact_categorical_pilot_family q hK hne
    (hq.continuousOn.mono hKU) Linv hinv ε δ hκ hκ1 hε hδ hγ0 hshare
  refine ⟨F, ?_⟩
  apply exists_dpCompact_uniform_upper_with_construction (fun θ => categoricalLaw (q θ)) ψ
    hK C hC hC0 ε δ hε hδ hτ hlambda W F
    (fun a R Est => DPCompactFiniteSplitConstruction q ψ W κ lam a R F Est)
  intro a ha ha1
  exact exists_dpCompact_fixedSplit_risk_bound_with_family q ψ hU hK hKU hq hψ hM hfull
    hκ hκ1 W hW C hC hC0 hvalue ha ha1 ε δ hε hδ hτ hshare hlambda F

/-- The source's zero-calibration convention on the same coupled pilot,
finite atlas, monotone window and stage schedule, for any fixed anchor in K. -/
theorem exists_dpCompact_finite_uniform_upper_with_zeroCalibration
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) (anchor : K) :
    ∃ F : DPCompactPilotFamily (fun θ => categoricalLaw (q θ)) K ε δ,
      (∀ n u, dpCalibratedEta κ (ε n) (δ n) = 0 →
        F.pilot n u = Mechanism.deterministic (fun _ => anchor) measurable_const) ∧
      let Construction := fun a R Est => DPCompactZeroScaleConstruction
        (fun n => dpCalibratedEta κ (ε n) (δ n)) (ψ anchor.val)
        (DPCompactFiniteSplitConstruction q ψ W κ lam a R F) Est
    ∃ R : ℕ → ℝ, (∀ j, 1 ≤ R j) ∧ Monotone R ∧ Tendsto R atTop atTop ∧
      Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ 2 / R j) atTop (𝓝 0) ∧
      ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
        Tendsto (fun n => dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) atTop atTop ∧
        Tendsto (fun n => dpTau (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) (ε n) (δ n))
          atTop atTop ∧
        Tendsto (fun n => (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) / (n : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)) * R (k n) ^ 2) atTop (𝓝 0) ∧
        ∃ Est : ℕ → (n : ℕ) → Mechanism (Option (Fin d)) (E m) n,
          (∀ j : ℕ, Construction (1 - 1 / ((j : ℝ) + 2)) (R j) (Est j)) ∧
          (∀ j n, IsApproxDP (Est j n) (ε n) (δ n)) ∧
          (∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
            mechanismRisk (Est (k n) n) (iidLaw (categoricalLaw (q θ.val)) n)
              (quadraticLoss W (ψ θ.val)) ≤
              ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e))) ∧
          Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2)⁻¹) *
            (⨆ θ : K, mechanismRisk (F.pilot n (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (iidLaw (categoricalLaw (q θ.val)) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)))) atTop (𝓝 0) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  obtain ⟨F⟩ := exists_dpCompact_categorical_pilot_family q hK hne
    (hq.continuousOn.mono hKU) Linv hinv ε δ hκ hκ1 hε hδ hγ0 hshare
  have hη := dpCompact_calibratedEta_eventually_ne_zero ε δ hκ hκ1 hε hδ hγ0 hτ hshare
  let G := F.withZeroScale (fun n => dpCalibratedEta κ (ε n) (δ n)) hη anchor hε hδ
  refine ⟨G, (fun n u hn => F.withZeroScale_pilot_zero _ hη anchor hε hδ n u hn), ?_⟩
  apply exists_dpCompact_uniform_upper_with_construction (fun θ => categoricalLaw (q θ)) ψ
    hK C hC hC0 ε δ hε hδ hτ hlambda W G
    (fun a R Est => DPCompactZeroScaleConstruction
      (fun n => dpCalibratedEta κ (ε n) (δ n)) (ψ anchor.val)
      (DPCompactFiniteSplitConstruction q ψ W κ lam a R G) Est)
  intro a ha ha1
  obtain ⟨H, hH, hrow⟩ := exists_dpCompact_fixedSplit_risk_bound_with_family q ψ hU hK hKU hq hψ hM hfull
    hκ hκ1 W hW C hC hC0 hvalue ha ha1 ε δ hε hδ hτ hshare hlambda G
  refine ⟨H, hH, ?_⟩
  intro R hR ξ hξ
  obtain ⟨Est, hp, hc, hr⟩ := hrow R hR ξ hξ
  refine ⟨fun n => dpCompactZeroScale (dpCalibratedEta κ (ε n) (δ n)) (ψ anchor.val) (Est n),
    (fun n => dpCompactZeroScale_isApproxDP _ _ _ (hε n) (hδ n) (hp n)),
    ⟨Est, hc, fun _ => rfl⟩, ?_⟩
  intro e he
  filter_upwards [hr e he, hη] with n hn hηn
  simpa only [dpCompactZeroScale_of_ne_zero hηn] using hn


set_option maxHeartbeats 1200000 in
/-- For fixed positive pilot and main fractions, construct the actual private
two-stage estimator with a uniform physical-risk bound. Every localization
and benchmark estimate is derived from the model; the only remaining error
is the displayed fourth-moment tail, ready for the common slow schedule.
The output-radius constant and pilot moment constant are chosen before the
chart radius and tolerance. -/
theorem exists_dpCompact_twoStage_risk_bound
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam a : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (u b : ℕ → ℕ) (ha : 0 < a) (ha1 : a < 1)
    (hu : Tendsto (fun n => (u n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - a)))
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    ∃ c > 0, ∃ B > 0, ∃ D ≥ 0, ∃ A ≥ 0, ∀ R > 0, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism (Option (Fin d)) (E m) (u n + b n),
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (categoricalLaw (q θ.val)) (u n + b n))
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (b n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2))) +
            ENNReal.ofReal
              (2 * D ^ 2 / (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) * R / B) ^ 2 +
                (2 * (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) * dpBlockOutputScale a lam) ^ 2 *
                  (c * (1 + R)) ^ 2) /
                    (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) * R / B) ^ 4) *
              ENNReal.ofReal (A * ((u n : ℝ)⁻¹ ^ 2 +
                ((u n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4)) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  obtain ⟨F⟩ := exists_dpCompact_categorical_pilot_family q hK hne
    (hq.continuousOn.mono hKU) Linv hinv ε δ hκ hκ1 hε hδ hγ0 hshare
  obtain ⟨c, hc, B, hB, D, hD, hest⟩ := exists_dpCompact_twoStage_risk_bound_with_family
    q ψ hU hK hKU hq hψ hM hfull hκ hκ1 W hW C hC hC0 hvalue
    u b ha ha1 hu hb ε δ hε hδ hτ hshare hlambda F
  refine ⟨c, hc, B, hB, D, hD, F.momentConstant, F.momentConstant_nonneg, ?_⟩
  intro R hR ξ hξ
  obtain ⟨Est, hp, _, hr⟩ := hest R hR ξ hξ
  exact ⟨Est, hp, hr⟩

set_option maxHeartbeats 1200000 in
/-- The same actual estimator has a uniform main-scale risk bound with an
explicit `H/R²` localization error. No moment, conditional risk or pilot
consistency assumptions are supplied. The constant `H` precedes `R, ξ`;
its dependence on the fixed block fraction is retained for diagonalization. -/
theorem exists_dpCompact_twoStage_uniform_bound
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam a : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (u b : ℕ → ℕ) (ha : 0 < a) (ha1 : a < 1)
    (hu : Tendsto (fun n => (u n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - a)))
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    ∃ H ≥ 0, ∀ R ≥ 1, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism (Option (Fin d)) (E m) (u n + b n),
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (categoricalLaw (q θ.val)) (u n + b n))
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (b n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2) + H / R ^ 2)) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  obtain ⟨F⟩ := exists_dpCompact_categorical_pilot_family q hK hne
    (hq.continuousOn.mono hKU) Linv hinv ε δ hκ hκ1 hε hδ hγ0 hshare
  obtain ⟨H, hH, hest⟩ := exists_dpCompact_twoStage_uniform_bound_with_family
    q ψ hU hK hKU hq hψ hM hfull hκ hκ1 W hW C hC hC0 hvalue
    u b ha ha1 hu hb ε δ hε hδ hτ hshare hlambda F
  refine ⟨H, hH, ?_⟩
  intro R hR ξ hξ
  obtain ⟨Est, hp, _, hr⟩ := hest R hR ξ hξ
  exact ⟨Est, hp, hr⟩

/-- The manuscript's deterministic floor split yields an estimator on exactly
`n` records. Privacy holds at every index, including empty initial blocks;
no sample-size, pilot-law or risk-limit premise remains external. -/
theorem exists_dpCompact_fixedSplit_risk_bound
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam a : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (ha : 0 < a) (ha1 : a < 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    ∃ H ≥ 0, ∀ R ≥ 1, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism (Option (Fin d)) (E m) n,
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (categoricalLaw (q θ.val)) n)
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (dpMainBlock a n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2) + H / R ^ 2)) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  obtain ⟨F⟩ := exists_dpCompact_categorical_pilot_family q hK hne
    (hq.continuousOn.mono hKU) Linv hinv ε δ hκ hκ1 hε hδ hγ0 hshare
  obtain ⟨H, hH, hest⟩ := exists_dpCompact_fixedSplit_risk_bound_with_family
    q ψ hU hK hKU hq hψ hM hfull hκ hκ1 W hW C hC hC0 hvalue
    ha ha1 ε δ hε hδ hτ hshare hlambda F
  refine ⟨H, hH, ?_⟩
  intro R hR ξ hξ
  obtain ⟨Est, hp, _, hr⟩ := hest R hR ξ hξ
  exact ⟨Est, hp, hr⟩

set_option maxHeartbeats 1600000 in
/-- Finite-λ compact attainment by one actual original-budget DP sequence.
The pilot fraction, chart radius, tolerance and sample thresholds are chosen
jointly from the model. Full-sample normalized risk is uniformly at most the
continuous benchmark plus any positive error, with no supplied risk limit.
This is the finite-λ upper-bound part of
`thm:compact-finite-alphabet-efficiency`, including λ=0. -/
theorem exists_dpCompact_finite_uniform_upper
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    ∃ Est : (n : ℕ) → Mechanism (Option (Fin d)) (E m) n,
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
        mechanismRisk (Est n) (iidLaw (categoricalLaw (q θ.val)) n)
            (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e)) := by
  classical
  let anchor : K := ⟨hne.choose, hne.choose_spec⟩
  obtain ⟨F, _, R, _, _, _, _, k, _, _, _, _, _, _, Est, _, hp, hr, _⟩ :=
    exists_dpCompact_finite_uniform_upper_with_zeroCalibration q ψ hU hK hne hKU hq hψ
      Linv hinv hM hfull hκ hκ1 W hW C hC hC0 hvalue ε δ hε hδ hτ hshare hlambda anchor
  exact ⟨fun n => Est (k n) n, fun n => hp (k n) n, hr⟩

/-- The same finite-λ attaining sequence satisfies both compact upper bounds
in the manuscript: relative maximum risk at most one and normalized maximum
risk at most the actual maximum of `C`, up to every positive tolerance.
Strict positivity is used only for the relative normalization. -/
theorem exists_dpCompact_finite_maxRisk_upper
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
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
  obtain ⟨Est, hprivate, hupper⟩ := exists_dpCompact_finite_uniform_upper q ψ hU hK hne hKU
    hq hψ Linv hinv hM hfull hκ hκ1 W hW C hC (fun t ht => (hCpos t ht).le)
    hvalue ε δ hε hδ hτ hshare hlambda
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

/-- Finite-λ upper bounds for both compact minimax criteria, attained by the
same sequence of original-budget private estimators. No risk finiteness is
assumed, and the suprema over the compact set precede the sample limit.
These are the upper halves of `eq:compact-finite-relative-risk` and
`eq:compact-finite-minimax-risk`. -/
theorem exists_dpCompact_finite_limsup_upper
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {lam : ℝ}
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hvalue : ∀ t ∈ K,
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ ≤ ENNReal.ofReal (C t))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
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
    exists_dpCompact_finite_maxRisk_upper q ψ hU hK hne hKU hq hψ Linv hinv hM hfull
      hκ hκ1 W hW C hC hCpos hvalue ε δ hε hδ hτ hshare hlambda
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
