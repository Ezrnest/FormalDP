import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CompactGeneralCharts
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CompactLower
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactGeneralRelease
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactPilot
import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactRisk

/-!
# General-model compact DP efficiency assembly

The finite-regime upper construction in `thm:compact-general-efficiency`
identifies the actual cell laws
and selected measurable centers, integrates the full nonlinear-target risk
over the same bounded-moment pilot, and normalizes the localization tail.
The shared pilot, scale, and probability interfaces remain in their topic
modules; the canonical constant and near-optimal chart selection are
assembled here. A common slow diagonal gives full-sample uniform upper
bounds; the DQM model's actual local lower bounds then give both compact
minimax equalities and attainment by the same sequence for every finite λ.
The sampling endpoint and all-regime assembly are in `CompactGeneralSampling`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {d p m : ℕ}

/-- The same general-model construction on exactly n original records,
using the manuscript's deterministic floor split and the fixed pilot program. -/
def DPCompactGeneralSplitConstruction
    {X : Type*} [MeasurableSpace X] {p m : ℕ}
    (P : E p → Measure X) (ψ : E p → E m) (W : E m →L[ℝ] E m)
    (κ lam a R : ℝ) {K : Set (E p)} {ε δ : ℕ → ℝ}
    (F : DPCompactPilotFamily P K ε δ)
    (Est : (n : ℕ) → Mechanism X (E m) n) : Prop :=
  ∃ (ha : 0 ≤ a) (Q : (n : ℕ) → Mechanism X (E m)
      (dpPilotBlock a n + dpMainBlock a n)),
    DPCompactGeneralConstruction ψ W κ lam a R (dpPilotBlock a) (dpMainBlock a) ε δ
      (fun n => F.pilot n (dpPilotBlock a n)) Q ∧
    ∀ n, Est n = (Q n).castSize (dpPilotBlock_add_mainBlock ha n)

namespace C1DensityScoreModel
variable {μ : Measure X} {U : Set (E p)} (M : C1DensityScoreModel μ U)


set_option maxHeartbeats 1600000 in
/-- Assemble the heterogeneous finite atlas around a preselected pilot program.
The exact original-record construction and full risk bound use that same program. -/
theorem exists_compact_twoStage_risk_bound_with_family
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
    (u b : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hu : Tendsto (fun n => (u n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - a)))
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    (F : DPCompactPilotFamily (fun θ => μ.withDensity (fun x => M.density θ x)) K ε δ) :
    ∃ c > 0, ∃ B > 0, ∃ D ≥ 0, ∀ R > 0, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism X (E m) (u n + b n),
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        DPCompactGeneralConstruction ψ W κ lam a R u b ε δ (fun n => F.pilot n (u n)) E ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (u n + b n))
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
  let P : E p → Measure X := fun θ => μ.withDensity (fun x => M.density θ x)
  have hP (θ : E p) (hθ : θ ∈ K) : IsProbabilityMeasure (P θ) :=
    M.probability ⟨θ, hKU hθ⟩
  letI (θ : K) : IsProbabilityMeasure (P θ.val) := hP θ.val θ.property
  obtain ⟨hutop, hutau, _, _, _⟩ := dpBlock_scale_limits u (sub_pos.mpr ha1) hu
    ε δ hε hδ hτ hlambda
  obtain ⟨hbtop, _, _, _, _⟩ := dpBlock_scale_limits b ha hb ε δ hε hδ hτ hlambda
  let pilot := fun n => F.pilot n (u n)
  have hprivate := fun n => F.isPrivate n (u n)
  let A := F.momentConstant
  have hA := F.momentConstant_nonneg
  have hmom := F.fourthMoment u hutop hutau
  have hconstant := F.benchmark hK hP u hutop hutau
  obtain ⟨c, hc, hcharts⟩ := M.exists_finiteProfile_partition_charts_with_target_risk
    hC2 hK hKU hI ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue b ha ha1.le hb
    ε δ hε hδ hτ hshare hlambda
  obtain ⟨_, _, B, hB, hequiv⟩ := M.scoreTangentNorm_uniform_equivalence hK hKU hI
  have hderiv := fun t ht h => (hequiv t ht h).2
  obtain ⟨D, hD, htarget⟩ := dpCompact_target_lipschitz ψ M.open_domain hψ hK hKU W
  refine ⟨c, hc, B, hB, D, hD, ?_⟩
  intro R hR ξ hξ
  obtain ⟨d, f, hf, V, q, L, s, hV, hq, _, _, hcover, _, _, _, hdom, hlocal⟩ :=
    hcharts ⟨R, hR.le⟩ ξ hξ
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
  have hqc (i : s) : ContinuousOn (fun t : K => q i.val t.val) (Vs i) := by
    rw [continuousOn_iff_continuous_restrict]
    exact (((hq i.val).continuousOn.comp continuous_subtype_val.continuousOn
      (fun t ht => ht)).restrict).subtype_mk (fun t => (q i.val t.val.val).property)
  obtain ⟨r, hr, hrEq⟩ := dpCompact_measurable_partition_centers
    (fun i : s => d i.val) Vs hVs (fun i (t : K) => q i.val t.val) hqc
    (fun i => q i.val i.val.val)
  let ds : s → ℕ := fun i => d i.val
  let fs : (i : s) → X → Option (Fin (ds i)) := fun i => f i.val
  have hfs (i : s) : Measurable (fs i) := hf i.val
  have hψK : Measurable (fun t : K => ψ t.val) := (hψ.continuousOn.mono hKU).restrict.measurable
  have hCK : Measurable (fun t : K => ENNReal.ofReal (C t.val)) :=
    hC.restrict.measurable.ennreal_ofReal
  have hv : 0 ≤ (1 - a) * lam := mul_nonneg (sub_nonneg.mpr ha1.le) lam.coe_nonneg
  let σ := fun n => Real.sqrt (dpSigmaSq (b n) (ε n) (δ n))
  let β := dpBlockOutputScale a lam
  let Est := fun n => dpCompactGeneralTwoStageEstimator (n₂ := b n) (pilot n) ds fs hfs r hr
    (fun i => dpCompactProjectedKernel (Ls i) W ρ) j hj ((1 - a) * lam) hv
    (dpCalibratedEta κ (ε n) (δ n)) (σ n * β) (fun t => ψ t.val) hψK
  refine ⟨Est, ?_, ⟨s, ds, fs, hfs, r, hr, Ls, j, hj, c, hc, hψK, hv, fun n => rfl⟩, ?_⟩
  · intro n
    exact dpCompactGeneralTwoStageEstimator_isApproxDP (pilot n) ds fs hfs r hr _ j hj _ hv _ _ hψK
      hκ hκ1 (hε n) (hδ n) (hprivate n)
  intro e he
  filter_upwards [hlocal e he, hdom, hconstant C hC hC0 e he, hmom,
    hbtop.eventually (eventually_gt_atTop 0)] with n hn hnLaw hcn hmn hbn
  intro θ
  have hσ : 0 < σ n := by
    apply Real.sqrt_pos.mpr
    have hbR : 0 < (b n : ℝ) := by exact_mod_cast hbn
    unfold dpSigmaSq
    positivity
  have hσsq : σ n ^ 2 = dpSigmaSq (b n) (ε n) (δ n) :=
    Real.sq_sqrt (by unfold dpSigmaSq; positivity)
  let μ := iidOutputLaw (pilot n) (P θ.val)
  have hid (f : K → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ t, f t ∂μ) = mechanismRisk (pilot n)
        (iidLaw (P θ.val) (u n)) f := by
    rw [show μ = iidOutputLaw (pilot n) (P θ.val) from rfl,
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
      (iidLaw (P θ.val) (u n))
        (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) θ).trans hmn
  let α := σ n ^ 2 * (1 + e) * β ^ 2
  let z := σ n ^ 2 * ((1 + e) * β ^ 2 * (ξ + e) + (e + e ^ 2))
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  let g : K → ℝ≥0∞ := fun t => ENNReal.ofReal α * ENNReal.ofReal (C t.val) + ENNReal.ofReal z
  have hg : Measurable g := (hCK.const_mul _).add measurable_const
  have hgood (t : K) (ht : dist t.val θ.val ≤ σ n * R / B) :
      profileRisk (dpCompactProjectedKernel (Ls (j t)) W ρ)
        (countChannelCompletedLaw
          (ProbabilityMeasure.map (⟨P θ.val, inferInstance⟩ : ProbabilityMeasure X) (hfs (j t)).aemeasurable)
          (r (j t) t) (dpCalibratedEta κ (ε n) (δ n)) (b n) a lam)
        (fun z => quadraticLoss W (ψ θ.val) (ψ t.val + (σ n * β) • z)) ≤ g t := by
    let h := (σ n)⁻¹ • (θ.val - t.val)
    have heq : t.val + σ n • h = θ.val := by
      dsimp [h]
      rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, add_sub_cancel]
    have hnorm : ‖h‖ = dist t.val θ.val / σ n := by
      dsimp only [h]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
      rw [← dist_eq_norm, dist_comm θ.val t.val, div_eq_mul_inv, mul_comm]
    have hwin : M.scoreTangentNorm t.val h ≤ R := by
      apply (hderiv t.val t.property h).trans
      rw [hnorm, ← mul_div_assoc, div_le_iff₀ hσ]
      have ht' := (le_div_iff₀ hB).mp ht
      nlinarith
    have hi := hn (j t).val (j t).property t.val t.property (hjV t) h hwin
    have hcell0 := (hnLaw (j t).val (j t).property t.val t.property (hjV t) h hwin).2
    change categoricalLaw (q (j t).val (t.val + σ n • h)) =
      (P (t.val + σ n • h)).map (f (j t).val) at hcell0
    rw [heq] at hcell0
    have hcell : ProbabilityMeasure.map (⟨P θ.val, inferInstance⟩ : ProbabilityMeasure X) (hfs (j t)).aemeasurable =
        (⟨categoricalLaw (q (j t).val θ.val), inferInstance⟩ : ProbabilityMeasure _) := by
      apply Subtype.ext
      exact hcell0.symm
    rw [hcell, hrEq (j t) t (hjV t), countChannelCompletedLaw_categorical]
    change profileRisk _ (dpCompactCompletedCountSample (q (j t).val) κ (ε n) (δ n)
      (b n) a lam t.val h : Measure (CountChannelCentered (Option (Fin (d (j t).val))))) (fun z => quadraticLoss W
        (ψ (t.val + σ n • h)) (ψ t.val + (σ n * β) • z)) ≤ _ at hi
    unfold dpCompactCompletedCountSample at hi
    change profileRisk _ ((countStateCompletedLaw (q (j t).val (t.val + σ n • h))
      (q (j t).val t.val) (dpCalibratedEta κ (ε n) (δ n)) (b n) a lam).map
        countStateCenteredEmbedding_measurable.aemeasurable :
        Measure (CountChannelCentered (Option (Fin (d (j t).val)))))
      (fun z => quadraticLoss W (ψ (t.val + σ n • h)) (ψ t.val + (σ n * β) • z)) ≤ _ at hi
    rw [heq] at hi
    apply hi.trans_eq
    dsimp [g]
    rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_add (mul_nonneg hα (hC0 t.val t.property)) hz]
    congr 1
    dsimp [α, z, β]
    rw [hσsq]
    ring
  have htotal := dpCompactGeneralTwoStageEstimator_projected_risk_le (pilot n) ds fs hfs r hr Ls j hj a lam hv
    (dpCalibratedEta κ (ε n) (δ n)) (σ n * β) _ hψK ⟨P θ.val, inferInstance⟩ W hW hρ.le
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
/-- Normalize the same program's actual fourth-moment tail to H / R² while
retaining the exact heterogeneous chart construction. -/
theorem exists_compact_twoStage_uniform_bound_with_family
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
    (u b : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hu : Tendsto (fun n => (u n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - a)))
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    (F : DPCompactPilotFamily (fun θ => μ.withDensity (fun x => M.density θ x)) K ε δ) :
    ∃ H ≥ 0, ∀ R ≥ 1, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism X (E m) (u n + b n),
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        DPCompactGeneralConstruction ψ W κ lam a R u b ε δ (fun n => F.pilot n (u n)) E ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (u n + b n))
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (b n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2) + H / R ^ 2)) := by
  obtain ⟨c, hc, B, hB, D, hD, hest⟩ := M.exists_compact_twoStage_risk_bound_with_family
    hC2 hK hKU hI ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue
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
/-- Transport the same pilot / atlas construction to the deterministic floor
split on exactly n original records. -/
theorem exists_compact_fixedSplit_risk_bound_with_family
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
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    (F : DPCompactPilotFamily (fun θ => μ.withDensity (fun x => M.density θ x)) K ε δ) :
    ∃ H ≥ 0, ∀ R ≥ 1, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism X (E m) n,
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        DPCompactGeneralSplitConstruction (fun θ => μ.withDensity (fun x => M.density θ x)) ψ W κ lam a R F E ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (dpMainBlock a n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2) + H / R ^ 2)) := by
  obtain ⟨H, hH, hbound⟩ := M.exists_compact_twoStage_uniform_bound_with_family
    hC2 hK hKU hI ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue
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
/-- Joint general-model realization of the finite-regime construction in
`thm:compact-general-efficiency`, `eq:compact-pilot-block-choice` and
`eq:compact-pilot-diagonal`. The model selects one bounded-moment pilot
program and the actual heterogeneous count releases; the same monotone
window and stage schedule gives the full-sample uniform risk bound and
the normalized actual pilot fourth-moment limit. -/
theorem exists_compact_finite_uniform_upper_with_construction
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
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
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ F : DPCompactPilotFamily (fun θ => μ.withDensity (fun x => M.density θ x)) K ε δ,
      let Construction := fun a R Est => DPCompactGeneralSplitConstruction (fun θ => μ.withDensity (fun x => M.density θ x)) ψ W κ lam a R F Est
    ∃ R : ℕ → ℝ, (∀ j, 1 ≤ R j) ∧ Monotone R ∧ Tendsto R atTop atTop ∧
      Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ 2 / R j) atTop (𝓝 0) ∧
      ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
        Tendsto (fun n => dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) atTop atTop ∧
        Tendsto (fun n => dpTau (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) (ε n) (δ n))
          atTop atTop ∧
        Tendsto (fun n => (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) / (n : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)) * R (k n) ^ 2) atTop (𝓝 0) ∧
        ∃ Est : ℕ → (n : ℕ) → Mechanism X (E m) n,
          (∀ j : ℕ, Construction (1 - 1 / ((j : ℝ) + 2)) (R j) (Est j)) ∧
          (∀ j n, IsApproxDP (Est j n) (ε n) (δ n)) ∧
          (∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
            mechanismRisk (Est (k n) n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
              (quadraticLoss W (ψ θ.val)) ≤
              ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e))) ∧
          Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2)⁻¹) *
            (⨆ θ : K, mechanismRisk (F.pilot n (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)))) atTop (𝓝 0) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  obtain ⟨F⟩ := exists_dpCompact_pilot_family_of_bounded
    (fun θ => μ.withDensity (fun x => M.density θ x)) Φ hΦ hΦbound hK hne
    (fun θ hθ => M.probability ⟨θ, hKU hθ⟩) hΦcont Linv hinv ε δ hκ hκ1 hε hδ hγ0 hshare
  refine ⟨F, ?_⟩
  apply exists_dpCompact_uniform_upper_with_construction
    (fun θ => μ.withDensity (fun x => M.density θ x)) ψ hK C hC hC0
    ε δ hε hδ hτ hlambda W F
    (fun a R Est => DPCompactGeneralSplitConstruction
      (fun θ => μ.withDensity (fun x => M.density θ x)) ψ W κ lam a R F Est)
  intro a ha ha1
  exact M.exists_compact_fixedSplit_risk_bound_with_family hC2 hK hKU hI ψ hψ W hW
    hκ hκ1 lam C hC hC0 hvalue ha ha1 ε δ hε hδ hτ hshare hlambda F


/-- The source's zero-calibration convention on the same coupled pilot,
finite atlas, monotone window and stage schedule, for any fixed anchor in K. -/
theorem exists_compact_finite_uniform_upper_with_zeroCalibration
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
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
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) (anchor : K) :
    ∃ F : DPCompactPilotFamily (fun θ => μ.withDensity (fun x => M.density θ x)) K ε δ,
      (∀ n u, dpCalibratedEta κ (ε n) (δ n) = 0 →
        F.pilot n u = Mechanism.deterministic (fun _ => anchor) measurable_const) ∧
      let Construction := fun a R Est => DPCompactZeroScaleConstruction
        (fun n => dpCalibratedEta κ (ε n) (δ n)) (ψ anchor.val)
        (DPCompactGeneralSplitConstruction (fun θ => μ.withDensity (fun x => M.density θ x)) ψ W κ lam a R F) Est
    ∃ R : ℕ → ℝ, (∀ j, 1 ≤ R j) ∧ Monotone R ∧ Tendsto R atTop atTop ∧
      Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ 2 / R j) atTop (𝓝 0) ∧
      ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
        Tendsto (fun n => dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) atTop atTop ∧
        Tendsto (fun n => dpTau (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) (ε n) (δ n))
          atTop atTop ∧
        Tendsto (fun n => (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) / (n : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)) * R (k n) ^ 2) atTop (𝓝 0) ∧
        ∃ Est : ℕ → (n : ℕ) → Mechanism X (E m) n,
          (∀ j : ℕ, Construction (1 - 1 / ((j : ℝ) + 2)) (R j) (Est j)) ∧
          (∀ j n, IsApproxDP (Est j n) (ε n) (δ n)) ∧
          (∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
            mechanismRisk (Est (k n) n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
              (quadraticLoss W (ψ θ.val)) ≤
              ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e))) ∧
          Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2)⁻¹) *
            (⨆ θ : K, mechanismRisk (F.pilot n (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)))) atTop (𝓝 0) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  obtain ⟨F⟩ := exists_dpCompact_pilot_family_of_bounded
    (fun θ => μ.withDensity (fun x => M.density θ x)) Φ hΦ hΦbound hK hne
    (fun θ hθ => M.probability ⟨θ, hKU hθ⟩) hΦcont Linv hinv ε δ hκ hκ1 hε hδ hγ0 hshare
  have hη := dpCompact_calibratedEta_eventually_ne_zero ε δ hκ hκ1 hε hδ hγ0 hτ hshare
  let G := F.withZeroScale (fun n => dpCalibratedEta κ (ε n) (δ n)) hη anchor hε hδ
  refine ⟨G, (fun n u hn => F.withZeroScale_pilot_zero _ hη anchor hε hδ n u hn), ?_⟩
  apply exists_dpCompact_uniform_upper_with_construction
    (fun θ => μ.withDensity (fun x => M.density θ x)) ψ hK C hC hC0
    ε δ hε hδ hτ hlambda W G
    (fun a R Est => DPCompactZeroScaleConstruction
      (fun n => dpCalibratedEta κ (ε n) (δ n)) (ψ anchor.val)
      (DPCompactGeneralSplitConstruction
        (fun θ => μ.withDensity (fun x => M.density θ x)) ψ W κ lam a R G) Est)
  intro a ha ha1
  obtain ⟨H, hH, hrow⟩ := M.exists_compact_fixedSplit_risk_bound_with_family hC2 hK hKU hI ψ hψ W hW
    hκ hκ1 lam C hC hC0 hvalue ha ha1 ε δ hε hδ hτ hshare hlambda G
  refine ⟨H, hH, ?_⟩
  intro R hR ξ hξ
  obtain ⟨Est, hp, hc, hr⟩ := hrow R hR ξ hξ
  refine ⟨fun n => dpCompactZeroScale (dpCalibratedEta κ (ε n) (δ n)) (ψ anchor.val) (Est n),
    (fun n => dpCompactZeroScale_isApproxDP _ _ _ (hε n) (hδ n) (hp n)),
    ⟨Est, hc, fun _ => rfl⟩, ?_⟩
  intro e he
  filter_upwards [hr e he, hη] with n hn hηn
  simpa only [dpCompactZeroScale_of_ne_zero hηn] using hn


set_option maxHeartbeats 1600000 in
/-- The actual bounded-moment pilot and heterogeneous finite atlas jointly
produce one original-record estimator. Its full nonlinear risk is bounded
by the continuous benchmark and an explicit localization tail. Neither a
conditional risk bound nor a pilot consistency certificate is supplied. -/
theorem exists_compact_twoStage_risk_bound
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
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
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (u b : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hu : Tendsto (fun n => (u n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - a)))
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ c > 0, ∃ B > 0, ∃ D ≥ 0, ∃ A ≥ 0, ∀ R > 0, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism X (E m) (u n + b n),
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (u n + b n))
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
  obtain ⟨F⟩ := exists_dpCompact_pilot_family_of_bounded
    (fun θ => μ.withDensity (fun x => M.density θ x)) Φ hΦ hΦbound hK hne
    (fun θ hθ => M.probability ⟨θ, hKU hθ⟩) hΦcont Linv hinv ε δ hκ hκ1 hε hδ hγ0 hshare
  obtain ⟨c, hc, B, hB, D, hD, hest⟩ := M.exists_compact_twoStage_risk_bound_with_family
    hC2 hK hKU hI ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue
    u b ha ha1 hu hb ε δ hε hδ hτ hshare hlambda F
  refine ⟨c, hc, B, hB, D, hD, F.momentConstant, F.momentConstant_nonneg, ?_⟩
  intro R hR ξ hξ
  obtain ⟨Est, hp, _, hr⟩ := hest R hR ξ hξ
  exact ⟨Est, hp, hr⟩


set_option maxHeartbeats 1600000 in
/-- Normalize the actual fourth-moment tail to `H / R²` at the main-block
scale. The constant is selected before the window and tolerance and may
depend on the fixed block fraction. -/
theorem exists_compact_twoStage_uniform_bound
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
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
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (u b : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hu : Tendsto (fun n => (u n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - a)))
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ H ≥ 0, ∀ R ≥ 1, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism X (E m) (u n + b n),
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (u n + b n))
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (b n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2) + H / R ^ 2)) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  obtain ⟨F⟩ := exists_dpCompact_pilot_family_of_bounded
    (fun θ => μ.withDensity (fun x => M.density θ x)) Φ hΦ hΦbound hK hne
    (fun θ hθ => M.probability ⟨θ, hKU hθ⟩) hΦcont Linv hinv ε δ hκ hκ1 hε hδ hγ0 hshare
  obtain ⟨H, hH, hest⟩ := M.exists_compact_twoStage_uniform_bound_with_family
    hC2 hK hKU hI ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue
    u b ha ha1 hu hb ε δ hε hδ hτ hshare hlambda F
  refine ⟨H, hH, ?_⟩
  intro R hR ξ hξ
  obtain ⟨Est, hp, _, hr⟩ := hest R hR ξ hξ
  exact ⟨Est, hp, hr⟩

/-- The deterministic floor split yields a mechanism on exactly `n` records,
with privacy at every index, including empty initial blocks. -/
theorem exists_compact_fixedSplit_risk_bound
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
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
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ H ≥ 0, ∀ R ≥ 1, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism X (E m) n,
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (dpMainBlock a n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2) + H / R ^ 2)) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  obtain ⟨F⟩ := exists_dpCompact_pilot_family_of_bounded
    (fun θ => μ.withDensity (fun x => M.density θ x)) Φ hΦ hΦbound hK hne
    (fun θ hθ => M.probability ⟨θ, hKU hθ⟩) hΦcont Linv hinv ε δ hκ hκ1 hε hδ hγ0 hshare
  obtain ⟨H, hH, hest⟩ := M.exists_compact_fixedSplit_risk_bound_with_family
    hC2 hK hKU hI ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue
    ha ha1 ε δ hε hδ hτ hshare hlambda F
  refine ⟨H, hH, ?_⟩
  intro R hR ξ hξ
  obtain ⟨Est, hp, _, hr⟩ := hest R hR ξ hξ
  exact ⟨Est, hp, hr⟩


/-- The finite-λ upper part of `thm:compact-general-efficiency`, using one
actual n-record mechanism on the original sample space. The supremum over
K remains inside each sample size and includes the nonlinear target. -/
theorem exists_compact_finite_uniform_upper
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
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
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ Est : (n : ℕ) → Mechanism X (E m) n,
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
        mechanismRisk (Est n) (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
            (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e)) := by
  classical
  let anchor : K := ⟨hne.choose, hne.choose_spec⟩
  obtain ⟨F, _, R, _, _, _, _, k, _, _, _, _, _, _, Est, _, hp, hr, _⟩ :=
    M.exists_compact_finite_uniform_upper_with_zeroCalibration
      hC2 hK hne hKU hI ψ hψ W hW hκ hκ1 lam C hC hC0 hvalue
      Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hτ hshare hlambda anchor
  exact ⟨fun n => Est (k n) n, fun n => hp (k n) n, hr⟩


/-- The same sequence attains both compact maximum-risk upper bounds.
Continuity and strict positivity supply the benchmark's uniform lower
bound, and compactness supplies an actual maximizing parameter. -/
theorem exists_compact_finite_maxRisk_upper
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hvalue : ∀ t : U, t.val ∈ K →
      let M₀ := M.toCentralL1 t
      let A := dpAmbientScoreMap M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
        (fderiv ℝ ψ t.val) W ≤ ENNReal.ofReal (C t.val))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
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
  obtain ⟨Est, hprivate, hupper⟩ := M.exists_compact_finite_uniform_upper
    hC2 hK hne hKU hI ψ hψ W hW hκ hκ1 lam C hC (fun t ht => (hCpos t ht).le)
    hvalue Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hτ hshare hlambda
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
theorem exists_compact_finite_limsup_upper
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hvalue : ∀ t : U, t.val ∈ K →
      let M₀ := M.toCentralL1 t
      let A := dpAmbientScoreMap M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A
        (fderiv ℝ ψ t.val) W ≤ ENNReal.ofReal (C t.val))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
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
    M.exists_compact_finite_maxRisk_upper hC2 hK hne hKU hI ψ hψ W hW hκ hκ1 lam C hC hCpos
      hvalue Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hτ hshare hlambda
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

end C1DensityScoreModel

namespace DQMDensityModel
variable [StandardBorelSpace X] {μ : Measure X}
  {U : Set (E p)} (M : DQMDensityModel μ U)

/-- `thm:compact-general-efficiency`, `eq:compact-general-relative-risk`
and `eq:compact-general-minimax-risk` for every finite λ, including zero.
The actual DQM benchmark determines both minimax limits, and the same
original-budget n-record sequence attains both. No pilot, partition, kernel
limit, or risk bound is supplied. This uses only C¹ target smoothness and
pointwise positive Fisher information in addition to the L¹-C² model. -/
theorem exists_compact_finite_efficiency
    (hC2 : ContDiffOn ℝ 2 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hregular : K = closure (interior K))
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 1 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (lam : ℝ≥0)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t : U, t.val ∈ K →
      M.allRegimeEfficiencyConstant t κ lam (fderiv ℝ ψ t.val) W = ENNReal.ofReal (C t.val))
    (Φ : X → E d) (hΦ : Measurable Φ) (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (hΦcont : ContinuousOn (fun θ => ∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x)) K)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv *
      dist (∫ x, Φ x ∂μ.withDensity (fun x => M.density θ x))
        (∫ x, Φ x ∂μ.withDensity (fun x => M.density t x)))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ))) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel X n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        Tendsto (fun n => dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n) (Est n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) ∧
        Tendsto (fun n => dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
          ψ K C W n (ε n) (δ n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ε n) (δ n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) := by
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ0 : 0 ≤ κ := ge_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hWpsd : PositiveSemidefinite W := ⟨hW.1, fun h => by
    by_cases hh : h = 0
    · simp [hh]
    · exact (hW.2 h hh).le⟩
  let N := M.toC1DensityScoreModel (hC2.of_le (by norm_num))
  have hu := N.exists_compact_finite_limsup_upper hC2 hK hne hKU hI ψ hψ W hWpsd
    hκ0 hκ1 lam C hC hCpos (by
      intro t ht
      rw [← hCeq t ht, allRegimeEfficiencyConstant_coe]
      rfl) Φ hΦ hΦbound hΦcont Linv hinv ε δ hε hδ hτ hshare hlambda
  obtain ⟨θmax, hmaxK, hmax, Est, hprivate, hrelUpper, habsUpper, hrelMinUpper, habsMinUpper⟩ := hu
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  have hψd (θ : U) (hθ : θ.val ∈ K) : HasFDerivAt ψ (fderiv ℝ ψ θ.val) θ.val :=
    ((hψ.contDiffAt (M.open_domain.mem_nhds (hKU hθ))).differentiableAt (by norm_num)).hasFDerivAt
  have hCsub : ContinuousOn (fun θ : U => C θ.val) {θ : U | θ.val ∈ K} :=
    hC.comp continuous_subtype_val.continuousOn (fun θ hθ => hθ)
  have hlamENN : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n)))
      atTop (𝓝 (lam : ℝ≥0∞)) := by
    simpa only [Function.comp_def, ENNReal.ofReal_coe_nnreal] using
      ENNReal.continuous_ofReal.tendsto (lam : ℝ) |>.comp hlambda
  obtain ⟨θlo, hloK, hlomax, habsLower⟩ := M.exists_dpCompactMinimax_lower_max
    hK hne hKU hregular hI ψ hψd W hW ε δ hε hδ hγ0 hτ lam hlamENN hshare
    (fun θ : U => C θ.val) hCsub (fun θ hθ => (hCeq θ hθ).symm)
  have hmaxeq : C θlo.val = C θmax := le_antisymm (hmax _ hloK)
    (hlomax ⟨θmax, hKU hmaxK⟩ hmaxK)
  rw [hmaxeq] at habsLower
  have hrelLower := M.dpCompactRelativeMinimax_lower hne hKU hregular hI ψ hψd W hW
    ε δ hε hδ hγ0 hτ lam hlamENN hshare (fun θ : U => C θ.val)
    (fun θ hθ => hCpos θ.val hθ) hCsub (fun θ hθ => (hCeq θ hθ).symm)
  simp_rw [approxDPMinimaxRisk_subtype (fun θ => μ.withDensity (fun x => M.density θ x))
    ψ _ _ _ W hKU] at habsLower
  simp_rw [dpCompactRelativeMinimaxRisk_subtype
    (fun θ => μ.withDensity (fun x => M.density θ x)) ψ C _ _ _ W hKU] at hrelLower
  have hrelCompare : ∀ n, dpCompactRelativeMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x))
      ψ K C W n (ε n) (δ n) ≤
      dpCompactRelativeMaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ K C W n (ε n) (δ n) (Est n) :=
    fun n => iInf_le_of_le ⟨Est n, hprivate n⟩ le_rfl
  have habsCompare : ∀ n,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ε n) (δ n) W K ≤
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) W K :=
    fun n => mul_le_mul_right
      (approxDPMinimaxRisk_le (fun θ => μ.withDensity (fun x => M.density θ x)) ψ (Est n) (hprivate n) W K) _
  refine ⟨θmax, hmaxK, hmax, Est, hprivate, ?_, ?_, ?_, ?_⟩
  · exact tendsto_of_le_liminf_of_limsup_le
      (hrelLower.trans (liminf_le_liminf (Eventually.of_forall hrelCompare)
        (by isBoundedDefault) (by isBoundedDefault))) hrelUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le
      (habsLower.trans (liminf_le_liminf (Eventually.of_forall habsCompare)
        (by isBoundedDefault) (by isBoundedDefault))) habsUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le hrelLower hrelMinUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le habsLower habsMinUpper
      (by isBoundedDefault) (by isBoundedDefault)

end DQMDensityModel
end FormalDP
