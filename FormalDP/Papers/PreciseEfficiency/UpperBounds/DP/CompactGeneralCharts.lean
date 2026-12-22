import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactRisk
import FormalDP.Statistics.DensityModels.TangentGeometry

/-!
# Local count-profile bounds on moving score windows

The continuity and actual count-risk steps of `lem:compact-general-charts`.
It retains the original
model's moving half-L¹ windows and only uses regularity on the chosen chart's
open domain. Selection from the actual canonical partition constant is
assembled separately in `Efficiency/DP/CompactGeneralCharts`. The actual
partition release is globally private and has exactly the calibrated-count
risk under the identified one-record cell law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP.C1DensityScoreModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p m d : ℕ}
  {U : Set (E p)} (M : C1DensityScoreModel μ U)

/-- One actual count-profile kernel with a strict anchor bound extends to
an open chart on the original moving score windows. A chart is only assumed
smooth on its own open domain, so its totalization elsewhere is irrelevant. -/
theorem countProfile_chart_neighborhood
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (q : E p → CategoricalParameter d) {V : Set (E p)} (hV : IsOpen V)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) V)
    (J : E p → E p →L[ℝ] E m) (hJ : ContinuousOn J K)
    (C : E p → ℝ) (hC : ContinuousOn C K)
    (t₀ : K) (ht₀ : t₀.val ∈ V) {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hlam : 0 ≤ lam)
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 < ρ) (R ξ : ℝ)
    (hball : ∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ R → weightedNorm W (J t h - 0) ≤ ρ)
    (hanchor : ∀ h, M.scoreTangentNorm t₀.val h ≤ R →
      dpCompactProjectedRisk L W ρ
        (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t₀.val h) (J t₀.val h) < C t₀.val + ξ) :
    ∃ O : Set (E p), IsOpen O ∧ t₀.val ∈ O ∧ O ⊆ V ∧
      ∀ t ∈ K, t ∈ O → ∀ h, M.scoreTangentNorm t h ≤ R →
        dpCompactProjectedRisk L W ρ
          (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t h) (J t h) < C t + ξ := by
  let S : Set (K × E p) := {z | M.scoreTangentNorm z.1.val z.2 ≤ R}
  let P := fun z : K × E p => dpCompactCountInput q
    (fderiv ℝ (fun t => (q t).val)) lam z.1.val z.2
  let θ := fun z : K × E p => J z.1.val z.2
  let r := fun z : K × E p => dpCompactProjectedRisk L W ρ (P z) (θ z) - C z.1.val - ξ
  have hqc : ContinuousAt q t₀.val :=
    by
      exact tendsto_subtype_rng.mpr (hq.continuousOn.continuousAt (hV.mem_nhds ht₀))
  have hBc : ContinuousAt (fderiv ℝ (fun t => (q t).val)) t₀.val :=
    (hq.continuousOn_fderiv_of_isOpen hV le_rfl).continuousAt (hV.mem_nhds ht₀)
  have hθ : Continuous θ := (hJ.restrict.comp continuous_fst).clm_apply continuous_snd
  have hCc : Continuous (fun z : K × E p => C z.1.val) := hC.restrict.comp continuous_fst
  have hr : ∀ h, M.scoreTangentNorm t₀.val h ≤ R → ContinuousWithinAt r S (t₀, h) := by
    intro h hh
    let z : S := ⟨(t₀, h), hh⟩
    have hPc : ContinuousAt (fun z : S => P z.val) z := by
      have hi : ContinuousAt (Function.uncurry
          (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam)) (t₀.val, h) :=
        dpCompactCountInput_continuousAt q (fderiv ℝ (fun t => (q t).val)) hqc hBc hlam h
      have hc : ContinuousAt (fun z : S => (z.val.1.val, z.val.2)) z :=
        (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).continuousAt.prodMk
          (continuous_snd.comp continuous_subtype_val).continuousAt)
      have hh := hi.comp_of_eq hc rfl
      apply hh.congr
      exact Eventually.of_forall (fun _ => rfl)
    have hθc : ContinuousAt (fun z : S => θ z.val) z :=
      (hθ.comp continuous_subtype_val).continuousAt
    have hb (a : S) : weightedNorm W (θ a.val - 0) ≤ ρ :=
      hball a.val.1.val a.val.1.property a.val.2 a.property
    have hrc := dpCompactProjectedRisk_continuousAt L hκ hκ1 W hW hρ
      (fun z : S => P z.val) (fun z : S => θ z.val) z hPc hθc hb
    apply (continuousWithinAt_iff_continuousAt_restrict r (show (t₀, h) ∈ S from hh)).mpr
    exact (hrc.sub (hCc.comp continuous_subtype_val).continuousAt).sub_const ξ
  have he := M.scoreTangentNorm_eventually_lt hK hKU hI R r t₀ hr (by
    intro h hh
    change dpCompactProjectedRisk L W ρ _ _ - C t₀.val - ξ < 0
    linarith [hanchor h hh])
  obtain ⟨N, hNsub, hN, htN⟩ := mem_nhds_iff.mp he
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.mp hN
  refine ⟨O ∩ V, hO.inter hV, ⟨?_, ht₀⟩, inter_subset_right, ?_⟩
  · change t₀ ∈ Subtype.val ⁻¹' O
    rw [hON]
    exact htN
  · intro t ht hto h hh
    have hn : (⟨t, ht⟩ : K) ∈ N := by rw [← hON]; exact hto.1
    have he := hNsub hn h hh
    change dpCompactProjectedRisk L W ρ _ _ - C t - ξ < 0 at he
    linarith


/-- Actual calibrated-count risk converges uniformly on the model's original
moving score windows. Projection bounds are required only on those windows,
not on an enclosing Euclidean ball. -/
theorem countProfile_chart_risk_uniform
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (q : E p → CategoricalParameter d) {V : Set (E p)} (hV : IsOpen V)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) V) (hKV : K ⊆ V)
    (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (ε δ : ℕ → ℝ) {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (J : E p → E p →L[ℝ] E m) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ≥0)
    (hball : ∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
      weightedNorm W (J t h - 0) ≤ ρ) :
    ∀ e > 0, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
      |dpCompactProjectedRisk L W ρ (dpCompactCountSample q κ (ε n) (δ n) (b n) t h) (J t h) -
       dpCompactProjectedRisk L W ρ
         (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t h) (J t h)| < e := by
  obtain ⟨A, hA, hbound⟩ := M.scoreTangentNorm_uniform_radius hK hKU hI
  let H : Set (E p) := Metric.closedBall 0 (A * (R : ℝ))
  let S : Set (K × E p) := {z | M.scoreTangentNorm z.1.val z.2 ≤ (R : ℝ)}
  have hstate := dpCompact_countChannelState_uniform q hV hq hK hKV
    (show IsCompact H from isCompact_closedBall _ _) b (a := 1) (by norm_num) hb
    ε δ hκ hκ1 hε hδ hτ hshare hlambda
  let P := fun n (z : S) => dpCompactCountSample q κ (ε n) (δ n) (b n) z.val.1.val z.val.2
  let Q := fun (_ : ℕ) (z : S) =>
    dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam z.val.1.val z.val.2
  have hPQ : TendstoUniformlyOn (fun n z => boundedLipschitzDist (P n z) (Q n z))
      (fun _ => 0) atTop univ := by
    rw [Metric.tendstoUniformlyOn_iff] at hstate ⊢
    intro e he
    filter_upwards [hstate e he] with n hn z _
    have hdir : z.val.2 ∈ H := by
      simp only [H, Metric.mem_closedBall, dist_zero_right]
      exact (hbound z.val.1.val z.val.1.property z.val.2).trans
        (mul_le_mul_of_nonneg_left z.property hA.le)
    have hi := hn (z.val.1.val, z.val.2) ⟨z.val.1.property, hdir⟩
    simpa only [P, Q, dpCompactCountSample, dpCompactCountInput, one_mul] using hi
  have hu := dpCompactProjectedRisk_tendstoUniformlyOn hκ hκ1 (fun _ (_ : S) => L)
    W hW hρ P Q (fun _ z => J z.val.1.val z.val.2)
    (fun _ z => hball z.val.1.val z.val.1.property z.val.2 z.property) hPQ
  rw [Metric.tendstoUniformlyOn_iff] at hu
  intro e he
  filter_upwards [hu e he] with n hn t ht h hh
  have hi := hn (⟨(⟨t, ht⟩, h), hh⟩ : S) (mem_univ _)
  simpa only [P, Q, Real.dist_eq, zero_sub, abs_neg] using hi

/-- Gaussian completion transfers projected risk uniformly on the original
model's moving score windows at any fixed positive block fraction. The
Gaussian comparison uses `h / b_a` and the actual count law keeps `t + σ₂ h`;
no full-rank condition on the chosen partition is added. -/
theorem countProfile_completed_chart_risk_uniform
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (q : E p → CategoricalParameter d) {V : Set (E p)} (hV : IsOpen V)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) V) (hKV : K ⊆ V)
    (b : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (J : E p → E p →L[ℝ] E m) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ≥0)
    (hball : ∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
      weightedNorm W (J t h - 0) ≤ ρ) :
    ∀ e > 0, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
      |dpCompactProjectedRisk L W ρ (dpCompactCompletedCountSample q κ (ε n) (δ n) (b n) a lam t h)
         (J t ((dpBlockOutputScale a lam)⁻¹ • h)) -
       dpCompactProjectedRisk L W ρ
         (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t
           ((dpBlockOutputScale a lam)⁻¹ • h))
         (J t ((dpBlockOutputScale a lam)⁻¹ • h))| < e := by
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  have hbpos := dpBlockOutputScale_pos ha.le hlam
  have hbinv : (dpBlockOutputScale a lam)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_dpBlockOutputScale ha.le ha1 hlam)
  have hshrink (t h : E p) :
      M.scoreTangentNorm t ((dpBlockOutputScale a lam)⁻¹ • h) ≤ M.scoreTangentNorm t h := by
    unfold scoreTangentNorm
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) hbinv) (by norm_num)
  obtain ⟨A, hA, hbound⟩ := M.scoreTangentNorm_uniform_radius hK hKU hI
  let H : Set (E p) := Metric.closedBall 0 (A * (R : ℝ))
  let S : Set (K × E p) := {z | M.scoreTangentNorm z.1.val z.2 ≤ (R : ℝ)}
  have hstate := dpCompact_countChannelState_completed_uniform q hV hq hK hKV
    (show IsCompact H from isCompact_closedBall _ _) b ha ha1 hb
    ε δ hκ hκ1 hε hδ hτ hshare hlambda
  let P := fun n (z : S) =>
    dpCompactCompletedCountSample q κ (ε n) (δ n) (b n) a lam z.val.1.val z.val.2
  let Q := fun (_ : ℕ) (z : S) =>
    dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam z.val.1.val ((dpBlockOutputScale a lam)⁻¹ • z.val.2)
  have hPQ : TendstoUniformlyOn (fun n z => boundedLipschitzDist (P n z) (Q n z))
      (fun _ => 0) atTop univ := by
    rw [Metric.tendstoUniformlyOn_iff] at hstate ⊢
    intro e he
    filter_upwards [hstate e he] with n hn z _
    have hdir : z.val.2 ∈ H := by
      simp only [H, Metric.mem_closedBall, dist_zero_right]
      exact (hbound z.val.1.val z.val.1.property z.val.2).trans
        (mul_le_mul_of_nonneg_left z.property hA.le)
    have hi := hn (z.val.1.val, z.val.2) ⟨z.val.1.property, hdir⟩
    simpa only [P, Q, dpCompactCompletedCountSample, dpCompactCountInput,
      countStateLimitLaw_completed_mean _ _ ha.le hlam] using hi
  have hu := dpCompactProjectedRisk_tendstoUniformlyOn hκ hκ1 (fun _ (_ : S) => L)
    W hW hρ P Q (fun _ z => J z.val.1.val ((dpBlockOutputScale a lam)⁻¹ • z.val.2))
    (fun _ z => hball z.val.1.val z.val.1.property _
      ((hshrink z.val.1.val z.val.2).trans z.property)) hPQ
  rw [Metric.tendstoUniformlyOn_iff] at hu
  intro e he
  filter_upwards [hu e he] with n hn t ht h hh
  have hi := hn (⟨(⟨t, ht⟩, h), hh⟩ : S) (mem_univ _)
  simpa only [P, Q, Real.dist_eq, zero_sub, abs_neg] using hi

end FormalDP.C1DensityScoreModel

namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {d m p n : ℕ} {κ : ℝ}

/-- The projected count chart applied to the cell labels of the original
records. The center and partition are fixed for this release. -/
def dpCompactPartitionRelease
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (q₀ : CategoricalParameter d) (f : X → Option (Fin d)) (hf : Measurable f)
    (ε δ : ℝ) (W : E m →L[ℝ] E m) (ρ : ℝ) : EstimatorKernel X n m :=
  (countStateCenteredRelease (dpCompactProjectedKernel L W ρ) q₀
    (dpCalibratedEta κ ε δ)).mapRecords f hf

/-- Global record-level privacy for the actual partition release, including
zero budgets and without model or smoothness assumptions. -/
theorem dpCompactPartitionRelease_isApproxDP
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (q₀ : CategoricalParameter d) (f : X → Option (Fin d)) (hf : Measurable f)
    {ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (W : E m →L[ℝ] E m) (ρ : ℝ) :
    IsApproxDP (dpCompactPartitionRelease (n := n) L q₀ f hf ε δ W ρ) ε δ :=
  Mechanism.mapRecords_isApproxDP _ f hf hε hδ
    (countStateCenteredRelease_isApproxDP (dpCompactProjectedKernel L W ρ) q₀ hκ hκ1 hε hδ)

/-- Exact extended iid risk on the original observation space equals the
calibrated count risk whenever the one-record cell law is identified. -/
theorem dpCompactPartitionRelease_quadraticRisk
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (q : E p → CategoricalParameter d) (f : X → Option (Fin d)) (hf : Measurable f)
    (ε δ : ℝ) (t h : E p) (P : Measure X) [IsProbabilityMeasure P]
    (hP : P.map f = categoricalLaw (q (t + Real.sqrt (dpSigmaSq n ε δ) • h)))
    (W : E m →L[ℝ] E m) (ρ : ℝ) (θ : E m) :
    quadraticRisk (dpCompactPartitionRelease (n := n) L (q t) f hf ε δ W ρ)
        (iidLaw P n) W θ =
      profileRisk (dpCompactProjectedKernel L W ρ) (dpCompactCountSample q κ ε δ n t h)
        (quadraticLoss W θ) := by
  have heq : quadraticRisk (dpCompactPartitionRelease (n := n) L (q t) f hf ε δ W ρ)
      (iidLaw P n) W θ =
      quadraticRisk (countStateCenteredRelease (dpCompactProjectedKernel L W ρ) (q t)
        (dpCalibratedEta κ ε δ))
        (iidLaw (categoricalLaw (q (t + Real.sqrt (dpSigmaSq n ε δ) • h))) n) W θ := by
    simp only [quadraticRisk, mechanismRisk_iidOutputLaw _ _ _ (measurable_quadraticLoss W θ)]
    rw [dpCompactPartitionRelease, iidOutputLaw, Mechanism.mapRecords_iidLaw, hP]
    rfl
  rw [heq, quadraticRisk, countStateCenteredRelease_mechanismRisk _ _ _ _ _
    (measurable_quadraticLoss W θ)]
  simp only [dpCompactCountSample, countChannelStateLaw_eq_countStateLaw_map]

end FormalDP
