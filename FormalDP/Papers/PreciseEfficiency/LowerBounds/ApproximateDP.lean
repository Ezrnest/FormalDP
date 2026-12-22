import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.PrivateStatistics.ApproximateDPTV
import FormalDP.Papers.PreciseEfficiency.Setup.DPFiniteProfile
import FormalDP.Papers.PreciseEfficiency.Setup.DPScales
import FormalDP.Papers.PreciseEfficiency.Setup.Priors
import FormalDP.Statistics.Decision.Risk
import FormalDP.Papers.PreciseEfficiency.LowerBounds.Sampling

/-!
# Papers / PreciseEfficiency / LowerBounds / ApproximateDP

Paper-level assembly for the central `(ε, δ)`-DP minimax lower-bound
quantifiers.  The finite Bayes functional remains an explicit input: this
file only performs the exact passage from that functional to the moving local
minimax risk and then to any concrete globally private release sequence.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace FormalDP

variable {p : ℕ}

/-! The following theorem is the DP analogue of the paper's local minimax
outer quantifier.  The scale is the manuscript's `dpSigmaSq`, while the prior
support and all nonnegative budget assumptions remain visible in the
statement. -/

/-
  A sequence-wise Bayes lower bound for every globally `(εₙ,δₙ)`-DP estimator
  kernel implies the corresponding lower bound for the local DP minimax risk.

  The prior may depend on `n`; it is only required to lie in the displayed
  local window eventually.  In particular, the privacy condition is still
  imposed on the entire data space, not just on that window.
-/
theorem approxDP_localMinimax_liminf_of_bayes_sequences
    {X : Type*} [MeasurableSpace X]
    (P : E p → Measure X) (θ₀ : E p)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (R τ : ℕ → ℝ≥0) (W : E p →L[ℝ] E p)
    (π : ℕ → Measure (E p)) [∀ n, IsProbabilityMeasure (π n)]
    (hT : ∀ᶠ n in atTop, ∀ᵐ θ ∂π n,
      θ ∈ localParameterWindow θ₀ (R n) (τ n)) (C : ℝ≥0∞)
    (hBayes : ∀ K : ∀ n,
      {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)},
      C ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ∫⁻ θ, iidQuadraticRisk P id (K n).val W θ ∂π n) atTop) :
    C ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
      approxDPMinimaxRisk P id n (ε n) (δ n) W
        (localParameterWindow θ₀ (R n) (τ n))) atTop := by
  exact approxDPMinimax_liminf_of_bayes_sequences P id ε δ hε hδ W
    (fun n => localParameterWindow θ₀ (R n) (τ n))
    (fun n => dpSigmaSq n (ε n) (δ n)) π hT C hBayes

/-! Combining the preceding paper-level Bayes-to-minimax step with the
mechanism/readout comparison gives the form used when a lower bound is tested
against an actual DP release.  The output space may vary with `n`. -/

/-
  A uniform local Bayes lower bound transfers to every sequence of mechanisms
  satisfying the full global `(εₙ,δₙ)`-DP constraint and every measurable
  readout.  The conclusion retains the exact `dpSigmaSq` normalization and
  the same local windows as the Bayes premise.
-/
theorem approxDP_local_mechanism_liminf_lowerBound_of_bayes
    {X : Type*} [MeasurableSpace X]
    (P : E p → Measure X) (θ₀ : E p)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (R τ : ℕ → ℝ≥0) (W : E p →L[ℝ] E p)
    (π : ℕ → Measure (E p)) [∀ n, IsProbabilityMeasure (π n)]
    (hT : ∀ᶠ n in atTop, ∀ᵐ θ ∂π n,
      θ ∈ localParameterWindow θ₀ (R n) (τ n)) (C : ℝ≥0∞)
    (hBayes : ∀ K : ∀ n,
      {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)},
      C ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ∫⁻ θ, iidQuadraticRisk P id (K n).val W θ ∂π n) atTop)
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (M : ∀ n, Mechanism X (Y n) n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (g : ∀ n, Y n → E p) (hg : ∀ n, Measurable (g n)) :
    C ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
      mechanismWorstCaseRisk P id (M n) (g n) W
        (localParameterWindow θ₀ (R n) (τ n))) atTop := by
  apply approxDP_mechanismSequence_risk_liminf_lowerBound P id ε δ W
    (fun n => localParameterWindow θ₀ (R n) (τ n))
    (fun n => dpSigmaSq n (ε n) (δ n))
  · exact approxDP_localMinimax_liminf_of_bayes_sequences P θ₀ ε δ hε hδ
      R τ W π hT C hBayes
  · exact hM
  · exact hg

/-! The classical sampling lower bound is independent of the privacy
constraint.  This adapter makes that fact available to the event-wise DP
minimax class, while retaining the fixed root-`n` window and the complete
budget sequence. -/

namespace DQMDensityModel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  {p : ℕ} {U : Set (E p)}

/-- A fixed root-`n` sampling lower bound for the approximate-DP minimax risk.
The proof is the nonprivate Fisher/van-Trees bound applied to every globally
`(ε n, δ n)`-DP estimator sequence.  The privacy budgets are retained in the
candidate class, but no asymptotic condition on them is needed for this
lower bound. -/
theorem sampling_fixedRadius_approxDP_minimax_lower
    (M : DQMDensityModel μ U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation (M.score θ₀)) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * approxDPMinimaxRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) id n (ε n) (δ n) W
        {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}) atTop := by
  let P : E p → Measure X :=
    fun θ => μ.withDensity fun x => M.density θ x
  let T : ℕ → Set (E p) := fun n =>
    {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}
  apply (approxDPMinimax_liminf_iff_sequences P id ε δ hε hδ W T
    (fun n : ℕ => (n : ℝ)) _).mpr
  intro K
  have hclass := M.sampling_fixedRadius_risk_liminf θ₀ W hW π hπ R hR
    (fun n : ℕ => (K n).val)
  simpa [P, T] using hclass

/-- The fixed-radius adapter yields the Fisher lower bound on every expanding
root-`n` window.  The budgets remain arbitrary nonnegative sequences: privacy
only restricts the estimator class, while the window-growth condition is
needed solely for the eventual set inclusion. -/
theorem sampling_expandingWindow_approxDP_minimax_lower
    (M : DQMDensityModel μ U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hF : PositiveDefinite (fisherInformation (M.score θ₀)))
    (r : ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation (M.score θ₀)))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * approxDPMinimaxRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) id n (ε n) (δ n) W
        {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ r n}) atTop := by
  let L := liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * approxDPMinimaxRisk
    (fun θ : E p => μ.withDensity fun x => M.density θ x) id n (ε n) (δ n) W
    {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ r n}) atTop
  obtain ⟨π, hπs⟩ := exists_smoothPrior_supported (p := p)
    (Metric.closedBall_mem_nhds (0 : E p) (by norm_num : (0 : ℝ) < 1))
  have hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1 := by
    intro θ hθ
    simpa only [Metric.mem_closedBall, dist_zero_right] using hπs hθ
  have hb : ∀ R : ℝ≥0, R ≠ 0 → ENNReal.ofReal (finiteInverseLoss
      (operatorMatrix p W)
      (operatorMatrix p (fisherInformation (M.score θ₀)) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤ L := by
    intro R hR
    have hfixed := M.sampling_fixedRadius_approxDP_minimax_lower θ₀ W hW π hπ R hR
      ε δ hε hδ
    apply hfixed.trans
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hr.eventually_ge_atTop (R : ℝ), eventually_gt_atTop (0 : ℕ)]
      with n hn hnpos
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply approxDPMinimaxRisk_mono_set
    intro θ hθ
    refine ⟨hθ.1, hθ.2.trans ?_⟩
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hnpos))).mpr
    simpa only [mul_comm] using hn
  have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using ht0.pow 2
  have hinfo :=
    (tendsto_const_nhds (x := operatorMatrix p (fisherInformation (M.score θ₀)))).add
      (ht.smul_const (operatorMatrix p (fisherInformation π.score)))
  simp only [zero_smul, add_zero] at hinfo
  have hc := ENNReal.continuous_ofReal.tendsto _ |>.comp
    ((finiteInverseLoss_continuousAt (operatorMatrix p W)
      ((operatorMatrix_posDef_iff _).mpr hF)).tendsto.comp hinfo)
  apply le_of_tendsto hc
  filter_upwards [] with k
  simpa only [Function.comp_def, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    hb ((k : ℝ≥0) + 1) (by positivity)

end DQMDensityModel

/-! The next interfaces stop at a finite two-point lower bound.  They use the
record-contraction theorem only to produce a testing constant; no claim is
made that this finite bound is already the full tangent-space lower bound. -/

theorem testingLowerBound_of_probabilityTV_le
    {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (d : ℝ≥0∞) (A : Set Y) (hA : MeasurableSet A)
    (hTV : probabilityTV P Q ≤ d) :
    1 - d ≤ Q A + P Aᶜ := by
  apply tsub_le_iff_right.mpr
  have hPA : P A ≤ Q A + d :=
    (probabilityTV_event_oneSided_le P Q A hA).trans
      (add_le_add_right hTV (Q A))
  calc
    1 = P A + P Aᶜ := by
      have hU : P Set.univ = 1 := measure_univ
      rw [← hU, measure_add_measure_compl hA]
    _ ≤ (Q A + d) + P Aᶜ := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left hPA (P Aᶜ)
    _ = Q A + P Aᶜ + d := by ac_rfl

/-! A TV contraction between the two output laws is enough for a weighted
quadratic pair-risk lower bound.  The output laws and the data laws are kept
separate, so the statement applies to arbitrary sample measures and does not
assume absolute continuity. -/

theorem quadraticRisk_pair_lower_of_probabilityTV_le
    {X : Type*} [MeasurableSpace X] {n p : ℕ}
    (K : EstimatorKernel X n p)
    (P Q : Measure (Dataset X n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a b : E p) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (d : ℝ≥0∞)
    (hTV : probabilityTV (K.kernel ∘ₘ P) (K.kernel ∘ₘ Q) ≤ d) :
    ENNReal.ofReal (⟪a - b, W (a - b)⟫ / 4) * (1 - d) ≤
      quadraticRisk K P W a + quadraticRisk K Q W b := by
  have hpair := quadraticRisk_pair_lower_of_testing
    (K.kernel ∘ₘ P) (K.kernel ∘ₘ Q) W hW a b (1 - d) (by
      intro s hs
      exact testingLowerBound_of_probabilityTV_le
        (K.kernel ∘ₘ P) (K.kernel ∘ₘ Q) d s hs hTV)
  have hP : (∫⁻ z, quadraticLoss W a z ∂(K.kernel ∘ₘ P)) =
      quadraticRisk K P W a := by
    unfold quadraticRisk mechanismRisk
    exact Measure.lintegral_bind K.kernel.aemeasurable
      (measurable_quadraticLoss W a).aemeasurable
  have hQ : (∫⁻ z, quadraticLoss W b z ∂(K.kernel ∘ₘ Q)) =
      quadraticRisk K Q W b := by
    unfold quadraticRisk mechanismRisk
    exact Measure.lintegral_bind K.kernel.aemeasurable
      (measurable_quadraticLoss W b).aemeasurable
  rw [hP, hQ] at hpair
  exact hpair

/-! The same pair-risk step can consume a finite-profile TV certificate
directly.  This formulation is independent of how that certificate was
obtained (in particular, it does not require a DP mechanism), so the record
contraction theorem can be composed with it without duplicating the testing
argument. -/

theorem quadraticRisk_pair_lower_of_dpFiniteProfile_le
    {X : Type*} [MeasurableSpace X] {n p : ℕ}
    (K : EstimatorKernel X n p)
    (P Q : Measure (Dataset X n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ε δ d : ℝ)
    (hTV : probabilityTV (K.kernel ∘ₘ P) (K.kernel ∘ₘ Q) ≤
      ENNReal.ofReal
        (dpFiniteProfileFactor n ε δ d - 1 + dpFiniteProfileDefect n ε δ d))
    (a b : E p) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (⟪a - b, W (a - b)⟫ / 4) *
        (1 - ENNReal.ofReal
          (dpFiniteProfileFactor n ε δ d - 1 +
            dpFiniteProfileDefect n ε δ d)) ≤
      quadraticRisk K P W a + quadraticRisk K Q W b := by
  exact quadraticRisk_pair_lower_of_probabilityTV_le K P Q a b W hW _ hTV

/-! The concrete DP specialization uses the exact finite record-contraction
factor and defect.  The postprocessing map is explicit, and its output TV is
obtained by deterministic data processing before invoking the pair-risk
bound. -/

theorem IsApproxDP.quadraticRisk_mixedIID_pair_lower
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n p : ℕ}
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a b : E p) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (g : Z → E p) (hg : Measurable g) :
    ENNReal.ofReal (⟪a - b, W (a - b)⟫ / 4) *
        (1 - ENNReal.ofReal
          ((recordContractionFactor ε (probabilityTV P Q).toReal ^ n).toReal - 1 +
            (recordContractionDefect ε δ (probabilityTV P Q).toReal n).toReal)) ≤
      quadraticRisk (M.postprocess g hg)
        (mixedIIDLaw P Q n n) W a +
      quadraticRisk (M.postprocess g hg)
        (mixedIIDLaw P Q 0 n) W b := by
  let K : EstimatorKernel X n p := M.postprocess g hg
  let R : Measure (Dataset X n) := mixedIIDLaw P Q n n
  let S : Measure (Dataset X n) := mixedIIDLaw P Q 0 n
  have hmap (V : Measure (Dataset X n)) :
      K.kernel ∘ₘ V = (M.kernel ∘ₘ V).map g := by
    ext A hA
    rw [Measure.bind_apply hA K.kernel.aemeasurable,
      Measure.map_apply hg hA,
      Measure.bind_apply (hg hA) M.kernel.aemeasurable]
    apply lintegral_congr
    intro s
    exact M.postprocess_event g hg s hA
  have htvM := probabilityTV_mixedIID_record_contraction P Q M hM hε hδ
  have htvK : probabilityTV (K.kernel ∘ₘ R) (K.kernel ∘ₘ S) ≤
      ENNReal.ofReal
        ((recordContractionFactor ε (probabilityTV P Q).toReal ^ n).toReal - 1 +
          (recordContractionDefect ε δ (probabilityTV P Q).toReal n).toReal) := by
    have hmaptv := probabilityTV_map_le (M.kernel ∘ₘ R) (M.kernel ∘ₘ S) g hg
    have htv' := hmaptv.trans htvM
    simpa only [hmap R, hmap S] using htv'
  have hpair := quadraticRisk_pair_lower_of_probabilityTV_le K R S a b W hW _ htvK
  simpa only [K, R, S] using hpair

/-! Rewriting the one-record TV distance by the manuscript's normalized
profile coordinate exposes the finite-profile factor and defect explicitly.
The equality is an input describing the chosen two-point local alternative;
the theorem therefore does not assert that every tangent direction admits
such a pair. -/

theorem IsApproxDP.quadraticRisk_mixedIID_pair_lower_dpFiniteProfile
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n p : ℕ}
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hn : 0 < n)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (d : ℝ) (hd : 0 ≤ d) (hγ : dpGamma ε δ ≠ 0)
    (hTV : (probabilityTV P Q).toReal = d / dpTau n ε δ)
    (a b : E p) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (g : Z → E p) (hg : Measurable g) :
    ENNReal.ofReal (⟪a - b, W (a - b)⟫ / 4) *
        (1 - ENNReal.ofReal
          (dpFiniteProfileFactor n ε δ d - 1 +
            dpFiniteProfileDefect n ε δ d)) ≤
      quadraticRisk (M.postprocess g hg)
        (mixedIIDLaw P Q n n) W a +
    quadraticRisk (M.postprocess g hg)
        (mixedIIDLaw P Q 0 n) W b := by
  have hκ : 0 ≤ dpKappa ε δ := dpKappa_nonneg_of_ne_zero hε hδ hγ
  have hκ1 : dpKappa ε δ ≤ 1 := dpKappa_le_one_of_ne_zero hε hδ hγ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase : 1 ≤ 1 + dpKappa ε δ * d / (n : ℝ) := by
    have hterm : 0 ≤ dpKappa ε δ * d / (n : ℝ) := by positivity
    linarith
  have hfactor : 0 ≤ dpFiniteProfileFactor n ε δ d := by
    unfold dpFiniteProfileFactor finiteProfileFactor
    exact pow_nonneg (by linarith) n
  have hfactor1 : 1 ≤ dpFiniteProfileFactor n ε δ d := by
    unfold dpFiniteProfileFactor finiteProfileFactor
    exact one_le_pow₀ hbase
  have hdefect : 0 ≤ dpFiniteProfileDefect n ε δ d := by
    by_cases hκ0 : dpKappa ε δ = 0
    · simp [dpFiniteProfileDefect, hκ0, hd]
    · rw [show dpFiniteProfileDefect n ε δ d =
          (1 - dpKappa ε δ) / dpKappa ε δ *
            (dpFiniteProfileFactor n ε δ d - 1) by
          exact dpFiniteProfileDefect_eq_of_share_ne_zero hκ0]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hκ1) hκ)
        (sub_nonneg.mpr hfactor1)
  have hpair := IsApproxDP.quadraticRisk_mixedIID_pair_lower
    M hM hε hδ P Q a b W hW g hg
  simpa only [hTV,
    recordContractionFactor_eq_dpFiniteProfileFactor hn hε hδ hd hγ,
    recordContractionDefect_eq_dpFiniteProfileDefect hn hε hδ hd hγ,
    ENNReal.toReal_ofReal hfactor, ENNReal.toReal_ofReal hdefect] using hpair

/-! A scalar minimax lower-bound adapter.  The hypothesis is deliberately a
universal output-TV certificate for the entire private class; a certificate
for one release only yields a lower bound for that release, not for the
minimax infimum. -/

theorem approxDPMinimaxRisk_ge_scalarPair_of_probabilityTV_le
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (n : ℕ) (ε δ : ℝ) (a b : ℝ) (T : Set ℝ)
    (ha : a ∈ T) (hb : b ∈ T) (d : ℝ≥0∞)
    (hTV : ∀ K : EstimatorKernel X n 1, IsApproxDP K ε δ →
      probabilityTV (K.kernel ∘ₘ iidLaw (P a) n)
        (K.kernel ∘ₘ iidLaw (P b) n) ≤ d) :
    ENNReal.ofReal ((a - b) ^ 2 / 8) * (1 - d) ≤
      approxDPMinimaxRisk P scalarE1 n ε δ
        (ContinuousLinearMap.id ℝ (E 1)) T := by
  rw [le_approxDPMinimaxRisk_iff]
  intro K hK
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    constructor
    · simp only [ContinuousLinearMap.adjoint_id]
    · intro z
      exact real_inner_self_nonneg
  have hpair := quadraticRisk_pair_lower_of_probabilityTV_le K
    (iidLaw (P a) n) (iidLaw (P b) n) (scalarE1 a) (scalarE1 b)
    (ContinuousLinearMap.id ℝ (E 1)) hW d (hTV K hK)
  have hsep :
      ENNReal.ofReal
          (⟪scalarE1 a - scalarE1 b,
            (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 a - scalarE1 b)⟫ / 4) =
        ENNReal.ofReal ((a - b) ^ 2 / 4) := by
    rw [show scalarE1 a - scalarE1 b = scalarE1 (a - b) by
      unfold scalarE1
      rw [sub_smul]]
    unfold scalarE1
    simp [ContinuousLinearMap.id_apply, norm_smul,
      EuclideanSpace.basisFun_apply]
  rw [hsep] at hpair
  have ha' := le_worstCaseQuadraticRisk P scalarE1 K
    (ContinuousLinearMap.id ℝ (E 1)) T a ha
  have hb' := le_worstCaseQuadraticRisk P scalarE1 K
    (ContinuousLinearMap.id ℝ (E 1)) T b hb
  have hsum :
      quadraticRisk K (iidLaw (P a) n)
          (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 a) +
        quadraticRisk K (iidLaw (P b) n)
          (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 b) ≤
      worstCaseQuadraticRisk P scalarE1 K
          (ContinuousLinearMap.id ℝ (E 1)) T +
        worstCaseQuadraticRisk P scalarE1 K
          (ContinuousLinearMap.id ℝ (E 1)) T :=
    by
      have ha'' : quadraticRisk K (iidLaw (P a) n)
          (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 a) ≤
          worstCaseQuadraticRisk P scalarE1 K
            (ContinuousLinearMap.id ℝ (E 1)) T := ha'
      have hb'' : quadraticRisk K (iidLaw (P b) n)
          (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 b) ≤
          worstCaseQuadraticRisk P scalarE1 K
            (ContinuousLinearMap.id ℝ (E 1)) T := hb'
      exact add_le_add ha'' hb''
  have htwice :
      ENNReal.ofReal ((a - b) ^ 2 / 4) * (1 - d) ≤
        2 * worstCaseQuadraticRisk P scalarE1 K
          (ContinuousLinearMap.id ℝ (E 1)) T := by
    exact hpair.trans (by simpa [two_mul, add_comm] using hsum)
  have hhalf :
      (ENNReal.ofReal ((a - b) ^ 2 / 4) * (1 - d)) / 2 ≤
        worstCaseQuadraticRisk P scalarE1 K
          (ContinuousLinearMap.id ℝ (E 1)) T := by
    apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).2
    simpa [mul_comm, two_mul] using htwice
  calc
    ENNReal.ofReal ((a - b) ^ 2 / 8) * (1 - d) =
        (ENNReal.ofReal ((a - b) ^ 2 / 4) * (1 - d)) / 2 := by
      have hreal : (a - b) ^ 2 / 8 = ((a - b) ^ 2 / 4) / 2 := by
        ring
      rw [hreal, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num only [ENNReal.ofReal_ofNat]
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      ac_rfl
    _ ≤ _ := hhalf

/-! The same finite pair certificate has a parameter-space independent form.
The scalar adapter above is retained for the manuscript's `E 1` notation;
this version is the reusable bridge for arbitrary parameter spaces, target
maps, and positive-semidefinite quadratic losses. -/

theorem approxDPMinimaxRisk_ge_pair_of_probabilityTV_le
    {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (target : Θ → E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W)
    (n : ℕ) (ε δ : ℝ) (a b : Θ) (T : Set Θ)
    (ha : a ∈ T) (hb : b ∈ T) (d : ℝ≥0∞)
    (hTV : ∀ K : EstimatorKernel X n p, IsApproxDP K ε δ →
      probabilityTV (K.kernel ∘ₘ iidLaw (P a) n)
        (K.kernel ∘ₘ iidLaw (P b) n) ≤ d) :
    ENNReal.ofReal (⟪target a - target b,
      W (target a - target b)⟫ / 8) * (1 - d) ≤
      approxDPMinimaxRisk P target n ε δ W T := by
  rw [le_approxDPMinimaxRisk_iff]
  intro K hK
  have hpair := quadraticRisk_pair_lower_of_probabilityTV_le K
    (iidLaw (P a) n) (iidLaw (P b) n) (target a) (target b)
    W hW d (hTV K hK)
  have ha' := le_worstCaseQuadraticRisk P target K W T a ha
  have hb' := le_worstCaseQuadraticRisk P target K W T b hb
  have hsum :
      quadraticRisk K (iidLaw (P a) n) W (target a) +
        quadraticRisk K (iidLaw (P b) n) W (target b) ≤
      worstCaseQuadraticRisk P target K W T +
        worstCaseQuadraticRisk P target K W T := by
    exact add_le_add ha' hb'
  have htwice :
      ENNReal.ofReal (⟪target a - target b,
          W (target a - target b)⟫ / 4) * (1 - d) ≤
        2 * worstCaseQuadraticRisk P target K W T := by
    exact hpair.trans (by simpa [two_mul, add_comm] using hsum)
  have hhalf :
      (ENNReal.ofReal (⟪target a - target b,
          W (target a - target b)⟫ / 4) * (1 - d)) / 2 ≤
        worstCaseQuadraticRisk P target K W T := by
    apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).2
    simpa [mul_comm, two_mul] using htwice
  calc
    ENNReal.ofReal (⟪target a - target b,
        W (target a - target b)⟫ / 8) * (1 - d) =
        (ENNReal.ofReal (⟪target a - target b,
          W (target a - target b)⟫ / 4) * (1 - d)) / 2 := by
      have hreal :
          ⟪target a - target b, W (target a - target b)⟫ / 8 =
            (⟪target a - target b, W (target a - target b)⟫ / 4) / 2 := by
        ring
      rw [hreal, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num only [ENNReal.ofReal_ofNat]
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      ac_rfl
    _ ≤ _ := hhalf

/-! The record-contraction certificate can be quantified over the whole
approximate-DP estimator class.  This is the finite-sample minimax bridge
used before any local profile or asymptotic argument: the two model laws are
fixed, while the output-TV bound is supplied uniformly for every private
estimator by the mixed-iid replacement recursion. -/

theorem approxDPMinimaxRisk_ge_pair_of_recordContraction
    {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (target : Θ → E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W)
    (n : ℕ) (ε δ : ℝ) (a b : Θ) (T : Set Θ)
    (ha : a ∈ T) (hb : b ∈ T) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ENNReal.ofReal (⟪target a - target b,
      W (target a - target b)⟫ / 8) *
        (1 - ENNReal.ofReal
          ((recordContractionFactor ε
              (probabilityTV (P a) (P b)).toReal ^ n).toReal - 1 +
            (recordContractionDefect ε δ
              (probabilityTV (P a) (P b)).toReal n).toReal)) ≤
      approxDPMinimaxRisk P target n ε δ W T := by
  apply approxDPMinimaxRisk_ge_pair_of_probabilityTV_le
    P target W hW n ε δ a b T ha hb _
  intro K hK
  simpa [mixedIIDLaw, iidLaw] using
    (probabilityTV_mixedIID_record_contraction
      (P a) (P b) K hK hε hδ)

namespace CentralDQMDensityModel

/-- The general-target fixed-radius Fisher lower bound for the entire global
approximate-DP mechanism class. The budgets are arbitrary nonnegative
sequences; the statistical lower bound itself does not use privacy. -/
theorem sampling_fixedRadius_target_approxDP_minimax_lower
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p (pullbackWeight J W))
      (operatorMatrix p (fisherInformation M.score) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * approxDPMinimaxRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) ψ n (ε n) (δ n) W
        {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}) atTop := by
  apply (approxDPMinimax_liminf_iff_sequences _ ψ ε δ hε hδ W _ _ _).mpr
  intro K
  exact M.sampling_fixedRadius_target_risk_liminf ψ J hψ W hW π hπ R hR
    (fun n => (K n).val)

/-- General-target sampling lower bound on every expanding root-n ball.
The minimax infimum remains inside the sample-size limit and ranges over all
globally private kernels; rank-deficient derivatives and PSD losses remain
allowed. Original score-window and σ-normalization conversion is downstream. -/
theorem sampling_expandingWindow_target_approxDP_minimax_lower
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (hF : PositiveDefinite (fisherInformation M.score))
    (r : ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p (pullbackWeight J W))
      (operatorMatrix p (fisherInformation M.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * approxDPMinimaxRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) ψ n (ε n) (δ n) W
        {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ r n}) atTop := by
  apply (approxDPMinimax_liminf_iff_sequences _ ψ ε δ hε hδ W _ _ _).mpr
  intro K
  exact M.sampling_expandingWindow_target_risk_liminf ψ J hψ W hW hF r hr
    (fun n => (K n).val)

end CentralDQMDensityModel

namespace DQMDensityModel

/-- The general-target fixed-radius Fisher lower bound for the entire global
approximate-DP mechanism class. The budgets are arbitrary nonnegative
sequences; the statistical lower bound itself does not use privacy. -/
theorem sampling_fixedRadius_target_approxDP_minimax_lower
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p (pullbackWeight J W))
      (operatorMatrix p (fisherInformation (M.score θ₀)) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * approxDPMinimaxRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) ψ n (ε n) (δ n) W
        {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}) atTop := by
  exact (M.toCentralDQM θ₀).sampling_fixedRadius_target_approxDP_minimax_lower ψ J hψ W hW π hπ R hR ε δ hε hδ

/-- General-target sampling lower bound on every expanding root-n ball.
The minimax infimum remains inside the sample-size limit and ranges over all
globally private kernels; rank-deficient derivatives and PSD losses remain
allowed. Original score-window and σ-normalization conversion is downstream. -/
theorem sampling_expandingWindow_target_approxDP_minimax_lower
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (hF : PositiveDefinite (fisherInformation (M.score θ₀)))
    (r : ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p (pullbackWeight J W))
      (operatorMatrix p (fisherInformation (M.score θ₀)))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * approxDPMinimaxRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) ψ n (ε n) (δ n) W
        {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ r n}) atTop := by
  exact (M.toCentralDQM θ₀).sampling_expandingWindow_target_approxDP_minimax_lower ψ J hψ W hW hF r ε δ hε hδ hr

end DQMDensityModel
end FormalDP
