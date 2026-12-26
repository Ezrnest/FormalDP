import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactGeneralSamplingReadout
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactGeneralSamplingRelease
import FormalDP.Analysis.LocalInverse

/-!
# Full compact sampling risk for general models

The three-term uniform risk bound in the sampling branch of
`thm:compact-general-efficiency`. The model constructs the finite atlas and
all readouts. The true cell maps, including zero cell probabilities, control
sampling covariance and bias for every pilot history. The only remaining
stochastic quantity is the actual pilot's fourth localization risk.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix RealInnerProductSpace Topology
namespace FormalDP
/-- Actual multinomial covariance after a linear count-space readout. -/
def dpCompactSamplingReadoutCovariance {d m : ℕ}
    (T : CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (v : E d)
    (W : E m →L[ℝ] E m) : ℝ :=
  let L := T.comp countStateCenteredLinearEmbedding
  Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix L *
    categoricalCovariance v * (rectangularOperatorMatrix L).transpose))

set_option maxHeartbeats 800000 in
/-- Bounded readouts and compact cell coordinates give a uniform covariance
modulus, even when the readout selection is merely measurable. -/
theorem dpCompactSamplingReadoutCovariance_variation {d p m : ℕ}
    {K : Set (E p)} (hK : IsCompact K) (g : E p → E d) (hg : ContinuousOn g K)
    (W : E m →L[ℝ] E m) (B : ℝ) :
    ∀ e > 0, ∃ A ≥ 0, ∀ T : CountChannelCentered (Option (Fin d)) →L[ℝ] E m,
      ‖T‖ ≤ B → ∀ t θ : K,
      |dpCompactSamplingReadoutCovariance T (g θ.val) W -
        dpCompactSamplingReadoutCovariance T (g t.val) W| ≤ e + A * dist t θ ^ 4 := by
  let Q := Metric.closedBall (0 : CountChannelCentered (Option (Fin d)) →L[ℝ] E m) B
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : Q × K → ℝ := fun x => dpCompactSamplingReadoutCovariance x.1.val (g x.2.val) W
  have hA : Continuous (fun T : Q => rectangularOperatorMatrix
      (T.val.comp countStateCenteredLinearEmbedding)) :=
    rectangularOperatorMatrix_continuous.comp (continuous_subtypeVal.clm_comp continuous_const)
  have hV : Continuous (fun t : K => categoricalCovariance (g t.val)) := by
    apply continuous_matrix
    intro i j
    have hi : Continuous (fun t : K => (g t.val) i) := (PiLp.continuous_apply 2 _ i).comp hg.restrict
    have hj : Continuous (fun t : K => (g t.val) j) := (PiLp.continuous_apply 2 _ j).comp hg.restrict
    by_cases hij : i = j
    · simpa only [categoricalCovariance, Matrix.sub_apply, Matrix.diagonal,
        Matrix.vecMulVec, Matrix.of_apply, hij, ite_true, Pi.mul_apply] using hj.fun_sub (hj.fun_mul hj)
    · simpa only [categoricalCovariance, Matrix.sub_apply, Matrix.diagonal,
        Matrix.vecMulVec, Matrix.of_apply, hij, ite_false, Pi.mul_apply] using continuous_const.fun_sub (hi.fun_mul hj)
  have hF : Continuous F := (continuous_const.matrix_mul
    (((hA.comp continuous_fst).matrix_mul (hV.comp continuous_snd)).matrix_mul
      (hA.comp continuous_fst).matrix_transpose)).matrix_trace
  intro e he
  obtain ⟨A, hA0, hb⟩ := continuous_difference_le_fourthPower F hF e he
  refine ⟨A, hA0, ?_⟩
  intro T hT t θ
  let TQ : Q := ⟨T, by simpa only [Q, Metric.mem_closedBall, dist_zero_right] using hT⟩
  simpa only [F, TQ, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_comm θ.val t.val] using
    hb (TQ, θ) (TQ, t)

end FormalDP

namespace FormalDP
set_option maxHeartbeats 1000000 in
/-- All three physical-risk terms are controlled uniformly for a finite
family of smooth raw cell maps and bounded calibrated measurable readouts.
The true cell map is evaluated at θ even when θ is outside the pilot's chart. -/
theorem dpCompactSampling_readout_components
    {I : Type*} [Fintype I] {p m : ℕ} (d : I → ℕ)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (g : (i : I) → E p → E (d i)) (hg : ∀ i, ContDiffOn ℝ 2 (g i) U)
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (T : (i : I) → K → CountChannelCentered (Option (Fin (d i))) →L[ℝ] E m)
    (j : K → I) {B : ℝ} (hB : 0 ≤ B) (hT : ∀ i t, ‖T i t‖ ≤ B)
    (hder : ∀ t h, T (j t) t (countStateCenteredEmbedding (fderiv ℝ (g (j t)) t.val h)) =
      fderiv ℝ ψ t.val h)
    (W : E m →L[ℝ] E m) (κ : ℝ) (C : E p → ℝ) (hC : ContinuousOn C K) (ξ : ℝ)
    (hdiag : ∀ t, dpCompactSamplingReadoutCovariance (T (j t) t) (g (j t) t.val) W ≤ C t.val + ξ) :
    ∃ D ≥ 0, ∃ V ≥ 0, ∀ e > 0, ∃ A ≥ 0, ∀ t θ : K,
      dpCompactSamplingReadoutCovariance (T (j t) t) (g (j t) θ.val) W ≤
        C θ.val + ξ + e + A * dist t θ ^ 4 ∧
      (linearProfileNoise (T (j t) t) κ).weightedSecondMoment W ≤ V ∧
      (let z := ψ θ.val - ψ t.val - T (j t) t
        (countStateCenteredEmbedding (g (j t) θ.val - g (j t) t.val));
        ⟪z, W z⟫ ≤ D * dist t θ ^ 4) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hrem (i : I) := compact_contDiff_quadratic_remainder hU (hg i) hK hKU
  choose a ha hrem using hrem
  obtain ⟨b, hb, hψrem⟩ := compact_contDiff_quadratic_remainder hU hψ hK hKU
  let S : ℝ := ∑ i : I, B * ‖countStateCenteredLinearEmbedding (d := d i)‖ * a i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg hB (norm_nonneg _)) (ha i))
  have hSi (i : I) : B * ‖countStateCenteredLinearEmbedding (d := d i)‖ * a i ≤ S :=
    Finset.single_le_sum (fun k _ => mul_nonneg (mul_nonneg hB
      (norm_nonneg (countStateCenteredLinearEmbedding (d := d k)))) (ha k)) (Finset.mem_univ i)
  have hnorm (t θ : K) : ‖ψ θ.val - ψ t.val - T (j t) t
      (countStateCenteredEmbedding (g (j t) θ.val - g (j t) t.val))‖ ≤ (b + S) * dist t θ ^ 2 := by
    let L := (T (j t) t).comp countStateCenteredLinearEmbedding
    have hL : ‖L‖ ≤ B * ‖countStateCenteredLinearEmbedding (d := d (j t))‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hT (j t) t) (norm_nonneg _))
    have hder' : L (fderiv ℝ (g (j t)) t.val (θ.val - t.val)) =
        fderiv ℝ ψ t.val (θ.val - t.val) := hder t _
    have he : ψ θ.val - ψ t.val - T (j t) t
        (countStateCenteredEmbedding (g (j t) θ.val - g (j t) t.val)) =
        (ψ θ.val - ψ t.val - fderiv ℝ ψ t.val (θ.val - t.val)) -
          L (g (j t) θ.val - g (j t) t.val - fderiv ℝ (g (j t)) t.val (θ.val - t.val)) := by
      rw [map_sub L, hder']
      change ψ θ.val - ψ t.val - L (g (j t) θ.val - g (j t) t.val) = _
      abel
    rw [he]
    calc
      _ ≤ ‖ψ θ.val - ψ t.val - fderiv ℝ ψ t.val (θ.val - t.val)‖ +
          ‖L (g (j t) θ.val - g (j t) t.val - fderiv ℝ (g (j t)) t.val (θ.val - t.val))‖ := norm_sub_le _ _
      _ ≤ b * dist θ.val t.val ^ 2 +
          (B * ‖countStateCenteredLinearEmbedding (d := d (j t))‖) *
            (a (j t) * dist θ.val t.val ^ 2) :=
        add_le_add (hψrem t t.property θ θ.property)
          ((L.le_opNorm _).trans (mul_le_mul hL (hrem (j t) t t.property θ θ.property)
            (norm_nonneg _) (by positivity)))
      _ ≤ (b + S) * dist t θ ^ 2 := by
        rw [dist_comm θ.val t.val, ← mul_assoc]
        simp only [← Subtype.dist_eq]
        nlinarith [mul_le_mul_of_nonneg_right (hSi (j t)) (sq_nonneg (dist t θ))]
  have hnoise (i : I) := linearProfileNoise_weightedSecondMoment_bounded_on_compact
    (id : (CountChannelCentered (Option (Fin (d i))) →L[ℝ] E m) → _)
    continuous_id (Metric.closedBall 0 B) (isCompact_closedBall _ _) κ W
  choose v hv hvbound using hnoise
  let V : ℝ := ∑ i : I, v i
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => hv i)
  have hVi (i : I) : v i ≤ V := Finset.single_le_sum (fun k _ => hv k) (Finset.mem_univ i)
  refine ⟨‖W‖ * (b + S) ^ 2, by positivity, V, hV, ?_⟩
  intro e he
  have hcov (i : I) := dpCompactSamplingReadoutCovariance_variation hK (g i)
    ((hg i).continuousOn.mono hKU) W B (e / 2) (half_pos he)
  choose c hc hcov using hcov
  obtain ⟨c₀, hc₀, hCdiff⟩ := continuous_difference_le_fourthPower (fun t : K => C t.val)
    hC.restrict (e / 2) (half_pos he)
  let A := (∑ i : I, c i) + c₀
  have hAi (i : I) : c i + c₀ ≤ A := by
    have hi : c i ≤ ∑ k : I, c k := Finset.single_le_sum (fun k _ => hc k) (Finset.mem_univ i)
    dsimp [A]
    linarith
  refine ⟨A, add_nonneg (Finset.sum_nonneg (fun i _ => hc i)) hc₀, ?_⟩
  intro t θ
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (le_abs_self _).trans (hcov (j t) (T (j t) t) (hT (j t) t) t θ)
    have h2 := (le_abs_self _).trans (hCdiff t θ)
    have h3 := mul_le_mul_of_nonneg_right (hAi (j t)) (pow_nonneg (dist_nonneg : 0 ≤ dist t θ) 4)
    linarith [hdiag t]
  · exact (hvbound (j t) (T (j t) t)
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hT (j t) t)).trans (hVi (j t))
  · dsimp only
    let z := ψ θ.val - ψ t.val - T (j t) t
      (countStateCenteredEmbedding (g (j t) θ.val - g (j t) t.val))
    have hz : ‖z‖ ^ 2 ≤ (b + S) ^ 2 * dist t θ ^ 4 := by
      have hh := (sq_le_sq₀ (norm_nonneg z) (mul_nonneg (add_nonneg hb hS) (sq_nonneg _))).mpr (hnorm t θ)
      simpa only [mul_pow, ← pow_mul] using hh
    have hi := (real_inner_le_norm z (W z)).trans
      (mul_le_mul_of_nonneg_left (W.le_opNorm z) (norm_nonneg z))
    nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg W)]

end FormalDP

namespace FormalDP.C1DensityScoreModel
variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  {μ : Measure X} {p m : ℕ} {U : Set (E p)} (M : C1DensityScoreModel μ U)

set_option maxHeartbeats 1000000 in
/-- A model-derived family of actual two-stage estimators and its full
finite-sample risk bound for the compact sampling branch. The same atlas is
used for every pilot, sample size and budget at the fixed tolerance. -/
theorem exists_compact_sampling_risk_family
    (hC2 : ContDiffOn ℝ 2 M.densityMap U)
    (ψ : E p → E m) (hψ : ContDiffOn ℝ 2 ψ U)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K → PositiveDefinite (fisherInformation (M.score θ)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (C : E p → ℝ) (hC : ContinuousOn C K)
    (hCeq : ∀ θ : U, θ.val ∈ K → C θ.val = Matrix.trace (operatorMatrix m W *
      rectangularOperatorMatrix (fderiv ℝ ψ θ.val) *
      (operatorMatrix p (fisherInformation (M.score θ)))⁻¹ *
      (rectangularOperatorMatrix (fderiv ℝ ψ θ.val)).transpose))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ Est : (n₁ n₂ : ℕ) → Mechanism X K n₁ → ℝ → ℝ → EstimatorKernel X (n₁ + n₂) m,
      (∀ n₁ n₂ pilot ε δ, 0 ≤ ε → 0 ≤ δ → IsApproxDP pilot ε δ →
        IsApproxDP (Est n₁ n₂ pilot ε δ) ε δ) ∧
      ∃ D ≥ 0, ∃ V ≥ 0, ∀ e > 0, ∃ A ≥ 0,
        ∀ (n₁ n₂ : ℕ) (pilot : Mechanism X K n₁) (ε δ : ℝ),
        (n₂ : ℝ) * dpCalibratedEta κ ε δ ≠ 0 → ∀ θ : K,
        mechanismRisk (Est n₁ n₂ pilot ε δ)
          (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (n₁ + n₂))
          (quadraticLoss W (ψ θ.val)) ≤
        ENNReal.ofReal ((n₂ : ℝ)⁻¹ * (C θ.val + ξ + e)) +
        ENNReal.ofReal ((((n₂ : ℝ) * dpCalibratedEta κ ε δ)⁻¹) ^ 2 * V) +
        ENNReal.ofReal ((n₂ : ℝ)⁻¹ * A + D) *
          mechanismRisk pilot (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n₁)
            (fun t : K => ENNReal.ofReal (dist t.val θ.val ^ 4)) := by
  classical
  obtain ⟨d, f, hf, s, q, T, j, B, hq, hT, hj, hB, hTB, hcenter, hder, hdiag⟩ :=
    M.exists_compact_sampling_readouts hC2 ψ (hψ.of_le (by norm_num)) W hK hKU hI C hC hCeq hξ
  let ds : s → ℕ := fun i => d i.val
  let fs : (i : s) → X → Option (Fin (ds i)) := fun i => f i.val
  have hfs (i : s) : Measurable (fs i) := hf i.val
  let g : (i : s) → E p → E (ds i) := fun i => M.partitionCoordinates (fs i) (hfs i)
  have hg (i : s) : ContDiffOn ℝ 2 (g i) U :=
    M.partitionCoordinates_contDiff_of_density hC2 (fs i) (hfs i)
  have hψK : Measurable (fun t : K => ψ t.val) := (hψ.continuousOn.mono hKU).restrict.measurable
  let Est := fun n₁ n₂ (pilot : Mechanism X K n₁) (ε δ : ℝ) =>
    dpCompactGeneralSamplingEstimator (n₂ := n₂) pilot ds fs hfs q hq T hT j hj κ
      (dpCalibratedEta κ ε δ) ((n₂ : ℝ) * dpCalibratedEta κ ε δ)⁻¹ (fun t => ψ t.val) hψK
  obtain ⟨D, hD, V, hV, hb⟩ := dpCompactSampling_readout_components ds M.open_domain hK hKU
    g hg ψ hψ T j hB hTB hder W κ C hC ξ hdiag
  refine ⟨Est, ?_, D, hD, V, hV, ?_⟩
  · intro n₁ n₂ pilot ε δ hε hδ hpilot
    exact dpCompactGeneralSamplingEstimator_isApproxDP pilot ds fs hfs q hq T hT j hj _ _ hψK
      hκ hκ1 hε hδ hpilot
  · intro e he
    obtain ⟨A, hA, hb⟩ := hb e he
    refine ⟨A, hA, ?_⟩
    intro n₁ n₂ pilot ε δ hscale θ
    let P : ProbabilityMeasure X := ⟨μ.withDensity (fun x => M.density θ.val x),
      M.probability ⟨θ.val, hKU θ.property⟩⟩
    have hcoord (i : s) : (closedCategoricalParameterOfLaw
        ((P.map (fs i) : ProbabilityMeasure (Option (Fin (ds i)))) :
          Measure (Option (Fin (ds i))))).val = g i θ.val :=
      (M.partitionCoordinates_eq (fs i) (hfs i) ⟨θ.val, hKU θ.property⟩).symm
    let u : ℝ := (n₂ : ℝ)⁻¹
    let v : ℝ := (((n₂ : ℝ) * dpCalibratedEta κ ε δ)⁻¹) ^ 2
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hv : 0 ≤ v := sq_nonneg _
    let ν : ProbabilityMeasure K := ⟨iidOutputLaw pilot (P : Measure X), inferInstance⟩
    have hdm : Measurable (fun t : K => ENNReal.ofReal (dist t.val θ.val ^ 4)) := by fun_prop
    change mechanismRisk (dpCompactGeneralSamplingEstimator (n₂ := n₂) pilot ds fs hfs q hq T hT j hj κ
      (dpCalibratedEta κ ε δ) _ _ hψK) (iidLaw (P : Measure X) (n₁ + n₂)) _ ≤ _
    rw [dpCompactGeneralSamplingEstimator_physical_risk pilot ds fs hfs q hq T hT j hj κ
      (dpCalibratedEta κ ε δ) hscale _ hψK P W hW (ψ θ.val)]
    dsimp only
    simp_rw [hcoord, hcenter]
    rw [mechanismRisk_iidOutputLaw _ _ _ hdm]
    change (∫⁻ t : K, ENNReal.ofReal (u *
        dpCompactSamplingReadoutCovariance (T (j t) t) (g (j t) θ.val) W +
        v * (linearProfileNoise (T (j t) t) κ).weightedSecondMoment W +
        ⟪ψ θ.val - ψ t.val - T (j t) t (countStateCenteredEmbedding (g (j t) θ.val - g (j t) t.val)),
          W (ψ θ.val - ψ t.val - T (j t) t (countStateCenteredEmbedding (g (j t) θ.val - g (j t) t.val)))⟫)
        ∂(ν : Measure K)) ≤ ENNReal.ofReal (u * (C θ.val + ξ + e)) + ENNReal.ofReal (v * V) +
      ENNReal.ofReal (u * A + D) * ∫⁻ t : K, ENNReal.ofReal (dist t.val θ.val ^ 4) ∂(ν : Measure K)
    calc
      _ ≤ ∫⁻ t : K, ENNReal.ofReal (u * (C θ.val + ξ + e)) + ENNReal.ofReal (v * V) +
          ENNReal.ofReal (u * A + D) * ENNReal.ofReal (dist t.val θ.val ^ 4) ∂(ν : Measure K) := by
        apply lintegral_mono
        intro t
        have hh := hb t θ
        apply le_trans (ENNReal.ofReal_le_ofReal (show _ ≤
          u * (C θ.val + ξ + e) + v * V + (u * A + D) * dist t θ ^ 4 by
          nlinarith [mul_le_mul_of_nonneg_left hh.1 hu, mul_le_mul_of_nonneg_left hh.2.1 hv, hh.2.2]))
        apply ENNReal.ofReal_add_le.trans
        apply add_le_add ENNReal.ofReal_add_le
        rw [ENNReal.ofReal_mul (add_nonneg (mul_nonneg hu hA) hD)]
        rfl
      _ = _ := by
        rw [lintegral_add_left (measurable_const.fun_add measurable_const),
          lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hdm]

end FormalDP.C1DensityScoreModel
