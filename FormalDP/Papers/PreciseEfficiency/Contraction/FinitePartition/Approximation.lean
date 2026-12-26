import FormalDP.Probability.IID
import FormalDP.Statistics.Scores.Transport.ConditionalScore
import FormalDP.PrivateStatistics.ExperimentReduction
import FormalDP.PrivateStatistics.DPExperimentReduction
import FormalDP.Statistics.Scores.Conditional
import FormalDP.Statistics.Experiments.FinitePartition
import FormalDP.Statistics.Scores.Covariance
import FormalDP.Statistics.MomentMaps
import FormalDP.Statistics.DQM.Basic
import FormalDP.Papers.PreciseEfficiency.Contraction.PrivacyDominated.DQM
import FormalDP.Statistics.DQM.Markov
import FormalDP.Papers.PreciseEfficiency.Contraction.Transition.GaussianRepresentation
import FormalDP.LinearAlgebra.InverseLoss

/-!
# Papers / PreciseEfficiency / Contraction / FinitePartition / Approximation

Freezing the law within each partition cell approximates output Fisher information near the center.
-/

section

/-! Actual iid frozen-channel Fisher identification for `lem:trans-partition-score-approx`.
DQM parameter differentiation is kept separate from this exact experiment identity. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {C X Y : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace X] [MeasurableSpace Y] {n p : ℕ}

/-- The actual frozen iid joint law is the label/output image of the original experiment. -/
theorem Mechanism.frozenCell_joint_measurePreserving (M : Mechanism X Y n)
    (P : Measure X) [IsProbabilityMeasure P] (q : Measure C) [IsProbabilityMeasure q]
    (R : C → Measure X) [∀ c, IsProbabilityMeasure (R c)]
    (f : X → C) (hf : Measurable f) (hmix : cellKernel R ∘ₘ q = P)
    (hs : ∀ c, ∀ᵐ x ∂R c, f x = c) :
    MeasurePreserving (fun z : Dataset X n × Y => ((fun i => f (z.1 i)), z.2))
      (iidLaw P n ⊗ₘ M.kernel) (iidLaw q n ⊗ₘ (M.frozenCell R).kernel) := by
  apply cellChannel_joint_measurePreserving (iidLaw P n) (iidLaw q n)
    (fun c : Dataset C n => Measure.pi (fun i => R (c i))) (fun S i => f (S i))
    (Measurable.of_eval fun i => hf.comp (measurable_pi_apply i))
    _ (cellDatasetKernel_labels R f hs) M.kernel
  exact (cellDatasetKernel_iidLaw R q).trans (congrArg (fun μ => iidLaw μ n) hmix)

/-- Transporting the individual scores identifies the two actual iid output Fishers. -/
theorem Mechanism.frozenCell_score_fisher (M : Mechanism X Y n)
    {P : Measure X} [IsProbabilityMeasure P] {q : Measure C} [IsProbabilityMeasure q]
    (s : Score P p) (t : Score q p) (R : C → Measure X)
    [∀ c, IsProbabilityMeasure (R c)] (f : X → C) (hf : Measurable f)
    (hmix : cellKernel R ∘ₘ q = P) (hs : ∀ c, ∀ᵐ x ∂R c, f x = c)
    (hst : ∀ x, s.toFun x = t.toFun (f x)) :
    fisherInformation (kernelScore (iidScore s n) M.kernel) =
      fisherInformation (kernelScore (iidScore t n) (M.frozenCell R).kernel) := by
  apply kernelScore_fisher_eq_of_joint_map (iidScore s n) (iidScore t n)
    M.kernel (M.frozenCell R).kernel (fun S i => f (S i))
    (M.frozenCell_joint_measurePreserving P q R f hf hmix hs)
    (M.frozenCell_iidLaw R q P hmix).symm
  apply Filter.Eventually.of_forall
  intro S
  change (∑ i : Fin n, s.toFun (S i)) = ∑ i : Fin n, t.toFun (f (S i))
  exact Finset.sum_congr rfl fun i _ => hst (S i)

/-- Output score obtained from the observed cell score and the actual finite iid mechanism. -/
def partitionIIDOutputScore {P : Measure X} [IsProbabilityMeasure P] (s : Score P p)
    {f : X → C} (hf : Measurable f) (N : Mechanism C Y n) :
    Score (N.kernel ∘ₘ iidLaw (P.map f) n) p := by
  letI : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact kernelScore (iidScore (observedScore s hf) n) N.kernel

/-- One actual private frozen experiment has the conditional-input Fisher exactly.
The cell score is the actual observed score under the pushforward probability law. -/
theorem Mechanism.exists_frozenPartition_score
    (M : Mechanism X Y n) {P : Measure X} [IsProbabilityMeasure P] (s : Score P p)
    (f : X → C) (hf : Measurable f)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    ∃ N : Mechanism C Y n, IsZCDP N ρ ∧
      N.kernel ∘ₘ iidLaw (P.map f) n = M.kernel ∘ₘ iidLaw P n ∧
      (∀ c, N.kernel c = M.kernel ∘ₘ Measure.pi (fun i => P[|f ⁻¹' {c i}])) ∧
      fisherInformation (partitionIIDOutputScore s hf N) =
        fisherInformation (kernelScore (iidScore (conditionalScore s hf.comap_le) n) M.kernel) := by
  letI : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let R := fun c => P[|f ⁻¹' {c}]
  letI (c : C) : IsProbabilityMeasure (R c) := cond_isProbabilityMeasure (hp c)
  refine ⟨M.frozenCell R, M.frozenCell_isZCDP R hρ hM,
    M.frozenCell_iidLaw R (P.map f) P (cellKernel_conditional_mix P f hf), (fun _ => rfl), ?_⟩
  exact (M.frozenCell_score_fisher (conditionalScore s hf.comap_le) (observedScore s hf)
    R f hf (cellKernel_conditional_mix P f hf)
    (fun c => ae_cond_mem (hf (measurableSet_singleton c)))
    (fun x => (congrFun (observedScore_comp s hf) x).symm)).symm

/-! The approximate-DP version keeps the privacy certificate and the score
identification on the same frozen mechanism.  This joint existential is
needed when the partition is subsequently used in a private finite
experiment: separately choosing a private reduction and a Fisher-preserving
reduction would not guarantee a common witness. -/
theorem Mechanism.exists_frozenPartition_isApproxDP_score
    (M : Mechanism X Y n) {P : Measure X} [IsProbabilityMeasure P] (s : Score P p)
    (f : X → C) (hf : Measurable f)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    ∃ N : Mechanism C Y n, IsApproxDP N ε δ ∧
      N.kernel ∘ₘ iidLaw (P.map f) n = M.kernel ∘ₘ iidLaw P n ∧
      (∀ c, N.kernel c = M.kernel ∘ₘ Measure.pi (fun i => P[|f ⁻¹' {c i}])) ∧
      fisherInformation (partitionIIDOutputScore s hf N) =
        fisherInformation (kernelScore (iidScore (conditionalScore s hf.comap_le) n) M.kernel) := by
  letI : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let R := fun c => P[|f ⁻¹' {c}]
  letI (c : C) : IsProbabilityMeasure (R c) := cond_isProbabilityMeasure (hp c)
  refine ⟨M.frozenCell R, M.frozenCell_isApproxDP R hε hδ hM,
    M.frozenCell_iidLaw R (P.map f) P (cellKernel_conditional_mix P f hf), (fun _ => rfl), ?_⟩
  exact (M.frozenCell_score_fisher (conditionalScore s hf.comap_le) (observedScore s hf)
    R f hf (cellKernel_conditional_mix P f hf)
    (fun c => ae_cond_mem (hf (measurableSet_singleton c)))
    (fun x => (congrFun (observedScore_comp s hf) x).symm)).symm

end FormalDP
end

end

section

/-! Exact original-space realization of a categorical statistic and its mean derivative.
Manuscript: the statistic pullback preceding `eq:trans-averaged-info-bound`. -/
noncomputable section
open MeasureTheory
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d r : ℕ}
  {U : Set (E p)} (M : DQMDensityModel μ U)
  (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
  (f : X → Option (Fin d)) (hf : Measurable f)
  {V : Set (E p)} (hV : IsOpen V) (hVU : V ⊆ U)
  (hq : Set.MapsTo ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf) V
    (openCategoricalSimplex d))

include hVU hq

/-- The pulled-back mean is precisely the categorical mean at the actual cell probabilities. -/
theorem partitionStatistic_mean (Φ : UnitDiameterStatistic (Option (Fin d)) (E r)) (θ : V) :
    M.statisticMeanMap (Φ.comap f hf) θ.val =
      (categoricalDQM d).statisticMeanMap Φ
        ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ.val) := by
  unfold statisticMeanMap
  rw [Φ.comap_integral f hf]
  change _ = ∫ c, Φ.toFun c ∂categoricalLaw
    ⟨(M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ.val, hq θ.property⟩
  rw [(M.toC1DensityScoreModel hC1).partitionCoordinates_law f hf
    ⟨θ.val, hVU θ.property⟩ (hq θ.property)]
  rfl

include hV

/-- Original and categorical score operators satisfy the exact parameter chain rule. -/
theorem partitionStatistic_scoreOperator (Φ : UnitDiameterStatistic (Option (Fin d)) (E r)) (θ : V) :
    scoreOperator (M.score ⟨θ.val, hVU θ.property⟩) (Φ.comap f hf).toFun
      ((Φ.comap f hf).memLp _ 2) =
    (scoreOperator (categoricalProbabilityScore
      ⟨(M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ.val, hq θ.property⟩)
      Φ.toFun (Φ.memLp _ 2)).comp
        (fderiv ℝ ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf) θ.val) := by
  have hm := M.statisticMeanMap_hasFDerivAt (Φ.comap f hf) ⟨θ.val, hVU θ.property⟩
  have hc := ((categoricalDQM d).statisticMeanMap_hasFDerivAt Φ
    ⟨(M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ.val, hq θ.property⟩).comp θ.val
    (((M.toC1DensityScoreModel hC1).partitionCoordinates_hasFDerivAt f hf
      ⟨θ.val, hVU θ.property⟩).differentiableAt.hasFDerivAt)
  apply hm.unique
  apply hc.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds θ.property] with η hη
  exact M.partitionStatistic_mean hC1 f hf hVU hq Φ ⟨η, hη⟩

/-- The rectangular Gaussian score matrix is the score matrix of the same pulled-back statistic. -/
theorem partitionStatistic_scoreMatrix (Φ : UnitDiameterStatistic (Option (Fin d)) (E r)) (θ : V) :
    statisticScoreMatrix (M.score ⟨θ.val, hVU θ.property⟩) (Φ.comap f hf) =
      statisticScoreMatrix (categoricalProbabilityScore
        ⟨(M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ.val, hq θ.property⟩) Φ *
        rectangularOperatorMatrix
          (fderiv ℝ ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf) θ.val) := by
  unfold statisticScoreMatrix rectangularOperatorMatrix
  rw [M.partitionStatistic_scoreOperator hC1 f hf hV hVU hq Φ θ]
  exact LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis _ _ _

omit hV in
/-- The original-space covariance is the same actual categorical covariance. -/
theorem partitionStatistic_covariance (Φ : UnitDiameterStatistic (Option (Fin d)) (E r)) (θ : V) :
    let η : U := ⟨θ.val, hVU θ.property⟩
    statisticCovarianceMatrix (Φ.comap f hf) (μ.withDensity (fun x => M.density η.val x)) =
      statisticCovarianceMatrix Φ (categoricalLaw
        ⟨(M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ.val, hq θ.property⟩) := by
  dsimp only
  letI := M.probability ⟨θ.val, hVU θ.property⟩
  letI : IsProbabilityMeasure ((μ.withDensity (fun x => M.density θ.val x)).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [statisticCovarianceMatrix_comap]
  congr 1
  exact ((M.toC1DensityScoreModel hC1).partitionCoordinates_law f hf
    ⟨θ.val, hVU θ.property⟩ (hq θ.property)).symm

end FormalDP.DQMDensityModel
end

end

section

/-! Fixed partitions and actual frozen experiments for `lem:trans-partition-score-approx`.
Actual private frozen experiments have uniform output Fisher approximation;
model-level DQM identification remains separate. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

/-- One finite positive-cell partition, chosen only from the center score and tolerance,
supplies all sample sizes and all private mechanisms with an exact frozen experiment. -/
theorem exists_center_score_frozen_partition (s : Score P p) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ f : X → Fin k, Measurable f ∧
      (∀ c, P (f ⁻¹' {c}) ≠ 0) ∧
      (∫ x, ‖s.toFun x - P[s.toFun | MeasurableSpace.comap f inferInstance] x‖ ∂P) < ε ∧
      ∀ n : ℕ, ∀ M : Mechanism X Y n, ∀ ρ : ℝ, 0 ≤ ρ → IsZCDP M ρ →
        ∃ N : Mechanism (Fin k) Y n, IsZCDP N ρ ∧
          N.kernel ∘ₘ iidLaw (P.map f) n = M.kernel ∘ₘ iidLaw P n ∧
          ∀ c, N.kernel c = M.kernel ∘ₘ Measure.pi (fun i => P[|f ⁻¹' {c i}]) := by
  obtain ⟨k, f, hf, hp, he⟩ := exists_finite_positive_partition_L1
    s.toFun (s.memLp.integrable (by norm_num)) hε
  refine ⟨k, f, hf, hp, he, ?_⟩
  intro n M ρ hρ hM
  exact M.exists_frozenPartition P f hf hp hρ hM

/-- The original L¹-C¹ model admits one fixed positive-cell partition whose actual
conditional-score error stays below 2ε on every shrinking parameter window. -/
theorem C1DensityScoreModel.exists_fixed_partition_uniform_residual
    {μ : Measure X} {U : Set (E p)} (M : C1DensityScoreModel μ U)
    (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ f : X → Option (Fin k), ∃ _hf : Measurable f,
      (∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {c}) ≠ 0) ∧
      ∀ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) →
        ∀ᶠ n in Filter.atTop, ∀ θ : U, dist θ θ₀ ≤ r n →
          (∀ c, (μ.withDensity (fun x => M.density θ.val x)) (f ⁻¹' {c}) ≠ 0) ∧
          (∫ x, ‖(M.score θ).toFun x -
            (μ.withDensity (fun x => M.density θ.val x))[(M.score θ).toFun |
              MeasurableSpace.comap f inferInstance] x‖ ∂μ.withDensity (fun x => M.density θ.val x)) < 2 * ε := by
  obtain ⟨k, f, hf, hp, he⟩ := exists_option_positive_partition_L1
    (M.score θ₀).toFun ((M.score θ₀).memLp.integrable (by norm_num)) hε
  let A := fun c => f ⁻¹' {c}
  have hA : ∀ c, MeasurableSet (A c) := fun c => hf (measurableSet_singleton c)
  have he' : M.partitionResidual A hA θ₀ < 2 * ε := by
    rw [M.partitionResidual_eq_conditional f hf θ₀ hp]
    linarith
  have hnear : ∀ᶠ θ in nhds θ₀,
      (∀ c, (μ.withDensity (fun x => M.density θ.val x)) (A c) ≠ 0) ∧
        M.partitionResidual A hA θ < 2 * ε := by
    filter_upwards [M.finiteCellMass_eventually_lower A hA θ₀ hp,
      M.partitionResidual_eventually_lt A hA θ₀ hp he'] with θ hmass hr
    refine ⟨?_, hr⟩
    intro c
    have hp0 : 0 < (μ.withDensity (fun x => M.density θ₀.val x)).real (A c) :=
      ENNReal.toReal_pos (hp c) (measure_ne_top _ _)
    exact (ENNReal.toReal_ne_zero.mp (ne_of_gt ((half_pos hp0).trans (hmass c)))).1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨k, f, hf, hp, ?_⟩
  intro r hr
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn
  intro θ hθ
  obtain ⟨hpos, hbound⟩ := hball (lt_of_le_of_lt hθ hn)
  refine ⟨hpos, ?_⟩
  rwa [M.partitionResidual_eq_conditional f hf θ hpos] at hbound

/-- Fixed-partition replacement of the input score has uniformly small actual output
Fisher error on a transition window. The frozen finite experiment is identified by the subsequent transfer theorem. -/
theorem C1DensityScoreModel.exists_fixed_partition_uniform_privateFisher_error
    {μ : Measure X} {U : Set (E p)} (M : C1DensityScoreModel μ U)
    (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ f : X → Option (Fin k), ∃ hf : Measurable f,
      (∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {c}) ≠ 0) ∧
      ∀ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) →
      ∀ ρ : ℕ → ℝ, Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) →
      ∀ lam : ℝ, 0 ≤ lam →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam) →
        ∀ᶠ n in Filter.atTop, ∀ θ : U, dist θ θ₀ ≤ r n →
          (∀ c, (μ.withDensity (fun x => M.density θ.val x)) (f ⁻¹' {c}) ≠ 0) ∧
          ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
            ‖(n : ℝ)⁻¹ • (fisherInformation (kernelScore (iidScore (M.score θ) n) N.kernel) -
              fisherInformation (kernelScore
                (iidScore (conditionalScore (M.score θ) hf.comap_le) n) N.kernel))‖ ≤
              (4 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)) * ε := by
  obtain ⟨k, f, hf, hp, hres⟩ := M.exists_fixed_partition_uniform_residual θ₀ hε
  refine ⟨k, f, hf, hp, ?_⟩
  intro r hr ρ hρ lam hlam hnρ
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (M.scoreNormMean_eventually_le θ₀)
  have hD := (densityDiameterBound_transition_tendsto hρ hnρ).eventually
    (gt_mem_nhds (show 2 * lam < 2 * lam + 1 by linarith))
  filter_upwards [hres r hr, hr.eventually (gt_mem_nhds hδ), hD,
    hρ.eventually self_mem_nhdsWithin] with n hn hδn hDn hρn
  intro θ hθ
  refine ⟨(hn θ hθ).1, ?_⟩
  intro N hN
  have hmom := hball (lt_of_le_of_lt hθ hδn)
  have he := (hn θ hθ).2
  have h := privateFisher_conditional_sub_norm_le N (M.score θ)
    ⟨MeasurableSpace.comap f inferInstance, hf.comap_le⟩ hρn hN
  have hmoment := scoreNormMean_nonneg (M.score θ)
  have hdiam := (densityDiameterBound_pos hρn).le
  apply h.trans
  calc
    _ ≤ ((n : ℝ) * densityDiameterBound (ρ n)) * (2 * scoreNormMean (M.score θ)) * (2 * ε) :=
      mul_le_mul_of_nonneg_left he.le (by positivity)
    _ ≤ (2 * lam + 1) * (2 * (scoreNormMean (M.score θ₀) + 1)) * (2 * ε) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hDn.le (mul_le_mul_of_nonneg_left hmom (by norm_num))
        (by positivity) (by positivity)
    _ = _ := by ring

/-! The pointwise residual form is also available before choosing a tolerance.
This is the finite-partition bridge used by risk or information arguments: the
generic private Fisher comparison is rewritten with the model's actual
partition residual, while positivity and measurability of every cell remain
explicit hypotheses. -/
theorem C1DensityScoreModel.privateFisher_conditional_sub_norm_le_partitionResidual
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {U : Set (E p)} (M : C1DensityScoreModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) (θ : U)
    (hp : ∀ c, (μ.withDensity (fun x => M.density θ.val x)) (f ⁻¹' {c}) ≠ 0)
    (N : Mechanism X Y n) {ρ : ℝ} (hρ : 0 < ρ) (hN : IsZCDP N ρ) :
    ‖(n : ℝ)⁻¹ • (fisherInformation (kernelScore (iidScore (M.score θ) n) N.kernel) -
      fisherInformation (kernelScore
        (iidScore (conditionalScore (M.score θ) hf.comap_le) n) N.kernel))‖ ≤
      ((n : ℝ) * densityDiameterBound ρ) * (2 * scoreNormMean (M.score θ)) *
        M.partitionResidual (fun c => f ⁻¹' {c})
          (fun c => hf (measurableSet_singleton c)) θ := by
  have h := privateFisher_conditional_sub_norm_le N (M.score θ)
    ⟨MeasurableSpace.comap f inferInstance, hf.comap_le⟩ hρ hN
  rw [M.partitionResidual_eq_conditional f hf θ hp]
  exact h

/-! The pointwise bridge has a direct uniform-window form.  The partition is
fixed by the caller; only the already available continuity fields are used to
keep its cell masses, score moment, and residual bound uniform. -/
theorem C1DensityScoreModel.fixed_partition_uniform_privateFisher_error_of_residual
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {U : Set (E p)} (M : C1DensityScoreModel μ U)
    (θ₀ : U) (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {c}) ≠ 0)
    {ε : ℝ}
    (hres : M.partitionResidual (fun c => f ⁻¹' {c})
      (fun c => hf (measurableSet_singleton c)) θ₀ < ε)
    (r : ℕ → ℝ) (hr : Filter.Tendsto r Filter.atTop (nhds 0))
    (ρ : ℕ → ℝ)
    (hρ : Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hnρ : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n)
      Filter.atTop (nhds lam)) :
    ∀ᶠ n in Filter.atTop, ∀ θ : U, dist θ θ₀ ≤ r n →
      (∀ c, (μ.withDensity (fun x => M.density θ.val x))
        (f ⁻¹' {c}) ≠ 0) ∧
      ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
        ‖(n : ℝ)⁻¹ •
            (fisherInformation (kernelScore (iidScore (M.score θ) n) N.kernel) -
              fisherInformation (kernelScore
                (iidScore (conditionalScore (M.score θ) hf.comap_le) n) N.kernel))‖ ≤
          (2 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)) * ε := by
  let A : Option (Fin d) → Set X := fun c => f ⁻¹' {c}
  have hA : ∀ c, MeasurableSet (A c) :=
    fun c => hf (measurableSet_singleton c)
  have hmass := M.finiteCellMass_eventually_lower A hA θ₀ hp
  obtain ⟨δm, hδm, hballm⟩ := Metric.mem_nhds_iff.mp hmass
  obtain ⟨δs, hδs, hballs⟩ :=
    Metric.mem_nhds_iff.mp (M.scoreNormMean_eventually_le θ₀)
  have hresidual := M.partitionResidual_uniform_shrinking A hA θ₀ hp hres r hr
  have hdiam := (densityDiameterBound_transition_tendsto hρ hnρ).eventually
    (gt_mem_nhds (show 2 * lam < 2 * lam + 1 by linarith))
  filter_upwards [hresidual,
    hr.eventually (gt_mem_nhds hδm), hr.eventually (gt_mem_nhds hδs), hdiam,
    hρ.eventually self_mem_nhdsWithin] with n hn hnm hns hDn hρn
  intro θ hθ
  have hmassθ : ∀ c, (μ.withDensity (fun x => M.density θ₀.val x)).real (A c) / 2 <
      (μ.withDensity (fun x => M.density θ.val x)).real (A c) := by
    exact hballm (show θ ∈ Metric.ball θ₀ δm from lt_of_le_of_lt hθ hnm)
  have hscoreθ : scoreNormMean (M.score θ) ≤ scoreNormMean (M.score θ₀) + 1 := by
    exact hballs (show θ ∈ Metric.ball θ₀ δs from lt_of_le_of_lt hθ hns)
  have hposθ : ∀ c, (μ.withDensity (fun x => M.density θ.val x))
      (f ⁻¹' {c}) ≠ 0 := by
    intro c
    have hp0 : 0 < (μ.withDensity (fun x => M.density θ₀.val x)).real (A c) :=
      ENNReal.toReal_pos (hp c) (measure_ne_top _ _)
    exact (ENNReal.toReal_ne_zero.mp
      (ne_of_gt ((half_pos hp0).trans (hmassθ c)))).1
  refine ⟨hposθ, ?_⟩
  intro N hN
  have hpoint := M.privateFisher_conditional_sub_norm_le_partitionResidual
    f hf θ hposθ N hρn hN
  have hε0 : 0 ≤ ε := by
    have hnonneg : 0 ≤ M.partitionResidual A hA θ₀ := by
      unfold partitionResidual
      positivity
    linarith
  have hresθ : M.partitionResidual A hA θ ≤ ε :=
    (hn θ hθ).le
  have hscoreθ0 : 0 ≤ scoreNormMean (M.score θ) :=
    scoreNormMean_nonneg _
  have hfactor0 : 0 ≤ ((n : ℝ) * densityDiameterBound (ρ n)) *
      (2 * scoreNormMean (M.score θ)) :=
    mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (densityDiameterBound_pos hρn).le)
      (mul_nonneg (by norm_num) hscoreθ0)
  apply hpoint.trans
  calc
    _ ≤ ((n : ℝ) * densityDiameterBound (ρ n)) *
        (2 * scoreNormMean (M.score θ)) * ε := by
      exact mul_le_mul_of_nonneg_left hresθ hfactor0
    _ ≤ (2 * lam + 1) * (2 * (scoreNormMean (M.score θ₀) + 1)) * ε := by
      apply mul_le_mul_of_nonneg_right _ hε0
      exact mul_le_mul hDn.le
        (mul_le_mul_of_nonneg_left hscoreθ (by norm_num))
        (mul_nonneg (by norm_num) hscoreθ0)
        (by linarith [hlam])
    _ = (2 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)) * ε := by
      ring

/-- One fixed partition supplies actual private frozen iid experiments with uniform
Fisher approximation throughout every transition window. Model-level DQM identification remains a separate obligation. -/
theorem C1DensityScoreModel.exists_fixed_partition_uniform_frozenFisher_error
    {μ : Measure X} {U : Set (E p)} (M : C1DensityScoreModel μ U)
    (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ f : X → Option (Fin k), ∃ hf : Measurable f,
      (∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {c}) ≠ 0) ∧
      ∀ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) →
      ∀ ρ : ℕ → ℝ, Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) →
      ∀ lam : ℝ, 0 ≤ lam →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam) →
        ∀ᶠ n in Filter.atTop, ∀ θ : U, dist θ θ₀ ≤ r n →
          ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
            ∃ F : Mechanism (Option (Fin k)) Y n, IsZCDP F (ρ n) ∧
              F.kernel ∘ₘ iidLaw ((μ.withDensity (fun x => M.density θ.val x)).map f) n =
                N.kernel ∘ₘ iidLaw (μ.withDensity (fun x => M.density θ.val x)) n ∧
              (∀ c, F.kernel c = N.kernel ∘ₘ Measure.pi (fun i =>
                (μ.withDensity (fun x => M.density θ.val x))[|f ⁻¹' {c i}])) ∧
              ‖(n : ℝ)⁻¹ • (fisherInformation (kernelScore (iidScore (M.score θ) n) N.kernel) -
                fisherInformation (partitionIIDOutputScore (M.score θ) hf F))‖ ≤
                  (4 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)) * ε := by
  obtain ⟨k, f, hf, hp, herr⟩ := M.exists_fixed_partition_uniform_privateFisher_error (Y := Y) θ₀ hε
  refine ⟨k, f, hf, hp, ?_⟩
  intro r hr ρ hρ lam hlam hnρ
  filter_upwards [herr r hr ρ hρ lam hlam hnρ,
    hρ.eventually self_mem_nhdsWithin] with n hn hρn
  intro θ hθ N hN
  obtain ⟨hpos, hbound⟩ := hn θ hθ
  obtain ⟨F, hF, hl, hformula, hscore⟩ := N.exists_frozenPartition_score (M.score θ) f hf hpos hρn.le hN
  refine ⟨F, hF, hl, hformula, ?_⟩
  rw [hscore]
  exact hbound N hN

end FormalDP
end

end

section

/-! Model-level frozen finite experiments for `lem:trans-partition-score-approx`.
The frozen kernel is fixed while the original model's cell probabilities vary. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X C Y : Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
  [MeasurableSingletonClass C] [MeasurableSpace Y] {μ : Measure X} [SigmaFinite μ]
  {p n : ℕ} {U : Set (E p)}
namespace DQMDensityModel

/-- Every fixed finite mechanism applied to the actual cell-probability family has
one DQM output model, with its Fisher identified at every parameter. -/
theorem exists_partitionIIDOutput_fisher (M : DQMDensityModel μ U) (θ₀ : U)
    {f : X → C} (hf : Measurable f) (F : Mechanism C Y n) :
    ∃ ν : Measure Y, ∃ A : DQMDensityModel ν U,
      (∀ η : U, ν.withDensity (fun y => (A.density η.val y : ENNReal)) =
        F.kernel ∘ₘ iidLaw ((μ.withDensity (fun x => (M.density η.val x : ENNReal))).map f) n) ∧
      (∀ η : U, fisherInformation (A.score η) =
        fisherInformation (partitionIIDOutputScore (M.score η) hf F)) := by
  letI : NeZero μ := ⟨M.dominating_ne_zero θ₀⟩
  letI : IsProbabilityMeasure (μ.toFinite.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨A, hl, hscore⟩ := (M.finiteObserved hf).exists_iidKernelOutput_fisher F.kernel θ₀
  refine ⟨_, A, ?_, ?_⟩
  · intro η
    simpa only [M.finiteObserved_law hf η] using hl η
  · intro η
    rw [hscore η]
    letI : IsProbabilityMeasure ((μ.withDensity (fun x => (M.density η.val x : ENNReal))).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    exact iidKernelScore_fisher_congr ((M.finiteObserved hf).score η) (observedScore (M.score η) hf)
      (M.finiteObserved_law hf η) (M.finiteObserved_score_ae hf η) F.kernel

/-- The fixed-partition information approximation for the actual DQM experiments.
The same model supplies DQM, L¹-C¹, the original output and the frozen cell family.
The output space is arbitrary measurable; finite-dimensional score reduction
handles information stability and likelihood reduction handles privacy. -/
theorem exists_fixed_partition_uniform_frozenDQM_error
    (M : DQMDensityModel μ U) (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ f : X → Option (Fin k), ∃ _hf : Measurable f,
      (∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {c}) ≠ 0) ∧
      ∀ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) →
      ∀ ρ : ℕ → ℝ, Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) →
      ∀ lam : ℝ, 0 ≤ lam →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam) →
        ∀ᶠ n in Filter.atTop, ∀ θ : U, dist θ θ₀ ≤ r n →
          ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
            ∃ F : Mechanism (Option (Fin k)) Y n, ∃ ν νF : Measure Y,
            ∃ A : DQMDensityModel ν U, ∃ AF : DQMDensityModel νF U,
              IsZCDP F (ρ n) ∧
              (∀ c, F.kernel c = N.kernel ∘ₘ Measure.pi (fun i =>
                (μ.withDensity (fun x => M.density θ.val x))[|f ⁻¹' {c i}])) ∧
              (∀ η : U, ν.withDensity (fun y => (A.density η.val y : ENNReal)) =
                N.kernel ∘ₘ iidLaw (μ.withDensity (fun x => M.density η.val x)) n) ∧
              (∀ η : U, νF.withDensity (fun y => (AF.density η.val y : ENNReal)) =
                F.kernel ∘ₘ iidLaw ((μ.withDensity (fun x => M.density η.val x)).map f) n) ∧
              νF.withDensity (fun y => (AF.density θ.val y : ENNReal)) =
                ν.withDensity (fun y => (A.density θ.val y : ENNReal)) ∧
              ‖(n : ℝ)⁻¹ • (fisherInformation (A.score θ) - fisherInformation (AF.score θ))‖ ≤
                (4 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)) * ε := by
  obtain ⟨k, f, hf, hp, herr⟩ :=
    (M.toC1DensityScoreModel hC1).exists_fixed_partition_uniform_frozenFisher_error
      (Y := Y) θ₀ hε
  refine ⟨k, f, hf, hp, ?_⟩
  intro r hr ρ hρ lam hlam hnρ
  filter_upwards [herr r hr ρ hρ lam hlam hnρ] with n hn
  intro θ hθ N hN
  obtain ⟨F, hF, hcenter, hformula, herror⟩ := hn θ hθ N hN
  obtain ⟨A, hA, hAI⟩ := M.exists_iidKernelOutput_fisher N.kernel θ₀
  obtain ⟨νF, AF, hAF, hAFI⟩ := M.exists_partitionIIDOutput_fisher θ₀ hf F
  refine ⟨F, _, νF, A, AF, hF, hformula, hA, hAF, ?_, ?_⟩
  · rw [hAF θ, hA θ]
    exact hcenter
  · rw [hAI θ, hAFI θ]
    exact herror

end DQMDensityModel
end FormalDP
end

end

section

/-! One actual cell-probability chart supplies the compact interior and derivative
bounds required to apply finite-alphabet transition contraction. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP.C1DensityScoreModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}

/-- A fixed positive partition determines an actual open simplex chart, a neighborhood
ball, a compact interior parameter set and a uniform derivative bound. None depends
on sample size, privacy budget, or mechanism. -/
theorem exists_partitionChart (M : C1DensityScoreModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) (θ₀ : U)
    (hp : ∀ a, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {a}) ≠ 0) :
    ∃ V : Set (E p), ∃ _hV : IsOpen V, ∃ _hVU : V ⊆ U,
    ∃ hq : Set.MapsTo (M.partitionCoordinates f hf) V (openCategoricalSimplex d),
    ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall θ₀.val δ ⊆ V ∧
    ∃ K : Set (CategoricalParameter d), IsCompact K ∧ ∃ B : ℝ,
      ∀ θ : V, dist θ.val θ₀.val ≤ δ →
        (⟨M.partitionCoordinates f hf θ.val, hq θ.property⟩ : CategoricalParameter d) ∈ K ∧
        ‖fderiv ℝ (M.partitionCoordinates f hf) θ.val‖ ≤ B := by
  let q := M.partitionCoordinates f hf
  let V := U ∩ q ⁻¹' openCategoricalSimplex d
  have hc : ContDiffOn ℝ 1 q U := M.partitionCoordinates_contDiff f hf
  have hV : IsOpen V := hc.continuousOn.isOpen_inter_preimage M.open_domain (openCategoricalSimplex_isOpen d)
  have hθ : θ₀.val ∈ V := ⟨θ₀.property, M.partitionCoordinates_mem f hf θ₀ hp⟩
  obtain ⟨A, hAc, hθA, hAV⟩ := exists_compact_subset hV hθ
  have hAU : A ⊆ U := fun x hx => (hAV hx).1
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  let qA : A → CategoricalParameter d := fun θ => ⟨q θ.val, (hAV θ.property).2⟩
  have hqA : Continuous qA := (hc.continuousOn.mono hAU).restrict.subtype_mk _
  obtain ⟨B, hB⟩ := hAc.exists_bound_of_continuousOn
    ((hc.continuousOn_fderiv_of_isOpen M.open_domain le_rfl).mono hAU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hθA)
  have hnear {x : E p} (hx : dist x θ₀.val ≤ δ / 2) : x ∈ A :=
    interior_subset (hball (lt_of_le_of_lt hx (half_lt_self hδ)))
  refine ⟨V, hV, (fun x hx => hx.1), (fun x hx => hx.2), δ / 2, half_pos hδ,
    (fun x hx => hAV (hnear hx)), Set.range qA, isCompact_range hqA, B, ?_⟩
  intro θ hdist
  have hθA' := hnear hdist
  exact ⟨⟨⟨θ.val, hθA'⟩, rfl⟩, hB θ.val hθA'⟩

variable {Y : Type*} [MeasurableSpace Y] {n : ℕ}

/-- The actual finite-output model parameterized by the original cell probabilities. -/
def partitionChartOutput (M : C1DensityScoreModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) {V : Set (E p)}
    (hV : IsOpen V) (hVU : V ⊆ U)
    (hq : Set.MapsTo (M.partitionCoordinates f hf) V (openCategoricalSimplex d))
    (F : Mechanism (Option (Fin d)) Y n) :=
  F.categoricalCountOutput.submodel (M.partitionCoordinates f hf) hq
    (fun θ : V => fderiv ℝ (M.partitionCoordinates f hf) θ.val)
    (fun θ => (M.partitionCoordinates_hasFDerivAt f hf ⟨θ.val, hVU θ.property⟩).differentiableAt.hasFDerivAt) hV

/-- At every parameter the chart output is precisely the finite mechanism applied
to the original model's iid cell labels. -/
theorem partitionChartOutput_law (M : C1DensityScoreModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) {V : Set (E p)}
    (hV : IsOpen V) (hVU : V ⊆ U)
    (hq : Set.MapsTo (M.partitionCoordinates f hf) V (openCategoricalSimplex d))
    (F : Mechanism (Option (Fin d)) Y n) (θ : V) :
    (((iidLaw (Measure.count : Measure (Option (Fin d))) n).toFinite ⊗ₘ
      F.symmetrize.kernel).map Prod.snd).withDensity
        (fun y => ((M.partitionChartOutput f hf hV hVU hq F).density θ.val y : ENNReal)) =
      F.kernel ∘ₘ iidLaw ((μ.withDensity (fun x => M.density θ.val x)).map f) n := by
  rw [partitionChartOutput]
  rw [F.categoricalSubmodel_law]
  rw [M.partitionCoordinates_law f hf ⟨θ.val, hVU θ.property⟩ (hq θ.property)]

/-- Any actual frozen DQM output has exactly the chart's Fisher information.
The equality follows from the whole local probability family and score uniqueness. -/
theorem partitionChartOutput_fisher (M : C1DensityScoreModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) {V : Set (E p)}
    (hV : IsOpen V) (hVU : V ⊆ U)
    (hq : Set.MapsTo (M.partitionCoordinates f hf) V (openCategoricalSimplex d))
    (F : Mechanism (Option (Fin d)) Y n) {ν : Measure Y}
    (A : DQMDensityModel ν U)
    (hA : ∀ η : U, ν.withDensity (fun y => A.density η.val y) =
      F.kernel ∘ₘ iidLaw ((μ.withDensity (fun x => M.density η.val x)).map f) n)
    (θ : V) :
    fisherInformation ((M.partitionChartOutput f hf hV hVU hq F).score θ) =
      fisherInformation (A.score ⟨θ.val, hVU θ.property⟩) := by
  apply DQMDensityModel.fisher_eq_of_law
  intro η hη
  rw [M.partitionChartOutput_law f hf hV hVU hq F ⟨η, hη.1⟩,
    hA ⟨η, hη.2⟩]

/-- The actual cell-probability chart now satisfies finite-alphabet Gaussian
contraction uniformly on one fixed neighborhood, for every transition sequence. -/
theorem exists_partitionChart_gaussian_contraction (M : C1DensityScoreModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) (θ₀ : U)
    (hp : ∀ a, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {a}) ≠ 0) :
    ∃ V : Set (E p), ∃ hV : IsOpen V, ∃ hVU : V ⊆ U,
    ∃ hq : Set.MapsTo (M.partitionCoordinates f hf) V (openCategoricalSimplex d),
    ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall θ₀.val δ ⊆ V ∧
      ∀ ρ : ℕ → ℝ, Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) →
      ∀ lam : ℝ, Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        ∀ F : Mechanism (Option (Fin d)) Y n, IsZCDP F (ρ n) →
        ∀ θ : V, dist θ.val θ₀.val ≤ δ → ∃ Φ : UnitDiameterStatistic (Option (Fin d)) (E d),
          let q : CategoricalParameter d := ⟨M.partitionCoordinates f hf θ.val, hq θ.property⟩
          let G := statisticScoreMatrix (categoricalProbabilityScore q) Φ *
            rectangularOperatorMatrix (fderiv ℝ (M.partitionCoordinates f hf) θ.val)
          (G.transpose * (statisticCovarianceMatrix Φ (categoricalLaw q) +
            (2 * ((n : ℝ) * ρ n))⁻¹ • 1)⁻¹ * G + ε • 1 -
            (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation
              ((M.partitionChartOutput f hf hV hVU hq F).score θ))).PosSemidef := by
  obtain ⟨V, hV, hVU, hq, δ, hδ, hball, K, hK, B, hb⟩ := M.exists_partitionChart f hf θ₀ hp
  refine ⟨V, hV, hVU, hq, δ, hδ, hball, ?_⟩
  intro ρ hρ lam hlam ε hε
  exact categoricalSubmodel_gaussian_contraction (Y := Y) hV (M.partitionCoordinates f hf) hq
    (fun θ : V => fderiv ℝ (M.partitionCoordinates f hf) θ.val)
    (fun θ => (M.partitionCoordinates_hasFDerivAt f hf ⟨θ.val, hVU θ.property⟩).differentiableAt.hasFDerivAt)
    {θ : V | dist θ.val θ₀.val ≤ δ} K hK (fun θ hθ => (hb θ hθ).1)
    B (fun θ hθ => (hb θ hθ).2) ρ hρ hlam ε hε

end FormalDP.C1DensityScoreModel
end

end

section

/-! Uniform center replacement of categorical transition information over the full
compact Gram region, without selecting a parameter-dependent statistic. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Elementwise
namespace FormalDP
variable {d p : ℕ}

/-- Joint continuity holds at nonnegative transition budgets and feasible Grams,
including singular Grams and zero budget. -/
theorem categoricalSubmodelInformation_continuousAt
    (q : CategoricalParameter d) {lam : ℝ} (hlam : 0 ≤ lam)
    (D : Matrix (Fin d) (Fin p) ℝ) {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J ∈ categoricalGramRegion d) :
    ContinuousAt (fun z : (CategoricalParameter d × ℝ × Matrix (Fin d) (Fin p) ℝ) ×
      Matrix (Fin d) (Fin d) ℝ =>
        categoricalSubmodelInformation z.1.1.val z.1.2.1 z.2 z.1.2.2) ((q, lam, D), J) := by
  have hP : Continuous (fun z : (CategoricalParameter d × ℝ × Matrix (Fin d) (Fin p) ℝ) ×
      Matrix (Fin d) (Fin d) ℝ => categoricalPrecision z.1.1.val) :=
    categoricalPrecision_continuous.comp (continuous_fst.fst)
  have hB : Continuous (fun z : (CategoricalParameter d × ℝ × Matrix (Fin d) (Fin p) ℝ) ×
      Matrix (Fin d) (Fin d) ℝ => categoricalPrecision z.1.1.val + (2 * z.1.2.1) • z.2) :=
    hP.add ((continuous_const.mul continuous_fst.snd.fst).smul continuous_snd)
  have hp := (categoricalPrecision_posDef q.val q.property.1 q.property.2).add_posSemidef
    (hJ.1.smul (show 0 ≤ 2 * lam by positivity))
  have hi := (posDef_inverse_continuousAt hp).comp
    (f := fun z : (CategoricalParameter d × ℝ × Matrix (Fin d) (Fin p) ℝ) ×
      Matrix (Fin d) (Fin d) ℝ => categoricalPrecision z.1.1.val + (2 * z.1.2.1) • z.2)
    (x := ((q, lam, D), J)) hB.continuousAt
  have hm : Continuous (fun z : Matrix (Fin d) (Fin p) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      z.1.transpose * z.2 * z.1) :=
    (continuous_fst.matrix_transpose.matrix_mul continuous_snd).matrix_mul continuous_fst
  have hcI : ContinuousAt (fun z : (CategoricalParameter d × ℝ × Matrix (Fin d) (Fin p) ℝ) ×
      Matrix (Fin d) (Fin d) ℝ => categoricalTransitionInformation z.1.1.val z.1.2.1 z.2)
      ((q, lam, D), J) := hP.continuousAt.sub ((hP.continuousAt.mul hi).mul hP.continuousAt)
  exact hm.continuousAt.comp
    (f := fun z : (CategoricalParameter d × ℝ × Matrix (Fin d) (Fin p) ℝ) ×
      Matrix (Fin d) (Fin d) ℝ =>
      (z.1.2.2, categoricalTransitionInformation z.1.1.val z.1.2.1 z.2))
    (continuous_fst.snd.snd.continuousAt.prodMk hcI)

/-- At fixed interior parameters and nonnegative budget the information map is
continuous on the entire feasible Gram region, including its singular boundary. -/
theorem categoricalSubmodelInformation_continuousOn_gram (q : CategoricalParameter d)
    {lam : ℝ} (hlam : 0 ≤ lam) (D : Matrix (Fin d) (Fin p) ℝ) :
    ContinuousOn (fun J => categoricalSubmodelInformation q.val lam J D) (categoricalGramRegion d) := by
  intro J hJ
  exact ((categoricalSubmodelInformation_continuousAt q hlam D hJ).comp
    (f := fun L : Matrix (Fin d) (Fin d) ℝ => ((q, lam, D), L))
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

/-- One parameter neighborhood controls the operator error uniformly over every
feasible Gram; neither a mechanism nor a Gram selection enters its choice. -/
theorem categoricalSubmodelInformation_uniform_center
    (q : CategoricalParameter d) {lam : ℝ} (hlam : 0 ≤ lam)
    (D : Matrix (Fin d) (Fin p) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q' : CategoricalParameter d, ∀ lam' : ℝ,
      ∀ D' : Matrix (Fin d) (Fin p) ℝ,
        dist (q', lam', D') (q, lam, D) < δ →
        ∀ J ∈ categoricalGramRegion d,
          ‖(operatorMatrix p).symm
            (categoricalSubmodelInformation q'.val lam' J D' -
              categoricalSubmodelInformation q.val lam J D)‖ < ε := by
  let F : (CategoricalParameter d × ℝ × Matrix (Fin d) (Fin p) ℝ) ×
      Matrix (Fin d) (Fin d) ℝ → (E p →L[ℝ] E p) :=
    fun z => (operatorMatrix p).symm
      (categoricalSubmodelInformation z.1.1.val z.1.2.1 z.2 z.1.2.2)
  have hu := ((isCompact_singleton (x := (q, lam, D))).prod
    (categoricalGramRegion_isCompact d)).uniformContinuousAt_of_continuousAt F
      (by
        rintro ⟨t, J⟩ ⟨ht, hJ⟩
        have ht' : t = (q, lam, D) := ht
        subst t
        exact (operatorMatrix p).symm.continuous.continuousAt.comp
          (categoricalSubmodelInformation_continuousAt q hlam D hJ))
      (Metric.uniformity_basis_dist.mem_of_mem hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  refine ⟨δ, hδ, ?_⟩
  intro q' lam' D' ht J hJ
  have hdist : dist ((q, lam, D), J) ((q', lam', D'), J) < δ := by
    simpa only [Prod.dist_eq, dist_self, max_lt_iff, dist_comm] using And.intro ht hδ
  have h : dist (F ((q, lam, D), J)) (F ((q', lam', D'), J)) < ε :=
    @hd (((q, lam, D), J), ((q', lam', D'), J)) hdist ⟨rfl, hJ⟩
  simpa only [F, dist_eq_norm, map_sub, norm_sub_rev] using h

/-- Continuity controls every point in a shrinking window while an auxiliary real
parameter converges. This purely topological step is independent of matrix coordinates. -/
theorem continuous_uniform_shrinking {T S : Type*} [PseudoMetricSpace T] [PseudoMetricSpace S]
    (F : T × ℝ → S) (hF : Continuous F) (θ₀ : T) (r t : ℕ → ℝ)
    (hr : Filter.Tendsto r Filter.atTop (nhds 0)) {lam : ℝ}
    (ht : Filter.Tendsto t Filter.atTop (nhds lam)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ θ : T, dist θ θ₀ ≤ r n →
      dist (F (θ, t n)) (F (θ₀, lam)) < ε := by
  obtain ⟨a, ha, hb⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := (θ₀, lam))) ε hε
  filter_upwards [hr.eventually (gt_mem_nhds ha), ht.eventually (Metric.ball_mem_nhds lam ha)] with n hn htn
  intro θ hθ
  exact hb (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt hθ hn, htn⟩)

/-- Continuous parameter and derivative fields give uniform center replacement on
shrinking windows in any metric parameter space. -/
theorem categoricalInformation_uniform_shrinking {T : Type*} [PseudoMetricSpace T]
    (q : T → CategoricalParameter d) (D : T → Matrix (Fin d) (Fin p) ℝ)
    (hcq : Continuous q) (hcD : Continuous D) (θ₀ : T)
    (r t : ℕ → ℝ) (hr : Filter.Tendsto r Filter.atTop (nhds 0)) {lam : ℝ}
    (hlam : 0 ≤ lam) (ht : Filter.Tendsto t Filter.atTop (nhds lam)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ θ : T, dist θ θ₀ ≤ r n →
      ∀ J ∈ categoricalGramRegion d,
        ‖(operatorMatrix p).symm
          (categoricalSubmodelInformation (q θ).val (t n) J (D θ) -
            categoricalSubmodelInformation (q θ₀).val lam J (D θ₀))‖ < ε := by
  obtain ⟨δ, hδ, hd⟩ := categoricalSubmodelInformation_uniform_center (q θ₀) hlam (D θ₀) hε
  have hc : Continuous (fun z : T × ℝ => (q z.1, z.2, D z.1)) :=
    (hcq.comp continuous_fst).prodMk (continuous_snd.prodMk (hcD.comp continuous_fst))
  filter_upwards [continuous_uniform_shrinking _ hc θ₀ r t hr ht hδ] with n hn
  intro θ hθ J hJ
  exact hd (q θ) (t n) (D θ) (hn θ hθ) J hJ


namespace C1DensityScoreModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {U V : Set (E p)}

set_option maxHeartbeats 500000 in
/-- Actual cell probabilities and derivatives admit uniform center replacement on
every shrinking window, simultaneously for all feasible Grams. -/
theorem partitionInformation_uniform_shrinking (M : C1DensityScoreModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) (hVU : V ⊆ U)
    (hq : Set.MapsTo (M.partitionCoordinates f hf) V (openCategoricalSimplex d)) (θ₀ : V)
    (r t : ℕ → ℝ) (hr : Filter.Tendsto r Filter.atTop (nhds 0)) {lam : ℝ}
    (hlam : 0 ≤ lam) (ht : Filter.Tendsto t Filter.atTop (nhds lam))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ θ : V, dist θ.val θ₀.val ≤ r n →
      ∀ J ∈ categoricalGramRegion d,
        ‖(operatorMatrix p).symm
          (categoricalSubmodelInformation (M.partitionCoordinates f hf θ.val) (t n) J
            (rectangularOperatorMatrix (fderiv ℝ (M.partitionCoordinates f hf) θ.val)) -
           categoricalSubmodelInformation (M.partitionCoordinates f hf θ₀.val) lam J
            (rectangularOperatorMatrix (fderiv ℝ (M.partitionCoordinates f hf) θ₀.val)))‖ < ε := by
  let q : V → CategoricalParameter d := fun θ => ⟨M.partitionCoordinates f hf θ.val, hq θ.property⟩
  let D : V → Matrix (Fin d) (Fin p) ℝ := fun θ =>
    rectangularOperatorMatrix (fderiv ℝ (M.partitionCoordinates f hf) θ.val)
  have hcq : Continuous q :=
    (((M.partitionCoordinates_contDiff f hf).continuousOn.mono hVU).restrict).subtype_mk _
  have hcR : Continuous (rectangularOperatorMatrix (p := d) (r := p)) :=
    ((LinearMap.toContinuousLinearMap.symm.trans
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)).toContinuousLinearEquiv).continuous
  have hcD : Continuous D := hcR.comp
    ((M.partitionCoordinates_derivative_continuous f hf).comp
      (show Continuous (fun θ : V => (⟨θ.val, hVU θ.property⟩ : U)) from
        continuous_subtypeVal.subtype_mk (fun θ => hVU θ.property)))
  exact categoricalInformation_uniform_shrinking q D hcq hcD θ₀ r t hr hlam ht hε

end C1DensityScoreModel

end FormalDP
end

end
