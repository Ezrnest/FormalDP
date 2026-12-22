import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceProfileRisk
import FormalDP.PrivateStatistics.Risk.ApproximateDP

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramAttainment

This module is the generic sequence-level bridge used by the finite histogram
construction.  It keeps the candidate parameter window, the inclusion of that
window in the displayed minimax set, the coordinatewise approximate-DP
certificates, and the two normalized risk contributions separate.

The theorem is deliberately an attainment bridge.  It does not construct a
partition, handle zero-mass cells, or prove the uniform query/noise estimate;
those are hypotheses supplied by the concrete histogram modules.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FormalDP

variable {X Θ : Type*} [MeasurableSpace X] {p : ℕ}

/-! ## Generic finite-histogram/profile attainment bridge -/

/--
A single sequence of finite histogram/profile mechanisms gives an upper bound
for the approximate-DP minimax risk whenever its risk on a uniform candidate
window is bounded by a query term plus a release-noise term.

The inclusion `hwindow` is the parameter-window/candidate-class relation: the
candidate risk estimate is only required on `U n`, while the minimax risk is
displayed on `T n`.  The mechanism and readout are fixed together at each
sample size, and the privacy certificate is global on the full dataset space.
The two real limits are kept separate so that a concrete finite histogram
calculation can discharge them independently.

This is a mechanism-level bridge, rather than the full privacy-regime
attainment theorem: partition construction, zero-mass-cell treatment, and the
uniform risk estimate remain explicit inputs.
-/
theorem approxDP_finiteHistogram_profile_attainment_bridge
    (P : Θ → Measure X) (target : Θ → E p)
    (ε δ : ℕ → ℝ) (W : E p →L[ℝ] E p)
    (T U : ℕ → Set Θ) (a : ℕ → ℝ)
    (queryRisk noiseRisk : ℕ → ℝ) (C : ℝ)
    {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    (M : ∀ n, Mechanism X (Z n) n)
    (g : ∀ n, Z n → E p)
    (hg : ∀ n, Measurable (g n))
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hwindow : ∀ n, T n ⊆ U n)
    (hquery_nonneg : ∀ n, 0 ≤ queryRisk n)
    (hnoise_nonneg : ∀ n, 0 ≤ noiseRisk n)
    (ha : ∀ n, 0 ≤ a n)
    (hRisk : ∀ n θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (target θ) (g n z)) ≤
        ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n))
    (hquery : Tendsto (fun n => a n * queryRisk n)
      atTop (𝓝 0))
    (hnoise : Tendsto (fun n => a n * noiseRisk n)
      atTop (𝓝 C)) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop ≤
      ENNReal.ofReal C := by
  have hWorst : ∀ n,
      mechanismWorstCaseRisk P target (M n) (g n) W (T n) ≤
        ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
    intro n
    unfold mechanismWorstCaseRisk
    apply iSup_le
    intro θ
    exact hRisk n θ.val (hwindow n θ.property)
  have hupper := approxDP_mechanismSequence_risk_limsup_upperBound
    P target ε δ W T a M hM g hg
  apply hupper.trans
  have hpoint : ∀ n,
      ENNReal.ofReal (a n) *
          mechanismWorstCaseRisk P target (M n) (g n) W (T n) ≤
        ENNReal.ofReal (a n * queryRisk n) +
          ENNReal.ofReal (a n * noiseRisk n) := by
    intro n
    calc
      ENNReal.ofReal (a n) *
          mechanismWorstCaseRisk P target (M n) (g n) W (T n) ≤
          ENNReal.ofReal (a n) *
            (ENNReal.ofReal (queryRisk n) +
              ENNReal.ofReal (noiseRisk n)) :=
        mul_le_mul_right (hWorst n) _
      _ = ENNReal.ofReal (a n * queryRisk n) +
          ENNReal.ofReal (a n * noiseRisk n) := by
        calc
          ENNReal.ofReal (a n) *
              (ENNReal.ofReal (queryRisk n) +
                ENNReal.ofReal (noiseRisk n)) =
              ENNReal.ofReal (a n) * ENNReal.ofReal
                (queryRisk n + noiseRisk n) := by
            rw [ENNReal.ofReal_add (hquery_nonneg n) (hnoise_nonneg n)]
          _ = ENNReal.ofReal
                (a n * (queryRisk n + noiseRisk n)) := by
            rw [ENNReal.ofReal_mul (ha n)]
          _ = ENNReal.ofReal (a n * queryRisk n +
                a n * noiseRisk n) := by rw [mul_add]
          _ = ENNReal.ofReal (a n * queryRisk n) +
                ENNReal.ofReal (a n * noiseRisk n) := by
            rw [ENNReal.ofReal_add
              (mul_nonneg (ha n) (hquery_nonneg n))
              (mul_nonneg (ha n) (hnoise_nonneg n))]
  have hlim : Tendsto
      (fun n => ENNReal.ofReal (a n * queryRisk n) +
        ENNReal.ofReal (a n * noiseRisk n))
      atTop (𝓝 (ENNReal.ofReal C)) := by
    have hq' : Tendsto
      (fun n => ENNReal.ofReal (a n * queryRisk n))
        atTop (𝓝 (0 : ℝ≥0∞)) :=
      by
        have h := (ENNReal.continuous_ofReal.tendsto _).comp hquery
        simpa [Function.comp_def] using h
    have hn' : Tendsto
        (fun n => ENNReal.ofReal (a n * noiseRisk n))
        atTop (𝓝 (ENNReal.ofReal C)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hnoise
    simpa only [ENNReal.ofReal_zero, zero_add] using hq'.add hn'
  have hlimsup : limsup (fun n =>
      ENNReal.ofReal (a n) *
        mechanismWorstCaseRisk P target (M n) (g n) W (T n)) atTop ≤
      limsup (fun n =>
        ENNReal.ofReal (a n * queryRisk n) +
          ENNReal.ofReal (a n * noiseRisk n)) atTop := by
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    exact Filter.Eventually.of_forall hpoint
  exact hlimsup.trans (le_of_eq hlim.limsup_eq)

/-! ## Canonical truncated-Laplace profile release -/

/--
The canonical scalar profile release supplies the privacy and finite-risk
certificates needed by the generic histogram bridge.  The query itself is
left abstract so that a concrete histogram construction can provide its own
measurable statistic and sensitivity proof.  The radius `R` controls the
finite query error on the candidate window; `queryRisk` and `noiseRisk` are
separate upper bounds, and their normalized limits are supplied by the caller.

This is a concrete profile-release bridge.  It does not construct the
histogram, prove a partition or CLT estimate, or identify the optimal
privacy-regime constant.
-/
theorem approxDP_finiteHistogram_truncatedLaplaceProfileE1_attainment_bridge
    {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (target : Θ → E 1)
    (ε δ : ℕ → ℝ) (κ : ℝ)
    (T U : ℕ → Set Θ) (a : ℕ → ℝ)
    (q : ∀ n : ℕ, Dataset X n → E 1)
    (hq : ∀ n, Measurable (q n))
    (R queryRisk noiseRisk : ℕ → ℝ) (C : ℝ)
    (hκ : 0 < κ) (hκlt : κ < 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hSens : ∀ n, ∀ S T : Dataset X n, Adjacent S T →
      dist (q n S) (q n T) ≤ dpCalibratedEta κ (ε n) (δ n))
    (hwindow : ∀ n, T n ⊆ U n)
    (hR : ∀ n θ, θ ∈ U n →
      0 ≤ R n ∧ ∀ S : Dataset X n, ‖q n S - target θ‖ ≤ R n)
    (hquery_nonneg : ∀ n, 0 ≤ queryRisk n)
    (hnoise_nonneg : ∀ n, 0 ≤ noiseRisk n)
    (hquery_bound : ∀ n, R n ^ 2 ≤ queryRisk n)
    (hnoise_bound : ∀ n,
      (truncatedLaplaceProfileNoise κ
        (truncatedLaplaceProfileRadius κ) hκ
        (truncatedLaplaceProfileRadius_pos hκ hκlt)).secondMoment ≤
        noiseRisk n)
    (ha : ∀ n, 0 ≤ a n)
    (hquery : Tendsto (fun n => a n * queryRisk n)
      atTop (𝓝 0))
    (hnoise : Tendsto (fun n => a n * noiseRisk n)
      atTop (𝓝 C)) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1)) (T n)) atTop ≤
      ENNReal.ofReal C := by
  let K : ProfileKernel κ (E 1) (E 1) :=
    truncatedLaplaceProfileKernelE1 hκ hκlt
  let N := truncatedLaplaceProfileNoise κ
    (truncatedLaplaceProfileRadius κ) hκ
    (truncatedLaplaceProfileRadius_pos hκ hκlt)
  let M : ∀ n : ℕ, Mechanism X (E 1) n := fun n =>
    K.mechanism (q n) (hq n)
  have hM : ∀ n, IsApproxDP (M n) (ε n) (δ n) := by
    intro n
    dsimp [M, K]
    exact isApproxDP_of_profileKernel_of_calibration
      (truncatedLaplaceProfileKernelE1 hκ hκlt) (q n) (hq n)
      hκ.le hκlt.le (hε n) (hδ n) (hSens n)
  have hRisk : ∀ n θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
            (target θ) z) ≤
        ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
    intro n θ hθ
    obtain ⟨hRn, hbound⟩ := hR n θ hθ
    have hcert := isApproxDP_truncatedLaplaceProfileKernelE1_mechanism_with_query_error
      (P := iidLaw (P θ) n) (q n) (hq n) (target θ) κ (ε n) (δ n) (R n)
      hκ hκlt (hε n) (hδ n) (hSens n) hRn hbound
    have hbase : mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
            (target θ) z) ≤
        ENNReal.ofReal (R n ^ 2 + N.secondMoment) := by
      simpa [M, K, quadraticLoss, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq, N] using hcert.2
    calc
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
            (target θ) z) ≤
          ENNReal.ofReal (R n ^ 2 + N.secondMoment) := hbase
      _ = ENNReal.ofReal (R n ^ 2) + ENNReal.ofReal N.secondMoment := by
        rw [ENNReal.ofReal_add]
        · exact sq_nonneg _
        · exact N.secondMoment_nonneg
      _ ≤ ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
        exact add_le_add
          (ENNReal.ofReal_le_ofReal (hquery_bound n))
          (ENNReal.ofReal_le_ofReal (hnoise_bound n))
  exact approxDP_finiteHistogram_profile_attainment_bridge
    P target ε δ (ContinuousLinearMap.id ℝ (E 1)) T U a
    queryRisk noiseRisk C M (fun _ z => z) (fun _ => measurable_id)
    hM hwindow hquery_nonneg hnoise_nonneg ha hRisk hquery hnoise

end FormalDP
end
