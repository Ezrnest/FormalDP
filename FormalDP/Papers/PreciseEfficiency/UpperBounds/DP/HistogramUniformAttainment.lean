import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramConcreteAttainment
import FormalDP.PrivateStatistics.Risk.TargetPerturbation

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramUniformAttainment

This module records the uniform finite-alphabet part of the histogram
construction.  Privacy is a statement for every dataset and every sample
size, whereas the risk estimate is allowed to hold only eventually; this is
the form used by asymptotic windows and avoids assigning a fictitious
zero-sample risk to a parameter-dependent target.

The categorical law, partition, sampling trace bound, and coordinate noise
bound are all explicit inputs.  Consequently the result is a finite-partition
attainment bridge, not an automatic construction of the partitions or a
claim about the full projective constant.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

/-! ## Eventual version of the finite-histogram bridge -/

/--
The generic histogram bridge remains valid when its pointwise risk estimate
holds only eventually.  This is useful for normalized releases: the release
is total and private at `n = 0`, while the displayed risk identity may require
`0 < n`.  Finite exceptional indices do not affect the `limsup` conclusion.
-/
theorem approxDP_finiteHistogram_profile_attainment_bridge_of_eventually
    {X Θ : Type*} [MeasurableSpace X] {p : ℕ}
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
    (hRisk : ∀ᶠ n in atTop, ∀ θ, θ ∈ U n →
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
  have hWorst : ∀ᶠ n in atTop,
      mechanismWorstCaseRisk P target (M n) (g n) W (T n) ≤
        ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
    filter_upwards [hRisk] with n hn
    unfold mechanismWorstCaseRisk
    apply iSup_le
    intro θ
    exact hn θ (hwindow n θ.property)
  have hupper := approxDP_mechanismSequence_risk_limsup_upperBound
    P target ε δ W T a M hM g hg
  apply hupper.trans
  have hpoint : ∀ᶠ n in atTop,
      ENNReal.ofReal (a n) *
          mechanismWorstCaseRisk P target (M n) (g n) W (T n) ≤
        ENNReal.ofReal (a n * queryRisk n) +
          ENNReal.ofReal (a n * noiseRisk n) := by
    filter_upwards [hWorst] with n hWorstn
    calc
      ENNReal.ofReal (a n) *
          mechanismWorstCaseRisk P target (M n) (g n) W (T n) ≤
          ENNReal.ofReal (a n) *
            (ENNReal.ofReal (queryRisk n) +
              ENNReal.ofReal (noiseRisk n)) :=
        mul_le_mul_right hWorstn _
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
        atTop (𝓝 (0 : ℝ≥0∞)) := by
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
    exact hpoint
  exact hlimsup.trans (le_of_eq hlim.limsup_eq)

/-! ## Uniform source-space categorical release -/

/--
For a fixed measurable finite partition, the normalized coordinate histogram
release is an approximate-DP minimax upper-bound sequence uniformly on the
displayed parameter windows.  Each parameter may have a different categorical
law, but the same partition and the same release are used for every
parameter.  The two real error bounds are kept separate: `hvariance` controls
the multinomial sampling trace uniformly on the larger window, while
`hnoise` controls the common coordinate release noise.

The hypotheses are eventual because the exact normalized risk identity uses
`0 < n`; privacy is proved for every `n`, including the total zero-sample
release.  No finite partition is selected by this theorem, and no uniform
approximation of a general score model is inferred.
-/
theorem approxDP_categoricalCountVectorMeanTruncatedLaplace_uniform_attainment_bridge
    {X Θ : Type*} {d : ℕ} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : Θ → CategoricalParameter d)
    (hLaw : ∀ θ, (P θ).map f = categoricalLaw (q θ))
    (ε δ : ℕ → Fin d → ℝ) (T U : ℕ → Set Θ)
    (a queryRisk noiseRisk : ℕ → ℝ) (C : ℝ)
    (hε : ∀ n j, 0 < ε n j) (hδ : ∀ n j, 0 < δ n j)
    (hδhalf : ∀ n j, δ n j ≤ 1 / 2)
    (hwindow : ∀ n, T n ⊆ U n)
    (hvariance : ∀ᶠ n : ℕ in atTop, ∀ θ, θ ∈ U n →
      (n : ℝ)⁻¹ ^ 2 *
          ((n : ℝ) * Matrix.trace (categoricalCovariance (q θ).val)) ≤
        queryRisk n)
    (hnoise : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ ^ 2 *
          ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
            (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)) ≤
        noiseRisk n)
    (hquery_nonneg : ∀ n, 0 ≤ queryRisk n)
    (hnoise_nonneg : ∀ n, 0 ≤ noiseRisk n)
    (ha : ∀ n, 0 ≤ a n)
    (hquery : Tendsto (fun n => a n * queryRisk n)
      atTop (𝓝 0))
    (hnoise_limit : Tendsto (fun n => a n * noiseRisk n)
      atTop (𝓝 C)) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P (fun θ => (q θ).val) n
        (approxDPBudgetFin d (ε n) (δ n)).1
        (approxDPBudgetFin d (ε n) (δ n)).2
        (ContinuousLinearMap.id ℝ (E d)) (T n)) atTop ≤
      ENNReal.ofReal C := by
  let M : ∀ n : ℕ, Mechanism X (E d) n := fun n =>
    (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
      (ε n) (δ n) (hε n) (hδ n)).mapRecords f hf
  have hM : ∀ n : ℕ,
      IsApproxDP (M n) (approxDPBudgetFin d (ε n) (δ n)).1
        (approxDPBudgetFin d (ε n) (δ n)).2 := by
    intro n
    dsimp [M]
    have hbase :=
      isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_delta_le_half
        (d := d) (n := n) (ε n) (δ n) (hε n) (hδ n) (hδhalf n)
    have hmean : IsApproxDP
        (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
          (ε n) (δ n) (hε n) (hδ n))
        (approxDPBudgetFin d (ε n) (δ n)).1
        (approxDPBudgetFin d (ε n) (δ n)).2 := by
      exact IsApproxDP.postprocess _ hbase
        (fun z : E d => (n : ℝ)⁻¹ • z) (by fun_prop)
    apply Mechanism.mapRecords_isApproxDP
      _ f hf
      (by
        rw [approxDPBudgetFin_fst]
        exact Finset.sum_nonneg (fun j _ => (hε n j).le))
      (approxDPBudgetFin_nonneg_delta d (ε n) (δ n)
        (fun j => (hδ n j).le))
    exact hmean
  have hRisk : ∀ᶠ n in atTop, ∀ θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E d))
            (q θ).val z) ≤
        ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hvariance, hnoise] with
      n hn hvar hnoise_n
    intro θ hθ
    have hcert :=
      categoricalCountVectorMeanTruncatedLaplaceRelease_mapRecords_isApproxDP_and_iidRisk
        (P := P θ) f hf (q θ) (hLaw θ) (ε n) (δ n)
        (hε n) (hδ n) (hδhalf n) hn
    have hsum :
        (∑ j : Fin d, ENNReal.ofReal
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n j)
            (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) =
        ENNReal.ofReal (∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro j hj
      exact integral_nonneg (fun x => sq_nonneg x)
    have hsplit :
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
            (ENNReal.ofReal ((n : ℝ) *
              Matrix.trace (categoricalCovariance (q θ).val)) +
              ∑ j : Fin d, ENNReal.ofReal
                (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n j)
                  (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) =
          ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ((n : ℝ) * Matrix.trace (categoricalCovariance (q θ).val))) +
            ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
                (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))) := by
      rw [hsum, mul_add, ← ENNReal.ofReal_mul (sq_nonneg ((n : ℝ)⁻¹)),
        ← ENNReal.ofReal_mul (sq_nonneg ((n : ℝ)⁻¹))]
    have hbound :
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ((n : ℝ) * Matrix.trace (categoricalCovariance (q θ).val))) +
            ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
                (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))) ≤
          ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
      exact add_le_add
        (ENNReal.ofReal_le_ofReal (hvar θ hθ))
        (ENNReal.ofReal_le_ofReal hnoise_n)
    calc
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E d))
            (q θ).val z) =
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
            (ENNReal.ofReal ((n : ℝ) *
              Matrix.trace (categoricalCovariance (q θ).val)) +
              ∑ j : Fin d, ENNReal.ofReal
                (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n j)
                  (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) := by
        simpa [M] using hcert.2
      _ = ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ((n : ℝ) * Matrix.trace (categoricalCovariance (q θ).val))) +
            ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
                (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))) := hsplit
      _ ≤ ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := hbound
  exact approxDP_finiteHistogram_profile_attainment_bridge_of_eventually
    P (fun θ => (q θ).val)
    (fun n => (approxDPBudgetFin d (ε n) (δ n)).1)
    (fun n => (approxDPBudgetFin d (ε n) (δ n)).2)
    (ContinuousLinearMap.id ℝ (E d)) T U a queryRisk noiseRisk C M
    (fun _ z => z) (fun _ => measurable_id) hM hwindow
    hquery_nonneg hnoise_nonneg ha hRisk hquery hnoise_limit

/-! ## Uniform source-target residual transfer -/

/--
An explicit source/categorical target residual can be carried through the
finite-histogram attainment bridge.  The base risk certificate is attached to
`sourceTarget`; the displayed target may differ by a uniformly bounded
weighted residual on the candidate window.  A fixed Young parameter `η`
keeps the resulting multiplicative loss and the residual-risk term visible.
The residual term is required to be negligible on the chosen normalization
scale, while the conclusion records the resulting `(1 + η)` slack.  This is a
risk-transfer interface only: it does not construct a partition, identify a
categorical law, or claim that the slack can be removed without an additional
rate argument.
-/
theorem approxDP_finiteHistogram_profile_attainment_bridge_of_uniform_target_residual
    {X Θ : Type*} [MeasurableSpace X] {p : ℕ}
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (sourceTarget target : Θ → E p)
    (ε δ : ℕ → ℝ) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (T U : ℕ → Set Θ) (a : ℕ → ℝ)
    (queryRisk noiseRisk residualRisk residualRadius : ℕ → ℝ)
    (C η : ℝ)
    {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    (M : ∀ n, Mechanism X (Z n) n)
    (g : ∀ n, Z n → E p)
    (hg : ∀ n, Measurable (g n))
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hwindow : ∀ n, T n ⊆ U n)
    (hquery_nonneg : ∀ n, 0 ≤ queryRisk n)
    (hnoise_nonneg : ∀ n, 0 ≤ noiseRisk n)
    (hresidual_nonneg : ∀ n, 0 ≤ residualRadius n)
    (hextra_nonneg : ∀ n, 0 ≤ residualRisk n)
    (ha : ∀ n, 0 ≤ a n)
    (hη : 0 < η)
    (hresidual : ∀ n θ, θ ∈ U n →
      weightedNorm W (sourceTarget θ - target θ) ≤ residualRadius n)
    (hresidual_cost : ∀ n,
      (1 + η⁻¹) * residualRadius n ^ 2 ≤ residualRisk n)
    (hRisk : ∀ n θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (sourceTarget θ) (g n z)) ≤
        ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n))
    (hquery : Tendsto (fun n => a n * queryRisk n)
      atTop (𝓝 0))
    (hnoise : Tendsto (fun n => a n * noiseRisk n)
      atTop (𝓝 C))
    (hresidual_limit : Tendsto (fun n => a n * residualRisk n)
      atTop (𝓝 0)) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop ≤
      ENNReal.ofReal ((1 + η) * C) := by
  have hRisk' : ∀ n θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (target θ) (g n z)) ≤
        ENNReal.ofReal ((1 + η) * queryRisk n) +
          ENNReal.ofReal ((1 + η) * noiseRisk n + residualRisk n) := by
    intro n θ hθ
    have hpert := quadraticRisk_target_perturbation
      ((M n).postprocess (g n) (hg n)) (iidLaw (P θ) n) hW
      (hresidual_nonneg n) hη (hresidual n θ hθ)
    have hpert' :
        mechanismRisk (M n) (iidLaw (P θ) n)
            (fun z => quadraticLoss W (target θ) (g n z)) ≤
            ENNReal.ofReal (1 + η) *
              mechanismRisk (M n) (iidLaw (P θ) n)
                (fun z => quadraticLoss W (sourceTarget θ) (g n z)) +
            ENNReal.ofReal ((1 + η⁻¹) * residualRadius n ^ 2) := by
      simpa only [quadraticRisk_postprocess] using hpert
    calc
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (target θ) (g n z)) ≤
        ENNReal.ofReal (1 + η) *
            mechanismRisk (M n) (iidLaw (P θ) n)
              (fun z => quadraticLoss W (sourceTarget θ) (g n z)) +
          ENNReal.ofReal ((1 + η⁻¹) * residualRadius n ^ 2) := hpert'
      _ ≤ ENNReal.ofReal (1 + η) *
            (ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n)) +
          ENNReal.ofReal (residualRisk n) := by
        exact add_le_add
          (mul_le_mul_left' (hRisk n θ hθ) (ENNReal.ofReal (1 + η)))
          (ENNReal.ofReal_le_ofReal (hresidual_cost n))
      _ = ENNReal.ofReal ((1 + η) * queryRisk n) +
          ENNReal.ofReal ((1 + η) * noiseRisk n + residualRisk n) := by
        have hη1 : 0 ≤ 1 + η := by linarith
        have hnoise' : 0 ≤ (1 + η) * noiseRisk n :=
          mul_nonneg hη1 (hnoise_nonneg n)
        rw [ENNReal.ofReal_add hnoise' (hextra_nonneg n),
          ENNReal.ofReal_mul hη1, ENNReal.ofReal_mul hη1]
        ring
  have hquery' : ∀ n, 0 ≤ (1 + η) * queryRisk n := by
    intro n
    exact mul_nonneg (by linarith) (hquery_nonneg n)
  have hnoise' : ∀ n, 0 ≤ (1 + η) * noiseRisk n + residualRisk n := by
    intro n
    exact add_nonneg (mul_nonneg (by linarith) (hnoise_nonneg n))
      (hextra_nonneg n)
  have hquery_limit : Tendsto (fun n => a n * ((1 + η) * queryRisk n))
      atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hquery.const_mul (1 + η)
  have hnoise_limit : Tendsto
      (fun n => a n * ((1 + η) * noiseRisk n + residualRisk n))
      atTop (𝓝 ((1 + η) * C)) := by
    have h := (hnoise.const_mul (1 + η)).add hresidual_limit
    simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using h
  exact approxDP_finiteHistogram_profile_attainment_bridge
    P target ε δ W T U a
    (fun n => (1 + η) * queryRisk n)
    (fun n => (1 + η) * noiseRisk n + residualRisk n)
    ((1 + η) * C) M g hg hM hwindow hquery' hnoise' ha hRisk'
    hquery_limit hnoise_limit

/- A version of the residual bridge with an eventual source-risk certificate.
   This is the form needed when normalized histogram identities require
   positive sample size. -/
theorem approxDP_finiteHistogram_profile_attainment_bridge_of_uniform_target_residual_of_eventually
    {X Θ : Type*} [MeasurableSpace X] {p : ℕ}
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (sourceTarget target : Θ → E p)
    (ε δ : ℕ → ℝ) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (T U : ℕ → Set Θ) (a : ℕ → ℝ)
    (queryRisk noiseRisk residualRisk residualRadius : ℕ → ℝ)
    (C η : ℝ)
    {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    (M : ∀ n, Mechanism X (Z n) n)
    (g : ∀ n, Z n → E p)
    (hg : ∀ n, Measurable (g n))
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hwindow : ∀ n, T n ⊆ U n)
    (hquery_nonneg : ∀ n, 0 ≤ queryRisk n)
    (hnoise_nonneg : ∀ n, 0 ≤ noiseRisk n)
    (hresidual_nonneg : ∀ n, 0 ≤ residualRadius n)
    (hextra_nonneg : ∀ n, 0 ≤ residualRisk n)
    (ha : ∀ n, 0 ≤ a n)
    (hη : 0 < η)
    (hresidual : ∀ n θ, θ ∈ U n →
      weightedNorm W (sourceTarget θ - target θ) ≤ residualRadius n)
    (hresidual_cost : ∀ n,
      (1 + η⁻¹) * residualRadius n ^ 2 ≤ residualRisk n)
    (hRisk : ∀ᶠ n in atTop, ∀ θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (sourceTarget θ) (g n z)) ≤
        ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n))
    (hquery : Tendsto (fun n => a n * queryRisk n)
      atTop (𝓝 0))
    (hnoise : Tendsto (fun n => a n * noiseRisk n)
      atTop (𝓝 C))
    (hresidual_limit : Tendsto (fun n => a n * residualRisk n)
      atTop (𝓝 0)) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop ≤
      ENNReal.ofReal ((1 + η) * C) := by
  have hRisk' : ∀ᶠ n in atTop, ∀ θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (target θ) (g n z)) ≤
        ENNReal.ofReal ((1 + η) * queryRisk n) +
          ENNReal.ofReal ((1 + η) * noiseRisk n + residualRisk n) := by
    filter_upwards [hRisk] with n hRiskn
    intro θ hθ
    have hpert := quadraticRisk_target_perturbation
      ((M n).postprocess (g n) (hg n)) (iidLaw (P θ) n) hW
      (hresidual_nonneg n) hη (hresidual n θ hθ)
    have hpert' :
        mechanismRisk (M n) (iidLaw (P θ) n)
            (fun z => quadraticLoss W (target θ) (g n z)) ≤
            ENNReal.ofReal (1 + η) *
              mechanismRisk (M n) (iidLaw (P θ) n)
                (fun z => quadraticLoss W (sourceTarget θ) (g n z)) +
            ENNReal.ofReal ((1 + η⁻¹) * residualRadius n ^ 2) := by
      simpa only [quadraticRisk_postprocess] using hpert
    calc
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (target θ) (g n z)) ≤
        ENNReal.ofReal (1 + η) *
            mechanismRisk (M n) (iidLaw (P θ) n)
              (fun z => quadraticLoss W (sourceTarget θ) (g n z)) +
          ENNReal.ofReal ((1 + η⁻¹) * residualRadius n ^ 2) := hpert'
      _ ≤ ENNReal.ofReal (1 + η) *
            (ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n)) +
          ENNReal.ofReal (residualRisk n) := by
        exact add_le_add
          (mul_le_mul_left' (hRiskn θ hθ) (ENNReal.ofReal (1 + η)))
          (ENNReal.ofReal_le_ofReal (hresidual_cost n))
      _ = ENNReal.ofReal ((1 + η) * queryRisk n) +
          ENNReal.ofReal ((1 + η) * noiseRisk n + residualRisk n) := by
        have hη1 : 0 ≤ 1 + η := by linarith
        have hnoise' : 0 ≤ (1 + η) * noiseRisk n :=
          mul_nonneg hη1 (hnoise_nonneg n)
        rw [ENNReal.ofReal_add hnoise' (hextra_nonneg n),
          ENNReal.ofReal_mul hη1, ENNReal.ofReal_mul hη1]
        ring
  have hquery' : ∀ n, 0 ≤ (1 + η) * queryRisk n := by
    intro n
    exact mul_nonneg (by linarith) (hquery_nonneg n)
  have hnoise' : ∀ n, 0 ≤ (1 + η) * noiseRisk n + residualRisk n := by
    intro n
    exact add_nonneg (mul_nonneg (by linarith) (hnoise_nonneg n))
      (hextra_nonneg n)
  have hquery_limit : Tendsto (fun n => a n * ((1 + η) * queryRisk n))
      atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hquery.const_mul (1 + η)
  have hnoise_limit : Tendsto
      (fun n => a n * ((1 + η) * noiseRisk n + residualRisk n))
      atTop (𝓝 ((1 + η) * C)) := by
    have h := (hnoise.const_mul (1 + η)).add hresidual_limit
    simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using h
  exact approxDP_finiteHistogram_profile_attainment_bridge_of_eventually
    P target ε δ W T U a
    (fun n => (1 + η) * queryRisk n)
    (fun n => (1 + η) * noiseRisk n + residualRisk n)
    ((1 + η) * C) M g hg hM hwindow hquery' hnoise' ha hRisk'
    hquery_limit hnoise_limit

/- A version in which the residual estimates themselves are only required on
   the eventual tail.  This is the form naturally produced by a refining
   partition and a slowly expanding window: finite prefixes can be handled by
   the total private mechanism without manufacturing a residual bound there. -/
theorem approxDP_finiteHistogram_profile_attainment_bridge_of_uniform_target_residual_of_eventually_bounds
    {X Θ : Type*} [MeasurableSpace X] {p : ℕ}
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (sourceTarget target : Θ → E p)
    (ε δ : ℕ → ℝ) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (T U : ℕ → Set Θ) (a : ℕ → ℝ)
    (queryRisk noiseRisk residualRisk residualRadius : ℕ → ℝ)
    (C η : ℝ)
    {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    (M : ∀ n, Mechanism X (Z n) n)
    (g : ∀ n, Z n → E p)
    (hg : ∀ n, Measurable (g n))
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hwindow : ∀ n, T n ⊆ U n)
    (hquery_nonneg : ∀ n, 0 ≤ queryRisk n)
    (hnoise_nonneg : ∀ n, 0 ≤ noiseRisk n)
    (hresidual_nonneg : ∀ n, 0 ≤ residualRadius n)
    (hextra_nonneg : ∀ n, 0 ≤ residualRisk n)
    (ha : ∀ n, 0 ≤ a n)
    (hη : 0 < η)
    (hresidual : ∀ᶠ n in atTop, ∀ θ, θ ∈ U n →
      weightedNorm W (sourceTarget θ - target θ) ≤ residualRadius n)
    (hresidual_cost : ∀ᶠ n in atTop,
      (1 + η⁻¹) * residualRadius n ^ 2 ≤ residualRisk n)
    (hRisk : ∀ᶠ n in atTop, ∀ θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (sourceTarget θ) (g n z)) ≤
        ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n))
    (hquery : Tendsto (fun n => a n * queryRisk n)
      atTop (𝓝 0))
    (hnoise : Tendsto (fun n => a n * noiseRisk n)
      atTop (𝓝 C))
    (hresidual_limit : Tendsto (fun n => a n * residualRisk n)
      atTop (𝓝 0)) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop ≤
      ENNReal.ofReal ((1 + η) * C) := by
  have hRisk' : ∀ᶠ n in atTop, ∀ θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (target θ) (g n z)) ≤
        ENNReal.ofReal ((1 + η) * queryRisk n) +
          ENNReal.ofReal ((1 + η) * noiseRisk n + residualRisk n) := by
    filter_upwards [hresidual, hresidual_cost, hRisk] with
      n hresidual_n hresidual_cost_n hRisk_n
    intro θ hθ
    have hpert := quadraticRisk_target_perturbation
      ((M n).postprocess (g n) (hg n)) (iidLaw (P θ) n) hW
      (hresidual_nonneg n) hη (hresidual_n θ hθ)
    have hpert' :
        mechanismRisk (M n) (iidLaw (P θ) n)
            (fun z => quadraticLoss W (target θ) (g n z)) ≤
            ENNReal.ofReal (1 + η) *
              mechanismRisk (M n) (iidLaw (P θ) n)
                (fun z => quadraticLoss W (sourceTarget θ) (g n z)) +
            ENNReal.ofReal ((1 + η⁻¹) * residualRadius n ^ 2) := by
      simpa only [quadraticRisk_postprocess] using hpert
    calc
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (target θ) (g n z)) ≤
        ENNReal.ofReal (1 + η) *
            mechanismRisk (M n) (iidLaw (P θ) n)
              (fun z => quadraticLoss W (sourceTarget θ) (g n z)) +
          ENNReal.ofReal ((1 + η⁻¹) * residualRadius n ^ 2) := hpert'
      _ ≤ ENNReal.ofReal (1 + η) *
            (ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n)) +
          ENNReal.ofReal (residualRisk n) := by
        exact add_le_add
          (mul_le_mul_left' (hRisk_n θ hθ) (ENNReal.ofReal (1 + η)))
          (ENNReal.ofReal_le_ofReal hresidual_cost_n)
      _ = ENNReal.ofReal ((1 + η) * queryRisk n) +
          ENNReal.ofReal ((1 + η) * noiseRisk n + residualRisk n) := by
        have hη1 : 0 ≤ 1 + η := by linarith
        have hnoise' : 0 ≤ (1 + η) * noiseRisk n :=
          mul_nonneg hη1 (hnoise_nonneg n)
        rw [ENNReal.ofReal_add hnoise' (hextra_nonneg n),
          ENNReal.ofReal_mul hη1, ENNReal.ofReal_mul hη1]
        ring
  have hquery' : ∀ n, 0 ≤ (1 + η) * queryRisk n := by
    intro n
    exact mul_nonneg (by linarith) (hquery_nonneg n)
  have hnoise' : ∀ n, 0 ≤ (1 + η) * noiseRisk n + residualRisk n := by
    intro n
    exact add_nonneg (mul_nonneg (by linarith) (hnoise_nonneg n))
      (hextra_nonneg n)
  have hquery_limit : Tendsto (fun n => a n * ((1 + η) * queryRisk n))
      atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hquery.const_mul (1 + η)
  have hnoise_limit : Tendsto
      (fun n => a n * ((1 + η) * noiseRisk n + residualRisk n))
      atTop (𝓝 ((1 + η) * C)) := by
    have h := (hnoise.const_mul (1 + η)).add hresidual_limit
    simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using h
  exact approxDP_finiteHistogram_profile_attainment_bridge_of_eventually
    P target ε δ W T U a
    (fun n => (1 + η) * queryRisk n)
    (fun n => (1 + η) * noiseRisk n + residualRisk n)
    ((1 + η) * C) M g hg hM hwindow hquery' hnoise' ha hRisk'
    hquery_limit hnoise_limit

/-! ## Canonical uniform release with a target residual -/

/--
The canonical finite-alphabet release can be used when its categorical mean is
only an approximation to the displayed target.  The same normalized vector
release supplies the privacy witness and the source-target risk certificate;
the residual bridge then transfers that certificate to `target` on the common
window.  In particular, no second mechanism is chosen for the perturbation
step.

The finite partition and the categorical-law identification remain explicit
inputs.  The theorem also keeps the residual cost and its normalized limit
visible, so the `(1 + η)` factor cannot be silently removed without a further
rate argument.
-/
theorem approxDP_categoricalCountVectorMeanTruncatedLaplace_uniform_attainment_bridge_of_target_residual
    {X Θ : Type*} {d : ℕ} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : Θ → CategoricalParameter d)
    (hLaw : ∀ θ, (P θ).map f = categoricalLaw (q θ))
    (target : Θ → E d)
    (ε δ : ℕ → Fin d → ℝ) (T U : ℕ → Set Θ)
    (a queryRisk noiseRisk residualRisk residualRadius : ℕ → ℝ)
    (C η : ℝ)
    (hε : ∀ n j, 0 < ε n j) (hδ : ∀ n j, 0 < δ n j)
    (hδhalf : ∀ n j, δ n j ≤ 1 / 2)
    (hwindow : ∀ n, T n ⊆ U n)
    (hvariance : ∀ᶠ n : ℕ in atTop, ∀ θ, θ ∈ U n →
      (n : ℝ)⁻¹ ^ 2 *
          ((n : ℝ) * Matrix.trace (categoricalCovariance (q θ).val)) ≤
        queryRisk n)
    (hnoise : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ ^ 2 *
          ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
            (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)) ≤
        noiseRisk n)
    (hquery_nonneg : ∀ n, 0 ≤ queryRisk n)
    (hnoise_nonneg : ∀ n, 0 ≤ noiseRisk n)
    (hresidual_nonneg : ∀ n, 0 ≤ residualRadius n)
    (hextra_nonneg : ∀ n, 0 ≤ residualRisk n)
    (ha : ∀ n, 0 ≤ a n)
    (hη : 0 < η)
    (hresidual : ∀ n θ, θ ∈ U n →
      weightedNorm (ContinuousLinearMap.id ℝ (E d))
        ((q θ).val - target θ) ≤ residualRadius n)
    (hresidual_cost : ∀ n,
      (1 + η⁻¹) * residualRadius n ^ 2 ≤ residualRisk n)
    (hquery : Tendsto (fun n => a n * queryRisk n)
      atTop (𝓝 0))
    (hnoise_limit : Tendsto (fun n => a n * noiseRisk n)
      atTop (𝓝 C))
    (hresidual_limit : Tendsto (fun n => a n * residualRisk n)
      atTop (𝓝 0)) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n
        (approxDPBudgetFin d (ε n) (δ n)).1
        (approxDPBudgetFin d (ε n) (δ n)).2
        (ContinuousLinearMap.id ℝ (E d)) (T n)) atTop ≤
      ENNReal.ofReal ((1 + η) * C) := by
  let M : ∀ n : ℕ, Mechanism X (E d) n := fun n =>
    (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
      (ε n) (δ n) (hε n) (hδ n)).mapRecords f hf
  have hM : ∀ n : ℕ,
      IsApproxDP (M n) (approxDPBudgetFin d (ε n) (δ n)).1
        (approxDPBudgetFin d (ε n) (δ n)).2 := by
    intro n
    dsimp [M]
    have hbase :=
      isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_delta_le_half
        (d := d) (n := n) (ε n) (δ n) (hε n) (hδ n) (hδhalf n)
    have hmean : IsApproxDP
        (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
          (ε n) (δ n) (hε n) (hδ n))
        (approxDPBudgetFin d (ε n) (δ n)).1
        (approxDPBudgetFin d (ε n) (δ n)).2 := by
      exact IsApproxDP.postprocess _ hbase
        (fun z : E d => (n : ℝ)⁻¹ • z) (by fun_prop)
    apply Mechanism.mapRecords_isApproxDP
      _ f hf
      (by
        rw [approxDPBudgetFin_fst]
        exact Finset.sum_nonneg (fun j _ => (hε n j).le))
      (approxDPBudgetFin_nonneg_delta d (ε n) (δ n)
        (fun j => (hδ n j).le))
    exact hmean
  have hRisk : ∀ᶠ n in atTop, ∀ θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E d))
            ((q θ).val) z) ≤
        ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hvariance, hnoise] with
      n hn hvar hnoise_n
    intro θ hθ
    have hcert :=
      categoricalCountVectorMeanTruncatedLaplaceRelease_mapRecords_isApproxDP_and_iidRisk
        (P := P θ) f hf (q θ) (hLaw θ) (ε n) (δ n)
        (hε n) (hδ n) (hδhalf n) hn
    have hsum :
        (∑ j : Fin d, ENNReal.ofReal
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n j)
            (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) =
        ENNReal.ofReal (∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro j hj
      exact integral_nonneg (fun x => sq_nonneg x)
    have hsplit :
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
            (ENNReal.ofReal ((n : ℝ) *
              Matrix.trace (categoricalCovariance (q θ).val)) +
              ∑ j : Fin d, ENNReal.ofReal
                (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n j)
                  (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) =
          ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ((n : ℝ) * Matrix.trace (categoricalCovariance (q θ).val))) +
            ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
                (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))) := by
      rw [hsum, mul_add, ← ENNReal.ofReal_mul (sq_nonneg ((n : ℝ)⁻¹)),
        ← ENNReal.ofReal_mul (sq_nonneg ((n : ℝ)⁻¹))]
    have hbound :
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ((n : ℝ) * Matrix.trace (categoricalCovariance (q θ).val))) +
            ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
                (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))) ≤
          ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
      exact add_le_add
        (ENNReal.ofReal_le_ofReal (hvar θ hθ))
        (ENNReal.ofReal_le_ofReal hnoise_n)
    calc
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E d))
            ((q θ).val) z) =
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
            (ENNReal.ofReal ((n : ℝ) *
              Matrix.trace (categoricalCovariance (q θ).val)) +
              ∑ j : Fin d, ENNReal.ofReal
                (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n j)
                  (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) := by
        simpa [M] using hcert.2
      _ = ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ((n : ℝ) * Matrix.trace (categoricalCovariance (q θ).val))) +
            ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 *
              ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
                (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))) := hsplit
      _ ≤ ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := hbound
  exact approxDP_finiteHistogram_profile_attainment_bridge_of_uniform_target_residual_of_eventually
    (P := P) (sourceTarget := fun θ => (q θ).val) target
    (fun n => (approxDPBudgetFin d (ε n) (δ n)).1)
    (fun n => (approxDPBudgetFin d (ε n) (δ n)).2)
    (ContinuousLinearMap.id ℝ (E d))
    (by
      constructor
      · simp only [ContinuousLinearMap.adjoint_id]
      · intro x
        exact real_inner_self_nonneg) T U a
    queryRisk noiseRisk residualRisk residualRadius C η M (fun _ z => z)
    (fun _ => measurable_id) hM hwindow hquery_nonneg hnoise_nonneg
    hresidual_nonneg hextra_nonneg ha hη hresidual hresidual_cost hRisk
    hquery hnoise_limit hresidual_limit

end FormalDP
