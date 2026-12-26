import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.UniformRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceEndpoint
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceProfileRisk
import FormalDP.PrivateStatistics.Risk.ScalarProfileConstant

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / TruncatedLaplaceMinimax

Finite-sample minimax upper bounds furnished by the canonical truncated-Laplace
release.  The scalar-to-`E 1` embedding is shared with the uniform endpoint;
the privacy radius and the centred noise moment remain explicit in the bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FormalDP

/-! ### Scalar readout -/

theorem mechanismWorstCaseRisk_truncatedLaplaceRelease_scalarE1_eq
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : ℝ → Measure X) (q : Dataset X n → ℝ) (hq : Measurable q)
    (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) (T : Set ℝ) :
    mechanismWorstCaseRisk P scalarE1
      (truncatedLaplaceRelease q hq κ L hκ hL) scalarE1
      (ContinuousLinearMap.id ℝ (E 1)) T =
      ⨆ θ : T,
        mechanismRisk (truncatedLaplaceRelease q hq κ L hκ hL)
          (iidLaw (P θ.val) n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ.val) ^ 2)) := by
  unfold mechanismWorstCaseRisk
  apply iSup_congr
  intro θ
  congr 1
  funext z
  exact quadraticLoss_scalarE1 θ.val z

/-! ### Finite-sample minimax upper bound -/

/-- The canonical constant-query truncated-Laplace release gives a finite
sample approximate-DP minimax upper bound on every bounded scalar parameter
window.  The canonical radius is retained in the noise moment, so the bound
records both the privacy calibration and the actual finite-sample risk. -/
theorem truncatedLaplaceRelease_constant_approxDP_minimax_le
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (n : ℕ) (ε δ c R : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (T : Set ℝ) (hT : ∀ θ ∈ T, |θ - c| ≤ R) :
    approxDPMinimaxRisk P scalarE1 n ε δ
        (ContinuousLinearMap.id ℝ (E 1)) T ≤
      ENNReal.ofReal
        (R ^ 2 + ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw ε
          (dpTruncatedLaplaceRadius ε δ)) := by
  let L : ℝ := dpTruncatedLaplaceRadius ε δ
  let M := truncatedLaplaceRelease
    (fun _ : Dataset X n => c) measurable_const ε L hε (dpTruncatedLaplaceRadius_pos hε hδ)
  have hM : IsApproxDP M ε δ := by
    dsimp [M, L]
    apply isApproxDP_truncatedLaplaceRelease_of_dpRadius
      (fun _ : Dataset X n => c) measurable_const hε hδ
    intro S T hST
    rw [show |c - c| = 0 by simp]
    exact le_min (dpTruncatedLaplaceRadius_pos hε hδ).le (by norm_num)
  apply (approxDPMinimaxRisk_le_mechanism P scalarE1 M hM
    scalarE1 scalarE1_measurable (ContinuousLinearMap.id ℝ (E 1)) T).trans
  rw [show M = truncatedLaplaceRelease
    (fun _ : Dataset X n => c) measurable_const ε L hε
      (dpTruncatedLaplaceRadius_pos hε hδ) by rfl]
  rw [mechanismWorstCaseRisk_truncatedLaplaceRelease_scalarE1_eq]
  apply iSup_le
  intro θ
  rw [mechanismRisk_truncatedLaplaceRelease_additive]
  have hconst :
      (∫⁻ S : Dataset X n,
        ENNReal.ofReal (((fun _ : Dataset X n => c) S - θ.val) ^ 2)
          ∂iidLaw (P θ.val) n) = ENNReal.ofReal ((c - θ.val) ^ 2) := by
    simp
  rw [hconst]
  let I : ℝ := ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw ε L
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg (fun x => sq_nonneg x)
  rw [show (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw ε L) = I by rfl]
  rw [← ENNReal.ofReal_add (sq_nonneg (c - θ.val)) hI]
  apply ENNReal.ofReal_le_ofReal
  have hθ := hT θ.val θ.property
  have hR : 0 ≤ R := (abs_nonneg (θ.val - c)).trans hθ
  have hsquares : |θ.val - c| ^ 2 ≤ R ^ 2 :=
    (sq_le_sq₀ (abs_nonneg (θ.val - c)) hR).mpr hθ
  have heq : (c - θ.val) ^ 2 = |θ.val - c| ^ 2 := by
    calc
      (c - θ.val) ^ 2 = (θ.val - c) ^ 2 := by ring
      _ = |θ.val - c| ^ 2 := by rw [sq_abs]
  rw [heq]
  exact add_le_add_left hsquares _

/-! ### Query-dependent finite-sample upper bound -/

/-- A query-dependent canonical truncated-Laplace release gives a finite
approximate-DP minimax upper bound whenever its adjacent sensitivity fits the
calibrated radius and it is uniformly close to the target on the risk window.
The theorem keeps the query and the privacy certificate separate, so it can be
instantiated by a statistic constructed in a different module. -/
theorem truncatedLaplaceRelease_approxDP_minimax_le_of_query_error
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (n : ℕ) (q : Dataset X n → ℝ) (hq : Measurable q)
    (ε δ R : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (T : Set ℝ)
    (hSens : ∀ S T : Dataset X n, Adjacent S T →
      |q S - q T| ≤ min (dpTruncatedLaplaceRadius ε δ) 1)
    (hR : 0 ≤ R)
    (hbound : ∀ θ ∈ T, ∀ S : Dataset X n, |q S - θ| ≤ R) :
    approxDPMinimaxRisk P scalarE1 n ε δ
        (ContinuousLinearMap.id ℝ (E 1)) T ≤
      ENNReal.ofReal
        (R ^ 2 + ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw ε
          (dpTruncatedLaplaceRadius ε δ)) := by
  let L : ℝ := dpTruncatedLaplaceRadius ε δ
  let M := truncatedLaplaceRelease q hq ε L hε
    (dpTruncatedLaplaceRadius_pos hε hδ)
  have hM : IsApproxDP M ε δ := by
    dsimp [M, L]
    exact isApproxDP_truncatedLaplaceRelease_of_dpRadius q hq hε hδ hSens
  apply (approxDPMinimaxRisk_le_mechanism P scalarE1 M hM
    scalarE1 scalarE1_measurable (ContinuousLinearMap.id ℝ (E 1)) T).trans
  rw [show M = truncatedLaplaceRelease q hq ε L hε
      (dpTruncatedLaplaceRadius_pos hε hδ) by rfl]
  rw [mechanismWorstCaseRisk_truncatedLaplaceRelease_scalarE1_eq]
  apply iSup_le
  intro θ
  exact mechanismRisk_truncatedLaplaceRelease_le_of_query_error
    (iidLaw (P θ.val) n) q hq θ.val ε L R hε
      (dpTruncatedLaplaceRadius_pos hε hδ) hR (hbound θ.val θ.property)

/-! ### Interior profile candidate -/

/- The smaller interior profile radius yields a finite-sample upper bound with
   the scalar profile moment as its exact noise term.  This is a candidate
   bound for the displayed release, not a minimax equality over all private
   mechanisms. -/
theorem truncatedLaplaceInteriorProfileRelease_constant_approxDP_minimax_le
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (n : ℕ) (ε δ c R : ℝ) {κ : ℝ}
    (hκ : 0 < κ) (hκlt : κ < 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (T : Set ℝ) (hT : ∀ θ ∈ T, |θ - c| ≤ R) :
    approxDPMinimaxRisk P scalarE1 n ε δ
        (ContinuousLinearMap.id ℝ (E 1)) T ≤
      ENNReal.ofReal (R ^ 2 + scalarProfileMoment κ) := by
  let q : Dataset X n → E 1 := fun _ => scalarE1 c
  let M := (truncatedLaplaceInteriorProfileKernelE1 hκ hκlt).mechanism q measurable_const
  have hM : IsApproxDP M ε δ := by
    dsimp [M, q]
    apply isApproxDP_of_profileKernel_of_calibration
      (truncatedLaplaceInteriorProfileKernelE1 hκ hκlt)
      q measurable_const hκ.le hκlt.le hε hδ
    intro S T hST
    simp [q, dpCalibratedEta_nonneg hκ.le hε hδ hκlt.le]
  apply (approxDPMinimaxRisk_le_mechanism P scalarE1 M hM
    (fun z : E 1 => z) measurable_id (ContinuousLinearMap.id ℝ (E 1)) T).trans
  unfold mechanismWorstCaseRisk
  apply iSup_le
  intro θ
  change mechanismRisk M (iidLaw (P θ.val) n)
      (fun z : E 1 => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
        (scalarE1 θ.val) z) ≤ _
  simp only [quadraticLoss]
  have hbound : ∀ S : Dataset X n, ‖q S - scalarE1 θ.val‖ ≤ R := by
    intro S
    simp only [q]
    have hnorm : ‖scalarE1 c - scalarE1 θ.val‖ = |c - θ.val| := by
      unfold scalarE1
      rw [← sub_smul]
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [hnorm]
    have hθ := hT θ.val θ.property
    have hR : 0 ≤ R := (abs_nonneg (θ.val - c)).trans hθ
    have hsquares : |θ.val - c| ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (abs_nonneg (θ.val - c)) hR).mpr hθ
    have habs : |c - θ.val| ≤ R := by simpa [abs_sub_comm] using hθ
    exact habs
  have hRisk := isApproxDP_truncatedLaplaceInteriorProfileKernelE1_mechanism_with_query_error
    (P := iidLaw (P θ.val) n) q measurable_const (scalarE1 θ.val)
    κ ε δ R hκ hκlt hε hδ (by
      intro S T hST
      simp [q, dpCalibratedEta_nonneg hκ.le hε hδ hκlt.le])
      (by exact (abs_nonneg (θ.val - c)).trans (hT θ.val θ.property)) hbound
  have hMoment :
      (truncatedLaplaceProfileNoise κ
        (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ
        (by
          have hden : 0 < 2 * (1 - κ) := by linarith
          have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
          have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
            Real.log_pos (by linarith)
          exact div_pos hlog hκ)).secondMoment = scalarProfileMoment κ := by
    rw [truncatedLaplaceProfileNoise_secondMoment]
    simpa [scalarProfileInteriorThreshold] using
      (scalarProfileMoment_eq_truncatedLaplaceLaw_integral_sq hκ hκlt).symm
  simpa [M, quadraticLoss, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq, hMoment] using hRisk.2

/- The same finite minimax interface for the canonical profile radius keeps
   the noise second moment in its direct finite-dimensional form. -/
theorem truncatedLaplaceProfileRelease_constant_approxDP_minimax_le
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (n : ℕ) (ε δ c R : ℝ) {κ : ℝ}
    (hκ : 0 < κ) (hκlt : κ < 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (T : Set ℝ) (hT : ∀ θ ∈ T, |θ - c| ≤ R) :
    approxDPMinimaxRisk P scalarE1 n ε δ
        (ContinuousLinearMap.id ℝ (E 1)) T ≤
      ENNReal.ofReal
        (R ^ 2 +
          (truncatedLaplaceProfileNoise κ
            (truncatedLaplaceProfileRadius κ) hκ
            (truncatedLaplaceProfileRadius_pos hκ hκlt)).secondMoment) := by
  let q : Dataset X n → E 1 := fun _ => scalarE1 c
  let M := (truncatedLaplaceProfileKernelE1 hκ hκlt).mechanism q measurable_const
  have hM : IsApproxDP M ε δ := by
    dsimp [M, q]
    apply isApproxDP_of_profileKernel_of_calibration
      (truncatedLaplaceProfileKernelE1 hκ hκlt)
      q measurable_const hκ.le hκlt.le hε hδ
    intro S T hST
    simp [q, dpCalibratedEta_nonneg hκ.le hε hδ hκlt.le]
  apply (approxDPMinimaxRisk_le_mechanism P scalarE1 M hM
    (fun z : E 1 => z) measurable_id (ContinuousLinearMap.id ℝ (E 1)) T).trans
  unfold mechanismWorstCaseRisk
  apply iSup_le
  intro θ
  change mechanismRisk M (iidLaw (P θ.val) n)
      (fun z : E 1 => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
        (scalarE1 θ.val) z) ≤ _
  simp only [quadraticLoss]
  have hbound : ∀ S : Dataset X n, ‖q S - scalarE1 θ.val‖ ≤ R := by
    intro S
    simp only [q]
    have hnorm : ‖scalarE1 c - scalarE1 θ.val‖ = |c - θ.val| := by
      unfold scalarE1
      rw [← sub_smul]
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [hnorm]
    have hθ := hT θ.val θ.property
    have hR : 0 ≤ R := (abs_nonneg (θ.val - c)).trans hθ
    have hsquares : |θ.val - c| ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (abs_nonneg (θ.val - c)) hR).mpr hθ
    have habs : |c - θ.val| ≤ R := by simpa [abs_sub_comm] using hθ
    exact habs
  have hRisk := isApproxDP_truncatedLaplaceProfileKernelE1_mechanism_with_query_error
    (P := iidLaw (P θ.val) n) q measurable_const (scalarE1 θ.val)
    κ ε δ R hκ hκlt hε hδ (by
      intro S T hST
      simp [q, dpCalibratedEta_nonneg hκ.le hε hδ hκlt.le])
      (by exact (abs_nonneg (θ.val - c)).trans (hT θ.val θ.property)) hbound
  simpa [M, quadraticLoss, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq] using hRisk.2

/-! ### Limsup transfer from the finite release bound -/

/-- The finite canonical-radius bound can be transported to any sequence of
budgets, scales, and bounded parameter windows.  This is the reusable paper
layer interface: the caller supplies the normalization `a`; no asymptotic
claim about that normalization is hidden in the finite-DP argument. -/
theorem truncatedLaplaceRelease_constant_approxDP_minimax_limsup_le
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (ε δ c R a : ℕ → ℝ) (T : ℕ → Set ℝ)
    (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 < δ n)
    (hT : ∀ (n : ℕ) (θ : ℝ), θ ∈ T n → |θ - c n| ≤ R n) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P scalarE1 n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1)) (T n)) atTop ≤
      limsup (fun n => ENNReal.ofReal (a n) *
        ENNReal.ofReal (R n ^ 2 +
          ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
            (dpTruncatedLaplaceRadius (ε n) (δ n)))) atTop := by
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  exact Eventually.of_forall fun n =>
    mul_le_mul_right (truncatedLaplaceRelease_constant_approxDP_minimax_le
      P n (ε n) (δ n) (c n) (R n) (hε n) (hδ n) (T n) (hT n)) _

/-! ### Interior profile endpoint -/

/-- In the interior profile regime, the canonical constant truncated-Laplace
release gives the corresponding `γₙ²`-normalized minimax limsup bound on a
fixed bounded scalar window.  The hypotheses list the budget coordinates and
the actual one-record scale limit explicitly; the latter is redundant under
the displayed `εₙ,δₙ → 0` assumptions but is retained for downstream regime
interfaces. -/
theorem truncatedLaplaceRelease_constant_approxDP_minimax_limsup_le_of_inner
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (ε δ : ℕ → ℝ) (c R : ℝ) (T : Set ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκpos : 0 < κ) (hκlt : κ < 1)
    (hT : ∀ θ ∈ T, |θ - c| ≤ R) :
    limsup (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
      approxDPMinimaxRisk P scalarE1 n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1)) T) atTop ≤
      ENNReal.ofReal
        (truncatedLaplaceMomentProfile
          (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2) := by
  have hmoment := dpTruncatedLaplace_scaled_secondMoment_tendsto
    ε δ (Filter.Eventually.of_forall hεpos)
      (Filter.Eventually.of_forall hδpos) hε0 hδ0 hshare hκpos hκlt
  have hγsq0 : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2) atTop (𝓝 0) := by
    simpa using hγ0.pow 2
  have hquery : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 * R ^ 2)
      atTop (𝓝 0) := by
    simpa using hγsq0.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => R ^ 2)
      atTop (𝓝 (R ^ 2)))
  have hbound : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (R ^ 2 + ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
          (dpTruncatedLaplaceRadius (ε n) (δ n)))) atTop
      (𝓝 (truncatedLaplaceMomentProfile
        (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2)) := by
    have hsum := hquery.add hmoment
    simpa only [mul_add, zero_add] using hsum
  have hbound' : Tendsto
      (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
        ENNReal.ofReal (R ^ 2 +
          ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
            (dpTruncatedLaplaceRadius (ε n) (δ n)))) atTop
      (𝓝 (ENNReal.ofReal
        (truncatedLaplaceMomentProfile
          (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2))) := by
    have h := (ENNReal.continuous_ofReal.tendsto _).comp hbound
    apply h.congr'
    filter_upwards [] with n
    change ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2 *
      (R ^ 2 + ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
        (dpTruncatedLaplaceRadius (ε n) (δ n)))) = _
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
  have hle := truncatedLaplaceRelease_constant_approxDP_minimax_limsup_le
    P ε δ (fun _ => c) (fun _ => R)
      (fun n => (dpGamma (ε n) (δ n)) ^ 2) (fun _ => T)
      hεpos hδpos (by
        intro n θ hθ
        simpa using hT θ hθ)
  rw [hbound'.limsup_eq] at hle
  exact hle

/-! ### Pure-DP profile endpoint -/

/-- The same limsup transfer at the pure-DP profile endpoint.  The budget
divergence hypothesis is the explicit canonical-radius condition, while
`hγ0` controls the bounded-window query term after `γₙ²` normalization. -/
theorem truncatedLaplaceRelease_constant_approxDP_minimax_limsup_le_of_pure
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (ε δ : ℕ → ℝ) (c R : ℝ) (T : Set ℝ)
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hAδ : Tendsto
      (fun n => (Real.exp (ε n) - 1) / δ n) atTop atTop)
    (hratio : Tendsto
      (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 1))
    (hT : ∀ θ ∈ T, |θ - c| ≤ R) :
    limsup (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
      approxDPMinimaxRisk P scalarE1 n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1)) T) atTop ≤ ENNReal.ofReal 2 := by
  have hmoment := dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_budget
    ε δ (Filter.Eventually.of_forall hεpos)
      (Filter.Eventually.of_forall hδpos) hAδ hratio
  have hγsq0 : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2) atTop (𝓝 0) := by
    simpa using hγ0.pow 2
  have hquery : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 * R ^ 2)
      atTop (𝓝 0) := by
    simpa using hγsq0.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => R ^ 2)
      atTop (𝓝 (R ^ 2)))
  have hbound : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (R ^ 2 + ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
          (dpTruncatedLaplaceRadius (ε n) (δ n)))) atTop (𝓝 2) := by
    have hsum := hquery.add hmoment
    simpa only [mul_add, zero_add] using hsum
  have hbound' : Tendsto
      (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
        ENNReal.ofReal (R ^ 2 +
          ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
            (dpTruncatedLaplaceRadius (ε n) (δ n)))) atTop
      (𝓝 (ENNReal.ofReal 2)) := by
    have h := (ENNReal.continuous_ofReal.tendsto _).comp hbound
    apply h.congr'
    filter_upwards [] with n
    change ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2 *
      (R ^ 2 + ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
        (dpTruncatedLaplaceRadius (ε n) (δ n)))) = _
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
  have hle := truncatedLaplaceRelease_constant_approxDP_minimax_limsup_le
    P ε δ (fun _ => c) (fun _ => R)
      (fun n => (dpGamma (ε n) (δ n)) ^ 2) (fun _ => T)
      hεpos hδpos (by
        intro n θ hθ
        simpa using hT θ hθ)
  rw [hbound'.limsup_eq] at hle
  exact hle


/-- A query-dependent canonical truncated-Laplace release yields a
sequence-level approximate-DP minimax upper bound on a moving scalar
parameter window.  The query term is required explicitly in normalized
`toReal` form, while the noise term is supplied by the canonical-radius
endpoint theorem; this is an upper-bound bridge and does not assert minimax
attainment or a matching lower bound. -/
theorem truncatedLaplaceRelease_approxDP_minimax_limsup_le_of_query_sequence_term
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (q : ∀ n : ℕ, Dataset X n → ℝ) (hq : ∀ n, Measurable (q n))
    (θ ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 < δ n)
    (hSens : ∀ n, ∀ S T : Dataset X n, Adjacent S T →
      |q n S - q n T| ≤ min (dpTruncatedLaplaceRadius (ε n) (δ n)) 1)
    {κ : ℝ} (hε0 : Tendsto ε atTop (𝓝 0))
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκpos : 0 < κ) (hκlt : κ < 1)
    (hquery : ∀ n, (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2)
      ∂iidLaw (P (θ n)) n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2)
          ∂iidLaw (P (θ n)) n).toReal) atTop (𝓝 0)) :
    limsup (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
      approxDPMinimaxRisk P scalarE1 n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) atTop ≤
      ENNReal.ofReal
        (truncatedLaplaceMomentProfile
          (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2) := by
  let M : ∀ n : ℕ, Mechanism X ℝ n := fun n =>
    truncatedLaplaceRelease (q n) (hq n) (ε n)
      (dpTruncatedLaplaceRadius (ε n) (δ n)) (hε n)
      (dpTruncatedLaplaceRadius_pos (hε n) (hδ n))
  have hM : ∀ n, IsApproxDP (M n) (ε n) (δ n) := by
    intro n
    dsimp [M]
    exact isApproxDP_truncatedLaplaceRelease_of_dpRadius
      (q n) (hq n) (hε n) (hδ n) (hSens n)
  have hupper := approxDP_mechanismSequence_risk_limsup_upperBound
    P scalarE1 ε δ (ContinuousLinearMap.id ℝ (E 1))
      (fun n => ({θ n} : Set ℝ))
      (fun n => (dpGamma (ε n) (δ n)) ^ 2) M hM
      (fun _ : ℕ => fun z : ℝ => scalarE1 z)
      (fun _ => scalarE1_measurable)
  apply hupper.trans
  have hM_eq (n : ℕ) : M n =
      truncatedLaplaceRelease (q n) (hq n) (ε n)
        (dpTruncatedLaplaceRadius (ε n) (δ n)) (hε n)
        (dpTruncatedLaplaceRadius_pos (hε n) (hδ n)) := by rfl
  have hRiskFinite (n : ℕ) :
      (mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))) ≠ ⊤ := by
    rw [hM_eq, mechanismRisk_truncatedLaplaceRelease_additive]
    exact (ENNReal.add_ne_top).2 ⟨hquery n, by simp⟩
  have hWorstEq (n : ℕ) :
      mechanismWorstCaseRisk P scalarE1 (M n) (fun z : ℝ => scalarE1 z)
        (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ) =
      mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2)) := by
    unfold mechanismWorstCaseRisk
    apply le_antisymm
    · apply iSup_le
      intro u
      have hu : u.val = θ n := Set.mem_singleton_iff.mp u.property
      rw [hu]
      rw [show (fun z : ℝ => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
          (scalarE1 (θ n)) ((fun z : ℝ => scalarE1 z) z)) =
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2)) by
            funext z
            simpa using quadraticLoss_scalarE1 (θ n) z]
    · have hle := le_iSup (fun u : ({θ n} : Set ℝ) =>
        mechanismRisk (M n) (iidLaw (P u.val) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
            (scalarE1 u.val) (scalarE1 z))) ⟨θ n, by simp⟩
      simpa [quadraticLoss_scalarE1] using hle
  have hL : ∀ n, 0 < dpTruncatedLaplaceRadius (ε n) (δ n) := by
    intro n
    exact dpTruncatedLaplaceRadius_pos (hε n) (hδ n)
  have hnoise := dpTruncatedLaplace_scaled_secondMoment_tendsto
    ε δ (Filter.Eventually.of_forall hε)
      (Filter.Eventually.of_forall hδ) hε0 hδ0 hshare hκpos hκlt
  have hrisk := mechanismRisk_truncatedLaplaceRelease_dep_scaledRisk_tendsto_of_query_term
    (fun n => iidLaw (P (θ n)) n) q hq θ ε
      (fun n => dpTruncatedLaplaceRadius (ε n) (δ n))
      (fun n => (dpGamma (ε n) (δ n)) ^ 2)
      (truncatedLaplaceMomentProfile
        (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2)
      hε hL hquery hquery_term hnoise
  have hright :
      limsup (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
        mechanismWorstCaseRisk P scalarE1 (M n) (fun z : ℝ => scalarE1 z)
          (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) atTop =
      ENNReal.ofReal
        (truncatedLaplaceMomentProfile
          (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2) := by
    have hright_eq :
        (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
          mechanismWorstCaseRisk P scalarE1 (M n) (fun z : ℝ => scalarE1 z)
            (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) =
        (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
          ENNReal.ofReal ((mechanismRisk (M n) (iidLaw (P (θ n)) n)
            (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)) := by
      funext n
      rw [hWorstEq n, ENNReal.ofReal_toReal (hRiskFinite n)]
    rw [hright_eq]
    exact limsup_ofReal_mul_ofReal_eq_of_tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2)
      (fun n => (mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      (truncatedLaplaceMomentProfile
        (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2)
      (fun n => sq_nonneg _)
      (by simpa [hM_eq] using hrisk)
  exact le_of_eq hright


/-- The moving-query pure-DP endpoint has the corresponding minimax upper
bound.  The explicit budget divergence and scale-ratio hypotheses are kept
separate from the query sensitivity and normalized query-error hypotheses. -/
theorem truncatedLaplaceRelease_approxDP_minimax_limsup_le_of_query_sequence_term_of_pure
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (q : ∀ n : ℕ, Dataset X n → ℝ) (hq : ∀ n, Measurable (q n))
    (θ ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 < δ n)
    (hSens : ∀ n, ∀ S T : Dataset X n, Adjacent S T →
      |q n S - q n T| ≤ min (dpTruncatedLaplaceRadius (ε n) (δ n)) 1)
    (hAδ : Tendsto
      (fun n => (Real.exp (ε n) - 1) / δ n) atTop atTop)
    (hratio : Tendsto
      (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 1))
    (hquery : ∀ n, (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2)
      ∂iidLaw (P (θ n)) n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2)
          ∂iidLaw (P (θ n)) n).toReal) atTop (𝓝 0)) :
    limsup (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
      approxDPMinimaxRisk P scalarE1 n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) atTop ≤
      ENNReal.ofReal 2 := by
  let M : ∀ n : ℕ, Mechanism X ℝ n := fun n =>
    truncatedLaplaceRelease (q n) (hq n) (ε n)
      (dpTruncatedLaplaceRadius (ε n) (δ n)) (hε n)
      (dpTruncatedLaplaceRadius_pos (hε n) (hδ n))
  have hM : ∀ n, IsApproxDP (M n) (ε n) (δ n) := by
    intro n
    dsimp [M]
    exact isApproxDP_truncatedLaplaceRelease_of_dpRadius
      (q n) (hq n) (hε n) (hδ n) (hSens n)
  have hupper := approxDP_mechanismSequence_risk_limsup_upperBound
    P scalarE1 ε δ (ContinuousLinearMap.id ℝ (E 1))
      (fun n => ({θ n} : Set ℝ))
      (fun n => (dpGamma (ε n) (δ n)) ^ 2) M hM
      (fun _ : ℕ => fun z : ℝ => scalarE1 z)
      (fun _ => scalarE1_measurable)
  apply hupper.trans
  have hM_eq (n : ℕ) : M n =
      truncatedLaplaceRelease (q n) (hq n) (ε n)
        (dpTruncatedLaplaceRadius (ε n) (δ n)) (hε n)
        (dpTruncatedLaplaceRadius_pos (hε n) (hδ n)) := by rfl
  have hRiskFinite (n : ℕ) :
      (mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))) ≠ ⊤ := by
    rw [hM_eq, mechanismRisk_truncatedLaplaceRelease_additive]
    exact (ENNReal.add_ne_top).2 ⟨hquery n, by simp⟩
  have hWorstEq (n : ℕ) :
      mechanismWorstCaseRisk P scalarE1 (M n) (fun z : ℝ => scalarE1 z)
        (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ) =
      mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2)) := by
    unfold mechanismWorstCaseRisk
    apply le_antisymm
    · apply iSup_le
      intro u
      have hu : u.val = θ n := Set.mem_singleton_iff.mp u.property
      rw [hu]
      rw [show (fun z : ℝ => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
          (scalarE1 (θ n)) ((fun z : ℝ => scalarE1 z) z)) =
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2)) by
            funext z
            simpa using quadraticLoss_scalarE1 (θ n) z]
    · have hle := le_iSup (fun u : ({θ n} : Set ℝ) =>
        mechanismRisk (M n) (iidLaw (P u.val) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
            (scalarE1 u.val) (scalarE1 z))) ⟨θ n, by simp⟩
      simpa [quadraticLoss_scalarE1] using hle
  have hrisk := dpTruncatedLaplaceRelease_dep_scaledRisk_tendsto_of_query_sequence_term_of_budget
    (fun n => iidLaw (P (θ n)) n) q hq θ ε δ
      hε hδ hAδ hratio hquery hquery_term
  have hright :
      limsup (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
        mechanismWorstCaseRisk P scalarE1 (M n) (fun z : ℝ => scalarE1 z)
          (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) atTop =
      ENNReal.ofReal 2 := by
    have hright_eq :
        (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
          mechanismWorstCaseRisk P scalarE1 (M n) (fun z : ℝ => scalarE1 z)
            (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) =
        (fun n => ENNReal.ofReal ((dpGamma (ε n) (δ n)) ^ 2) *
          ENNReal.ofReal ((mechanismRisk (M n) (iidLaw (P (θ n)) n)
            (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)) := by
      funext n
      rw [hWorstEq n, ENNReal.ofReal_toReal (hRiskFinite n)]
    rw [hright_eq]
    exact limsup_ofReal_mul_ofReal_eq_of_tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2)
      (fun n => (mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      (2 : ℝ)
      (fun n => sq_nonneg _)
      (by simpa [hM_eq] using hrisk)
  exact le_of_eq hright

end FormalDP
