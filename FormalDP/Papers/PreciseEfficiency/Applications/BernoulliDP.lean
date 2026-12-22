import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.BernoulliCountOutput
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.BernoulliCountLimit
import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.PrivateStatistics.Risk.ScalarProfileWindow
import FormalDP.Statistics.Decision.Risk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetMeanProjection
import FormalDP.Papers.PreciseEfficiency.Applications.Categorical.Constants
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetBernoulliMean
import FormalDP.Papers.PreciseEfficiency.LowerBounds.ApproximateDP
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits
import FormalDP.Papers.PreciseEfficiency.Setup.DPBudgetLimit

/-!
# Papers / PreciseEfficiency / Applications / BernoulliDP

Exact approximate-DP local minimax efficiency for the Bernoulli model,
including all finite regimes and the sampling endpoint.
This file keeps the closed categorical law used by the finite-budget release
and relates it to the interior categorical DQM model used by the sampling
lower bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators

namespace FormalDP

/-! The scalar coordinate and Euclidean norm identities used by the open/closed
categorical parameter bridge. -/

theorem bernoulliDP_scalarE1_coord (x : ℝ) : scalarE1 x 0 = x := by
  simp [scalarE1, EuclideanSpace.basisFun_apply]

theorem bernoulliDP_scalarE1_eq_of_coord (z : E 1) : scalarE1 (z 0) = z := by
  ext i
  fin_cases i
  simp [scalarE1, EuclideanSpace.basisFun_apply]

theorem bernoulliDP_norm_sub_scalarE1 (z : E 1) (x : ℝ) :
    ‖z - scalarE1 x‖ = |z 0 - x| := by
  rw [show z - scalarE1 x = scalarE1 (z 0) - scalarE1 x by
    rw [bernoulliDP_scalarE1_eq_of_coord]]
  rw [show scalarE1 (z 0) - scalarE1 x = scalarE1 (z 0 - x) by
    unfold scalarE1
    rw [sub_smul]]
  unfold scalarE1
  simp [norm_smul, EuclideanSpace.basisFun_apply]

/-! The interior parameter used at the scalar center. -/

def bernoulliDPInteriorCenter (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) :
    CategoricalParameter 1 :=
  bernoulliCategoricalParameter ⟨p₀, hp₀⟩

theorem bernoulliDPInteriorCenter_coord (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) :
    (bernoulliDPInteriorCenter p₀ hp₀).val 0 = p₀ := by
  exact bernoulliCategoricalParameter_coordinate ⟨p₀, hp₀⟩

theorem bernoulliDPInteriorCenter_eq_scalarE1 (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) :
    (bernoulliDPInteriorCenter p₀ hp₀).val = scalarE1 p₀ := by
  ext i
  fin_cases i
  simp [bernoulliDPInteriorCenter, bernoulliCategoricalParameter, scalarE1,
    EuclideanSpace.basisFun_apply]

/-! The open DQM law agrees with the closed law on interior parameters. -/

theorem bernoulliDP_interiorLaw_eq_closedLaw
    (θ : CategoricalParameter 1) :
    (Measure.count : Measure (Option (Fin 1))).withDensity
        (fun x => ((categoricalDQM 1).density θ.val x : ℝ≥0∞)) =
      closedCategoricalLaw (CategoricalParameter.toClosed θ) := by
  rw [categoricalDQM_law, closedCategoricalLaw_interior]

theorem bernoulliDP_open_mem_closedWindow
    (p₀ r : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    {θ : E 1} (hθ : θ ∈ openCategoricalSimplex 1)
    (hθr : ‖θ - (bernoulliDPInteriorCenter p₀ hp₀).val‖ ≤ r) :
    (CategoricalParameter.toClosed ⟨θ, hθ⟩).val 0 - p₀ ∈ Icc (-r) r := by
  rw [mem_Icc]
  rw [show (CategoricalParameter.toClosed ⟨θ, hθ⟩).val 0 = θ 0 by rfl]
  rw [← abs_le]
  rw [← bernoulliDP_norm_sub_scalarE1 θ p₀]
  rw [← bernoulliDPInteriorCenter_eq_scalarE1 p₀ hp₀]
  exact hθr

/-! A local minimax comparison.  The open DQM experiment is restricted to the
interior part of the closed Bernoulli window; since the approximate-DP
feasibility predicate is global and does not depend on the parameter set, the
closed experiment has at least this risk for every estimator kernel. -/

def bernoulliDPOpenWindow (p₀ r : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) : Set (E 1) :=
  {θ | θ ∈ openCategoricalSimplex 1 ∧
    ‖θ - (bernoulliDPInteriorCenter p₀ hp₀).val‖ ≤ r}

theorem bernoulliDP_open_minimax_le_closed
    (p₀ r : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    {n : ℕ} (ε δ : ℝ)
    (W : E 1 →L[ℝ] E 1) :
    approxDPMinimaxRisk
        (fun θ : E 1 => (Measure.count : Measure (Option (Fin 1))).withDensity
          (fun x => ((categoricalDQM 1).density θ x : ℝ≥0∞)))
        id n ε δ W (bernoulliDPOpenWindow p₀ r hp₀) ≤
      approxDPMinimaxRisk closedCategoricalLaw Subtype.val n ε δ W
        (bernoulliMeanWindow p₀ r) := by
  unfold approxDPMinimaxRisk
  apply iInf_mono
  intro K
  apply iSup_le
  intro θ
  let qc : ClosedCategoricalParameter 1 :=
    CategoricalParameter.toClosed ⟨θ.val, θ.property.1⟩
  have hqc : qc ∈ bernoulliMeanWindow p₀ r := by
    change |qc.val 0 - p₀| ≤ r
    have hmem := bernoulliDP_open_mem_closedWindow p₀ r hp₀ θ.property.1 θ.property.2
    rw [show qc.val 0 - p₀ = θ.val 0 - p₀ by rfl]
    exact abs_le.mpr hmem
  have hle := le_worstCaseQuadraticRisk closedCategoricalLaw Subtype.val K.val W
    (bernoulliMeanWindow p₀ r) qc hqc
  have hlaw :
      (Measure.count : Measure (Option (Fin 1))).withDensity
          (fun x => ((categoricalDQM 1).density θ.val x : ℝ≥0∞)) =
        closedCategoricalLaw qc := by
    exact bernoulliDP_interiorLaw_eq_closedLaw ⟨θ.val, θ.property.1⟩
  change iidQuadraticRisk
      (fun θ : E 1 => (Measure.count : Measure (Option (Fin 1))).withDensity
        (fun x => ((categoricalDQM 1).density θ x : ℝ≥0∞))) id K.val W θ.val ≤ _
  unfold iidQuadraticRisk
  change quadraticRisk K.val
      (iidLaw
        ((Measure.count : Measure (Option (Fin 1))).withDensity
          (fun x => ((categoricalDQM 1).density θ.val x : ℝ≥0∞))) n) W θ.val ≤ _
  rw [hlaw]
  exact hle

/-! A slowly expanding common-scale window is also an expanding root-`n`
window in the sampling regime.  The pointwise identity
`σ² = n⁻¹ + τ⁻²` makes the comparison transparent and avoids any hidden
positivity assumption on the initial finite prefix. -/

theorem bernoulliDP_sampling_window_wide
    (R : ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hRnonneg : ∀ n, 0 ≤ R n)
    (hR : Tendsto R atTop atTop) :
    Tendsto
      (fun n : ℕ => Real.sqrt (n : ℝ) *
        (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ hR
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hσ : 1 ≤ (n : ℝ) * dpSigmaSq n (ε n) (δ n) := by
    rw [dpSigmaSq_eq]
    rw [mul_add, mul_inv_cancel₀ hnR.ne']
    linarith [mul_nonneg (le_of_lt hnR)
      (sq_nonneg (dpTau n (ε n) (δ n))⁻¹)]
  have hsqrt : 1 ≤ Real.sqrt (n : ℝ) *
      Real.sqrt (dpSigmaSq n (ε n) (δ n)) := by
    rw [← Real.sqrt_mul (le_of_lt hnR)]
    exact Real.one_le_sqrt.mpr hσ
  calc
    R n = 1 * R n := by ring
    _ ≤ (Real.sqrt (n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) * R n :=
      mul_le_mul_of_nonneg_right hsqrt (hRnonneg n)
    _ = Real.sqrt (n : ℝ) *
        (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) := by ring

/-! Fisher information of the interior Bernoulli center, in the exact scalar
normalization used by the closed categorical risk. -/

theorem bernoulliDP_sampling_constant
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (finiteInverseLoss
      (operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)))
      (operatorMatrix 1
        (fisherInformation
          ((categoricalDQM 1).score (bernoulliDPInteriorCenter p₀ hp₀))))) =
      ENNReal.ofReal (p₀ * (1 - p₀)) := by
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
  rw [hid, categoricalDQM_fisher, finiteInverseLoss_fin_one]
  congr 1
  simp [categoricalPrecision, Matrix.diagonal, Matrix.vecMulVec_apply]
  rw [bernoulliDPInteriorCenter_coord p₀ hp₀]
  have hp : p₀ ≠ 0 := hp₀.1.ne'
  have hq : 1 - p₀ ≠ 0 := (sub_pos.mpr hp₀.2).ne'
  have hsum : p₀⁻¹ + (1 - p₀)⁻¹ = (p₀ * (1 - p₀))⁻¹ := by
    field_simp [hp, hq]
    ring
  rw [hsum, inv_inv]

/-! The sampling lower bound in the paper's common-variance normalization.  The
interior DQM lower bound is first transported to the closed Bernoulli window;
the identity `n * σ² → 1` then changes its `n` normalization to `σ⁻²`. -/

theorem bernoulliDP_sampling_approxDP_minimax_lower
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (R : ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hRnonneg : ∀ n, 0 ≤ R n)
    (hR : Tendsto R atTop atTop)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    (hscaleLim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ENNReal.ofReal (p₀ * (1 - p₀)) ≤
      liminf (fun n : ℕ => ENNReal.ofReal
        ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliMeanWindow p₀
            (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop := by
  let θ₀ : CategoricalParameter 1 := bernoulliDPInteriorCenter p₀ hp₀
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    constructor
    · simp only [ContinuousLinearMap.adjoint_id]
    · intro z
      exact real_inner_self_nonneg
  have hF : PositiveDefinite (fisherInformation ((categoricalDQM 1).score θ₀)) := by
    apply (operatorMatrix_posDef_iff _).mp
    exact categoricalDQM_fisher_posDef θ₀
  let r : ℕ → ℝ := fun n =>
    R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop := by
    simpa [r] using bernoulliDP_sampling_window_wide R ε δ hRnonneg hR
  have hlocal := DQMDensityModel.sampling_expandingWindow_approxDP_minimax_lower
    (categoricalDQM 1) θ₀ (ContinuousLinearMap.id ℝ (E 1)) hW hF r ε δ hε hδ hr
  have hopen : ENNReal.ofReal (p₀ * (1 - p₀)) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
        approxDPMinimaxRisk
          (fun θ : E 1 => (Measure.count : Measure (Option (Fin 1))).withDensity
            (fun x => ((categoricalDQM 1).density θ x : ℝ≥0∞)))
          id n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliDPOpenWindow p₀ (r n) hp₀)) atTop := by
    have hlocal' := hlocal
    dsimp [θ₀, r] at hlocal'
    rw [bernoulliDP_sampling_constant p₀ hp₀] at hlocal'
    simpa [bernoulliDPOpenWindow] using hlocal'
  have hraw_mono : ∀ n : ℕ,
      ENNReal.ofReal (n : ℝ) *
          approxDPMinimaxRisk
            (fun θ : E 1 => (Measure.count : Measure (Option (Fin 1))).withDensity
              (fun x => ((categoricalDQM 1).density θ x : ℝ≥0∞)))
            id n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
            (bernoulliDPOpenWindow p₀ (r n) hp₀) ≤
        ENNReal.ofReal (n : ℝ) *
          approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
            (ContinuousLinearMap.id ℝ (E 1))
            (bernoulliMeanWindow p₀ (r n)) := by
    intro n
    apply mul_le_mul_right
    exact bernoulliDP_open_minimax_le_closed p₀ (r n) hp₀
      (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
  have hclosed_raw : ENNReal.ofReal (p₀ * (1 - p₀)) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1)) (bernoulliMeanWindow p₀ (r n))) atTop := by
    apply hopen.trans
    apply liminf_le_liminf (f := atTop) (u := fun n : ℕ =>
      ENNReal.ofReal (n : ℝ) *
        approxDPMinimaxRisk
          (fun θ : E 1 => (Measure.count : Measure (Option (Fin 1))).withDensity
            (fun x => ((categoricalDQM 1).density θ x : ℝ≥0∞)))
          id n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliDPOpenWindow p₀ (r n) hp₀))
      (v := fun n : ℕ => ENNReal.ofReal (n : ℝ) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1)) (bernoulliMeanWindow p₀ (r n)))
      (Filter.Eventually.of_forall hraw_mono)
      (by isBoundedDefault) (by isBoundedDefault)
  have hscale : Tendsto (fun n : ℕ =>
      (n : ℝ) * dpSigmaSq n (ε n) (δ n)) atTop (𝓝 1) :=
    dpSigmaSq_mul_nat_tendsto_one_of_lambda_atTop ε δ hγ hscaleLim
  have hinv : Tendsto (fun n : ℕ =>
      ((n : ℝ) * dpSigmaSq n (ε n) (δ n))⁻¹) atTop (𝓝 1) := by
    simpa using hscale.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have huinv : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((n : ℝ) * dpSigmaSq n (ε n) (δ n))⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1 |>.comp hinv)
  let risk : ℕ → ℝ≥0∞ := fun n =>
    approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
      (ContinuousLinearMap.id ℝ (E 1)) (bernoulliMeanWindow p₀ (r n))
  have hscaled : ENNReal.ofReal (p₀ * (1 - p₀)) ≤
      liminf (fun n : ℕ =>
        ENNReal.ofReal ((n : ℝ) * dpSigmaSq n (ε n) (δ n))⁻¹ *
          (ENNReal.ofReal (n : ℝ) * risk n)) atTop := by
    have hmul := ENNReal.le_liminf_mul
      (u := fun n : ℕ => ENNReal.ofReal
        ((n : ℝ) * dpSigmaSq n (ε n) (δ n))⁻¹)
      (v := fun n : ℕ => ENNReal.ofReal (n : ℝ) * risk n) (f := atTop)
    rw [huinv.liminf_eq, one_mul] at hmul
    exact hclosed_raw.trans hmul
  apply hscaled.trans_eq
  apply liminf_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hγn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsig : 0 < dpSigmaSq n (ε n) (δ n) :=
    dpSigmaSq_pos_of_pos hn (hε n) (hδ n) (ne_of_gt hγn)
  have hcancel :
      ((n : ℝ) * dpSigmaSq n (ε n) (δ n))⁻¹ * (n : ℝ) =
        (dpSigmaSq n (ε n) (δ n))⁻¹ := by
    field_simp [hnR.ne', hsig.ne']
  change ENNReal.ofReal ((n : ℝ) * dpSigmaSq n (ε n) (δ n))⁻¹ *
      (ENNReal.ofReal (n : ℝ) * risk n) =
    ENNReal.ofReal (dpSigmaSq n (ε n) (δ n))⁻¹ * risk n
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)), hcancel]

/-! The matching projected release gives the sampling endpoint equality. -/

theorem bernoulliDP_sampling_approxDP_minimax_tendsto
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (R : ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hRnonneg : ∀ n, 0 ≤ R n)
    (hR : Tendsto R atTop atTop)
    (hphysical : Tendsto
      (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 0))
    {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hscaleLim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
        ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (bernoulliMeanWindow p₀
          (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop
      (𝓝 (ENNReal.ofReal (p₀ * (1 - p₀)))) := by
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) :=
    hγ.mono (fun n hn => dpGamma_pos_of_ne_zero (hε n) (hδ n) hn)
  have hlower := bernoulliDP_sampling_approxDP_minimax_lower p₀ hp₀ R ε δ
    hRnonneg hR hε hδ hγpos hscaleLim
  let T : ℕ → Set (ClosedCategoricalParameter 1) := fun n =>
    bernoulliMeanWindow p₀
      (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
  let a : ℕ → ℝ := fun n => (dpSigmaSq n (ε n) (δ n))⁻¹
  let M : ∀ n : ℕ, Mechanism (Option (Fin 1)) (E 1) n := fun n =>
    dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
      (by norm_num) n (ε n) (δ n) (hε n) (hδ n)
  have hM : ∀ n, IsApproxDP (M n) (ε n) (δ n) := by
    intro n
    exact dpFiniteBudgetProjectedMeanMechanism_isApproxDP
      bernoulliMeanStatistic 0 1 (by norm_num) n (hε n) (hδ n)
  have hg : ∀ n : ℕ, Measurable (fun z : E 1 => z) := fun _ => measurable_id
  have hupper := approxDP_mechanismSequence_risk_limsup_upperBound
    closedCategoricalLaw (fun q : ClosedCategoricalParameter 1 => q.val)
      ε δ (ContinuousLinearMap.id ℝ (E 1)) T a M hM
      (fun _ : ℕ => fun z : E 1 => z) hg
  have hWorstEq (n : ℕ) :
      mechanismWorstCaseRisk closedCategoricalLaw
          (fun q : ClosedCategoricalParameter 1 => q.val)
          (M n) (fun z : E 1 => z) (ContinuousLinearMap.id ℝ (E 1)) (T n) =
        (⨆ q : {q : ClosedCategoricalParameter 1 // q ∈ T n},
          mechanismRisk (M n) (iidLaw (closedCategoricalLaw q.val) n)
            (fun z => ENNReal.ofReal
              (‖z - ∫ x, bernoulliMeanStatistic.toFun x
                ∂closedCategoricalLaw q.val‖ ^ 2))) := by
    unfold mechanismWorstCaseRisk
    apply iSup_congr
    intro q
    rw [bernoulliMeanStatistic_mean]
    simp [quadraticLoss, ContinuousLinearMap.id_apply]
  have hupper' :
      limsup (fun n : ℕ => ENNReal.ofReal (a n) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1)) (T n)) atTop ≤
      ENNReal.ofReal (p₀ * (1 - p₀)) := by
    apply hupper.trans
    have hbound := dpFiniteBudgetBernoulliMeanProjected_normalized_limsup_le_sampling
      p₀ hp₀ R ε δ hRnonneg hphysical hε hδ hγ hε0 hshare hκ hκ1 hscaleLim
    rw [show (fun n : ℕ => ENNReal.ofReal (a n) *
        mechanismWorstCaseRisk closedCategoricalLaw
          (fun q : ClosedCategoricalParameter 1 => q.val)
          (M n) (fun z : E 1 => z) (ContinuousLinearMap.id ℝ (E 1)) (T n)) =
      (fun n : ℕ => ENNReal.ofReal (a n) *
        (⨆ q : {q : ClosedCategoricalParameter 1 // q ∈ T n},
          mechanismRisk (M n) (iidLaw (closedCategoricalLaw q.val) n)
            (fun z => ENNReal.ofReal
              (‖z - ∫ x, bernoulliMeanStatistic.toFun x
                ∂closedCategoricalLaw q.val‖ ^ 2)))) by
      funext n
      rw [hWorstEq, show T n = bernoulliMeanWindow p₀
        (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) by rfl]]
    exact hbound
  have hlow : ENNReal.ofReal (p₀ * (1 - p₀)) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (a n) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1)) (T n)) atTop := by
    simpa [a, T] using hlower
  apply tendsto_of_le_liminf_of_limsup_le hlow hupper'
    (by isBoundedDefault) (by isBoundedDefault)

/-! The same projected release attains the endpoint at the level of its actual
worst-case risk, so the upper-bound mechanism and the minimax lower bound use
one common release sequence. -/

theorem bernoulliDP_sampling_projected_mechanism_tendsto
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (R : ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hRnonneg : ∀ n, 0 ≤ R n)
    (hR : Tendsto R atTop atTop)
    (hphysical : Tendsto
      (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 0))
    {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hscaleLim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
        ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ q : {q : ClosedCategoricalParameter 1 //
          q ∈ bernoulliMeanWindow p₀
            (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))},
        mechanismRisk
          (dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
            (by norm_num) n (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal
            (‖z - ∫ x, bernoulliMeanStatistic.toFun x
              ∂closedCategoricalLaw q.val‖ ^ 2)))) atTop
      (𝓝 (ENNReal.ofReal (p₀ * (1 - p₀)))) := by
  let T : ℕ → Set (ClosedCategoricalParameter 1) := fun n =>
    bernoulliMeanWindow p₀
      (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
  let a : ℕ → ℝ := fun n => (dpSigmaSq n (ε n) (δ n))⁻¹
  let M : ∀ n : ℕ, Mechanism (Option (Fin 1)) (E 1) n := fun n =>
    dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
      (by norm_num) n (ε n) (δ n) (hε n) (hδ n)
  have hM : ∀ n, IsApproxDP (M n) (ε n) (δ n) := by
    intro n
    exact dpFiniteBudgetProjectedMeanMechanism_isApproxDP
      bernoulliMeanStatistic 0 1 (by norm_num) n (hε n) (hδ n)
  have hg : ∀ n : ℕ, Measurable (fun z : E 1 => z) := fun _ => measurable_id
  have hWorstEq (n : ℕ) :
      mechanismWorstCaseRisk closedCategoricalLaw
          (fun q : ClosedCategoricalParameter 1 => q.val)
          (M n) (fun z : E 1 => z) (ContinuousLinearMap.id ℝ (E 1)) (T n) =
        (⨆ q : {q : ClosedCategoricalParameter 1 // q ∈ T n},
          mechanismRisk (M n) (iidLaw (closedCategoricalLaw q.val) n)
            (fun z => ENNReal.ofReal
              (‖z - ∫ x, bernoulliMeanStatistic.toFun x
                ∂closedCategoricalLaw q.val‖ ^ 2))) := by
    unfold mechanismWorstCaseRisk
    apply iSup_congr
    intro q
    rw [bernoulliMeanStatistic_mean]
    simp [quadraticLoss, ContinuousLinearMap.id_apply]
  have hminimax := bernoulliDP_sampling_approxDP_minimax_tendsto
    p₀ hp₀ R ε δ hRnonneg hR hphysical hε hδ hγ hε0 hshare hκ hκ1 hscaleLim
  have hminimax_lower : ENNReal.ofReal (p₀ * (1 - p₀)) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (a n) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1)) (T n)) atTop := by
    rw [show liminf (fun n : ℕ => ENNReal.ofReal (a n) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1)) (T n)) atTop =
        ENNReal.ofReal (p₀ * (1 - p₀)) by
      simpa [a, T] using hminimax.liminf_eq]
  have hpoint : ∀ n : ℕ,
      ENNReal.ofReal (a n) *
          approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
            (ContinuousLinearMap.id ℝ (E 1)) (T n) ≤
        ENNReal.ofReal (a n) *
          mechanismWorstCaseRisk closedCategoricalLaw
            (fun q : ClosedCategoricalParameter 1 => q.val)
            (M n) (fun z : E 1 => z) (ContinuousLinearMap.id ℝ (E 1)) (T n) := by
    intro n
    apply mul_le_mul_right
    exact approxDPMinimaxRisk_le_mechanism closedCategoricalLaw Subtype.val
      (M n) (hM n) (fun z : E 1 => z) (hg n)
        (ContinuousLinearMap.id ℝ (E 1)) (T n)
  have hactual_lower : ENNReal.ofReal (p₀ * (1 - p₀)) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (a n) *
        mechanismWorstCaseRisk closedCategoricalLaw
          (fun q : ClosedCategoricalParameter 1 => q.val)
          (M n) (fun z : E 1 => z) (ContinuousLinearMap.id ℝ (E 1)) (T n)) atTop := by
    apply hminimax_lower.trans
    apply liminf_le_liminf (f := atTop) (u := fun n : ℕ =>
      ENNReal.ofReal (a n) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1)) (T n))
      (v := fun n : ℕ => ENNReal.ofReal (a n) *
        mechanismWorstCaseRisk closedCategoricalLaw
          (fun q : ClosedCategoricalParameter 1 => q.val)
          (M n) (fun z : E 1 => z) (ContinuousLinearMap.id ℝ (E 1)) (T n))
      (Filter.Eventually.of_forall hpoint)
      (by isBoundedDefault) (by isBoundedDefault)
  have hactual_upper :
      limsup (fun n : ℕ => ENNReal.ofReal (a n) *
        mechanismWorstCaseRisk closedCategoricalLaw
          (fun q : ClosedCategoricalParameter 1 => q.val)
          (M n) (fun z : E 1 => z) (ContinuousLinearMap.id ℝ (E 1)) (T n)) atTop ≤
      ENNReal.ofReal (p₀ * (1 - p₀)) := by
    have hbound := dpFiniteBudgetBernoulliMeanProjected_normalized_limsup_le_sampling
      p₀ hp₀ R ε δ hRnonneg hphysical hε hδ hγ hε0 hshare hκ hκ1 hscaleLim
    rw [show (fun n : ℕ => ENNReal.ofReal (a n) *
        mechanismWorstCaseRisk closedCategoricalLaw
          (fun q : ClosedCategoricalParameter 1 => q.val)
          (M n) (fun z : E 1 => z) (ContinuousLinearMap.id ℝ (E 1)) (T n)) =
      (fun n : ℕ => ENNReal.ofReal (a n) *
        (⨆ q : {q : ClosedCategoricalParameter 1 // q ∈ T n},
          mechanismRisk (M n) (iidLaw (closedCategoricalLaw q.val) n)
            (fun z => ENNReal.ofReal
              (‖z - ∫ x, bernoulliMeanStatistic.toFun x
                ∂closedCategoricalLaw q.val‖ ^ 2)))) by
      funext n
      rw [hWorstEq, show T n = bernoulliMeanWindow p₀
        (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) by rfl]]
    exact hbound
  have hactual := tendsto_of_le_liminf_of_limsup_le hactual_lower hactual_upper
    (by isBoundedDefault) (by isBoundedDefault)
  apply hactual.congr'
  filter_upwards [] with n
  rw [hWorstEq]

/-- Sampling specialization of `thm:bernoulli-local-efficiency`: a common
slow window yields the minimax value and attainment by the same projected
release under the manuscript budget assumptions. -/
theorem exists_bernoulliDP_sampling_endpoint
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ}
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hscaleLim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ∃ R : ℕ → ℝ≥0,
      Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto
        (fun n => (R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
          ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliMeanWindow p₀
            ((R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop
        (𝓝 (ENNReal.ofReal (p₀ * (1 - p₀)))) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
          ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        (⨆ q : {q : ClosedCategoricalParameter 1 //
            q ∈ bernoulliMeanWindow p₀
              ((R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))},
          mechanismRisk
            (dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
              (by norm_num) n (ε n) (δ n) (hε n) (hδ n))
            (iidLaw (closedCategoricalLaw q.val) n)
            (fun z => ENNReal.ofReal
              (‖z - ∫ x, bernoulliMeanStatistic.toFun x
                ∂closedCategoricalLaw q.val‖ ^ 2)))) atTop
        (𝓝 (ENNReal.ofReal (p₀ * (1 - p₀)))) := by
  have hεδ0 := (dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ0
  have hε0 : Tendsto ε atTop (𝓝 0) := hεδ0.1
  have hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 :=
    dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκbounds : ∀ᶠ n in atTop,
      0 ≤ dpKappa (ε n) (δ n) ∧ dpKappa (ε n) (δ n) ≤ 1 := by
    filter_upwards [hγ] with n hγn
    exact ⟨dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hγn,
      dpKappa_le_one_of_ne_zero (hε n) (hδ n) hγn⟩
  have hκ : 0 ≤ κ := ge_of_tendsto hshare
    (hκbounds.mono (fun n h => h.1))
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare
    (hκbounds.mono (fun n h => h.2))
  obtain ⟨R, hR, hphysical⟩ := exists_dp_commonScale_slowWindow ε δ hτ
  let R' : ℕ → ℝ := fun n => (R n : ℝ)
  have hR' : Tendsto R' atTop atTop := by
    simpa [R'] using hR
  have hRnonneg : ∀ n, 0 ≤ R' n := by
    intro n
    exact NNReal.coe_nonneg _
  have hphysical' : Tendsto
      (fun n => R' n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 0) := by
    simpa [R'] using hphysical
  have hminimax := bernoulliDP_sampling_approxDP_minimax_tendsto
    p₀ hp₀ R' ε δ hRnonneg hR' hphysical' hε hδ hγ hε0 hshare hκ hκ1
      hscaleLim
  have hmechanism := bernoulliDP_sampling_projected_mechanism_tendsto
    p₀ hp₀ R' ε δ hRnonneg hR' hphysical' hε hδ hγ hε0 hshare hκ hκ1
      hscaleLim
  refine ⟨R, hR, hphysical, ?_, ?_⟩
  · simpa [R'] using hminimax
  · simpa [R'] using hmechanism

end FormalDP

namespace FormalDP

/-- The projected mean supplies the actual finite-regime minimax upper bound
under the original budget limits. -/
theorem bernoulliDP_finite_approxDP_minimax_upper
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (R ε δ : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n)
    (hphysical : Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 0))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ l : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (bernoulliMeanWindow p₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop ≤
      ENNReal.ofReal ((l * (p₀ * (1-p₀)) + scalarProfileMoment κ)/(1+l)) := by
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have he0 := ((dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ0).1
  have hk0 : 0 ≤ κ := ge_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hk1 : κ ≤ 1 := le_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  refine le_trans ?_ (dpFiniteBudgetBernoulliMeanProjected_normalized_limsup_le
    p₀ hp₀ R ε δ hR hphysical hε hδ hγ he0 hk hk0 hk1 hl)
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  apply Eventually.of_forall
  intro n
  apply mul_le_mul' le_rfl
  have hm := dpFiniteBudgetProjectedMeanMechanism_isApproxDP
    bernoulliMeanStatistic 0 1 (by norm_num) n (hε n) (hδ n)
  have hb := approxDPMinimaxRisk_le_mechanism closedCategoricalLaw Subtype.val
    _ hm id measurable_id (ContinuousLinearMap.id ℝ (E 1))
    (bernoulliMeanWindow p₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))
  simpa [mechanismWorstCaseRisk, bernoulliMeanStatistic_mean, quadraticLoss] using hb
end FormalDP

namespace FormalDP

/-- The same projected release has the exact finite-regime worst-case risk
on every nonnegative window whose physical radius tends to zero. -/
theorem bernoulliDP_finite_projected_mechanism_tendsto
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (R ε δ : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n)
    (hphysical : Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 0))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ l : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ q : {q : ClosedCategoricalParameter 1 //
        q ∈ bernoulliMeanWindow p₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))},
        mechanismRisk
          (dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
            (by norm_num) n (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, bernoulliMeanStatistic.toFun x
            ∂closedCategoricalLaw q.val‖^2)))) atTop
      (𝓝 (ENNReal.ofReal ((l * (p₀ * (1-p₀)) + scalarProfileMoment κ)/(1+l)))) := by
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have he0 := ((dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ0).1
  have hk0 : 0 ≤ κ := ge_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hk1 : κ ≤ 1 := le_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  let q₀ : ClosedCategoricalParameter 1 := CategoricalParameter.toClosed (bernoulliDPInteriorCenter p₀ hp₀)
  have hcoord : q₀.val 0 = p₀ := bernoulliDPInteriorCenter_coord p₀ hp₀
  have hV : Tendsto (fun n : ℕ => Matrix.trace (statisticCovarianceMatrix
      bernoulliMeanStatistic (closedCategoricalLaw q₀))) atTop (𝓝 (p₀*(1-p₀))) := by
    simp [bernoulliMeanStatistic_trace, hcoord]
  have hmargin : ∀ᶠ n : ℕ in atTop,
      min p₀ (1-p₀) ≤ (∫ x, bernoulliMeanStatistic.toFun x ∂closedCategoricalLaw q₀) 0 - 0 ∧
      min p₀ (1-p₀) ≤ 1 - (∫ x, bernoulliMeanStatistic.toFun x ∂closedCategoricalLaw q₀) 0 := by
    simp only [bernoulliMeanStatistic_mean, hcoord, sub_zero]
    exact Eventually.of_forall (fun _ => ⟨min_le_left _ _, min_le_right _ _⟩)
  have hc := dpFiniteBudgetProjectedMeanMechanism_normalized_squaredRisk_tendsto
    bernoulliMeanStatistic (fun _ => closedCategoricalLaw q₀) hV 0 1 (by norm_num)
    (lt_min hp₀.1 (sub_pos.mpr hp₀.2)) hmargin ε δ hε hδ he0 hk hk0 hk1 hl hτ
  have hcE := ENNReal.tendsto_ofReal hc
  apply tendsto_of_le_liminf_of_limsup_le ?_
    (dpFiniteBudgetBernoulliMeanProjected_normalized_limsup_le
      p₀ hp₀ R ε δ hR hphysical hε hδ hγ he0 hk hk0 hk1 hl)
    (by isBoundedDefault) (by isBoundedDefault)
  rw [← hcE.liminf_eq]
  apply Filter.liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  apply Eventually.of_forall
  intro n
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by unfold dpSigmaSq; positivity))]
  apply mul_le_mul' le_rfl
  exact (ENNReal.ofReal_toReal_le).trans (le_iSup_of_le
      (⟨q₀, by
        change |q₀.val 0 - p₀| ≤ _
        rw [hcoord, sub_self, abs_zero]
        exact mul_nonneg (hR n) (Real.sqrt_nonneg _)⟩ :
        {q : ClosedCategoricalParameter 1 // q ∈ bernoulliMeanWindow p₀
          (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))}) le_rfl)
end FormalDP

namespace FormalDP

lemma scalarE1_eq_of_coord_lower (z : E 1) : scalarE1 (z 0) = z :=
  bernoulliDP_scalarE1_eq_of_coord z

/-- Exact finite normalized-risk comparison used by the lower-bound assembly.
The local parameter is represented by the Bool experiment through the
measurable record equivalence. -/
lemma bernoulli_normalized_finite_risk_le
    (p₀ σ h : ℝ) (hp : p₀ + σ * h ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ≠ 0) (r : ℝ) (hr : |(p₀ + σ * h) - p₀| ≤ r)
    {n : ℕ} (K : EstimatorKernel (Option (Fin 1)) n 1) :
    (∫⁻ z, ENNReal.ofReal (‖z - (fun _ : Fin 1 => h)‖ ^ 2)
      ∂iidOutputLaw ((K.mapRecords boolOptionFinOneEquiv
        boolOptionFinOneEquiv.measurable).postprocess
          (scalarCenteredReadout p₀ σ) (scalarCenteredReadout_measurable p₀ σ))
        (dpBernoulliProbability ⟨p₀ + σ * h, hp⟩)) ≤
      ENNReal.ofReal (σ⁻¹ ^ 2) *
        worstCaseQuadraticRisk closedCategoricalLaw Subtype.val K
          (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliMeanWindow p₀ r) := by
  have hid := scalarCenteredReadout_iidSquaredRisk
    (K.mapRecords boolOptionFinOneEquiv boolOptionFinOneEquiv.measurable)
    (dpBernoulliProbability ⟨p₀ + σ * h, hp⟩) p₀ σ h hσ
  rw [hid]
  have hmap := mechanismRisk_mapRecords_iidLaw_eq_boolOptionFinOneEquiv
    K ⟨p₀ + σ * h, hp⟩
    (quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
      (scalarE1 (p₀ + σ * h)))
    (measurable_quadraticLoss _ _)
  let q : ClosedCategoricalParameter 1 :=
    dpBernoulliClosedParameter ⟨p₀ + σ * h, hp⟩
  have hqmem : q ∈ bernoulliMeanWindow p₀ r := by
    change |q.val 0 - p₀| ≤ r
    simpa [q] using hr
  have hq0 := le_worstCaseQuadraticRisk closedCategoricalLaw Subtype.val K
      (ContinuousLinearMap.id ℝ (E 1)) (bernoulliMeanWindow p₀ r) q hqmem
  have hquad : quadraticRisk K (iidLaw (closedCategoricalLaw q) n)
      (ContinuousLinearMap.id ℝ (E 1)) q.val ≤
      worstCaseQuadraticRisk closedCategoricalLaw Subtype.val K
        (ContinuousLinearMap.id ℝ (E 1)) (bernoulliMeanWindow p₀ r) := by
    simpa [iidQuadraticRisk] using hq0
  have heqparam : scalarE1 (p₀ + σ * h) = q.val := by
    rw [← scalarE1_eq_of_coord_lower q.val]
    simp [q, dpBernoulliClosedParameter_coordinate]
  have heq : quadraticRisk
      (K.mapRecords boolOptionFinOneEquiv boolOptionFinOneEquiv.measurable)
      (iidLaw (dpBernoulliProbability ⟨p₀ + σ * h, hp⟩) n)
      (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (p₀ + σ * h)) =
      quadraticRisk K (iidLaw (closedCategoricalLaw q) n)
      (ContinuousLinearMap.id ℝ (E 1)) q.val := by
    rw [heqparam]
    change mechanismRisk
        (K.mapRecords boolOptionFinOneEquiv boolOptionFinOneEquiv.measurable)
        (iidLaw (dpBernoulliProbability ⟨p₀ + σ * h, hp⟩) n)
        (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) q.val) =
      mechanismRisk K (iidLaw (closedCategoricalLaw q) n)
        (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) q.val)
    have hmap' := hmap
    rw [heqparam] at hmap'
    simpa [q] using hmap'
  rw [heq]
  exact mul_le_mul_left' hquad _

def bernoulliNormalizedOutputLaw
    (M : ∀ n : ℕ, Mechanism Bool (E 1) n)
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (σ h : ℕ → ℝ) (n : ℕ) : ProbabilityMeasure (Fin 1 → ℝ) :=
  ⟨iidOutputLaw
      ((M n).postprocess (scalarCenteredReadout p₀ (σ n))
        (scalarCenteredReadout_measurable p₀ (σ n)))
      (dpBernoulliProbability
        (bernoulliLocalProbabilityTotal p₀ hp₀ σ h n)), by
    infer_instance⟩

/-- The minimax lower-bound core after the actual count-channel argument has
provided one common profile and a refinement of a preselected risk subsequence.
The hypothesis `hactual` is exactly the original-budget output convergence
needed by the Gaussian compactified-risk lemma. -/
theorem bernoulli_finite_profile_lower_for_sequence_core
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (R ε δ : ℕ → ℝ) (hRnonneg : ∀ n, 0 ≤ R n)
    (hR : Tendsto R atTop atTop)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ l : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl0 : 0 ≤ l)
    (K : ∀ n : ℕ,
      {K : EstimatorKernel (Option (Fin 1)) n 1 // IsApproxDP K (ε n) (δ n)})
    (M : ∀ n : ℕ, Mechanism Bool (E 1) n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hMmap : ∀ n, M n =
      (K n).val.mapRecords boolOptionFinOneEquiv boolOptionFinOneEquiv.measurable)
    (v : ℕ → ℕ) (hv : StrictMono v)
    (C : ℝ≥0∞)
    (hrisk : Tendsto
      ((fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (K n).val
          (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliMeanWindow p₀
            (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))) ) ∘ v)
      atTop (𝓝 C))
    (hactual :
      ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ L : ProfileKernel κ ℝ (OnePoint (Fin 1 → ℝ)),
        ∀ (h : ℕ → ℝ) (h_lim : ℝ), Tendsto h atTop (𝓝 h_lim) →
          Tendsto
            (fun n => onePointMap
              (bernoulliNormalizedOutputLaw M p₀ hp₀
                (fun k => Real.sqrt (dpSigmaSq k (ε k) (δ k))) h
                (v (u n))))
            atTop
            (𝓝 (kernelOutputProbabilityMeasure L.kernel
              (⟨gaussianReal (Real.sqrt (1 + l) * h_lim)
                ⟨l * (p₀ * (1 - p₀)), by
                  exact mul_nonneg hl0
                    (mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le))⟩,
                inferInstance⟩ : ProbabilityMeasure ℝ)))) :
    ENNReal.ofReal ((l * (p₀ * (1 - p₀)) + scalarProfileMoment κ) / (1 + l)) ≤ C := by
  obtain ⟨u, hu, L, hL⟩ := hactual
  let σ : ℕ → ℝ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let idx : ℕ → ℕ := fun n => v (u n)
  let pLocal : ℝ → ℕ → Set.Ioo (0 : ℝ) 1 := fun h n =>
    bernoulliLocalProbabilityTotal p₀ hp₀ σ (fun _ => h) n
  let μ : ℝ → ℕ → ProbabilityMeasure (Fin 1 → ℝ) := fun h n =>
    ⟨iidOutputLaw
      ((M (idx n)).postprocess (scalarCenteredReadout p₀ (σ (idx n)))
        (scalarCenteredReadout_measurable p₀ (σ (idx n))))
      (dpBernoulliProbability (pLocal h (idx n))), by infer_instance⟩
  have hidx : StrictMono idx := hv.comp hu
  have hσ0 : Tendsto (σ ∘ idx) atTop (𝓝 0) := by
    have hsq := dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ
    have hsqrt : Tendsto σ atTop (𝓝 0) := by
      simpa [σ, Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
    simpa [Function.comp_def, idx] using hsqrt.comp hidx.tendsto_atTop
  have hRidx : Tendsto (R ∘ idx) atTop atTop := by
    simpa [Function.comp_def, idx] using hR.comp hidx.tendsto_atTop
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε (idx n)) (δ (idx n)) := by
    have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
    exact hidx.tendsto_atTop.eventually hγ
  have hidxpos : ∀ᶠ n in atTop, 0 < idx n :=
    hidx.tendsto_atTop.eventually (eventually_gt_atTop 0)
  have hσpos : ∀ᶠ n in atTop, 0 < σ (idx n) := by
    filter_upwards [hγpos, hidxpos] with n hγ hn
    exact Real.sqrt_pos.2 (dpSigmaSq_pos_of_pos hn (hε (idx n))
      (hδ (idx n)) (ne_of_gt hγ))
  have hσne : ∀ᶠ n in atTop, σ (idx n) ≠ 0 :=
    hσpos.mono (fun _ hs => ne_of_gt hs)
  have hlimrisk : Tendsto
      ((fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (K n).val
          (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliMeanWindow p₀
            (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))) ) ∘ idx)
      atTop (𝓝 C) := by
    simpa [Function.comp_def, idx] using hrisk.comp hu.tendsto_atTop
  have hbound : ∀ h : ℝ, liminf
      (fun n => ∫⁻ z, ENNReal.ofReal (‖z - (fun _ : Fin 1 => h)‖ ^ 2)
        ∂(μ h n : Measure (Fin 1 → ℝ))) atTop ≤ C := by
    intro h
    have hinter : Tendsto (fun n => p₀ + σ (idx n) * h) atTop (𝓝 p₀) := by
      simpa using (hσ0.mul_const h).const_add p₀
    have hevent : ∀ᶠ n in atTop,
        p₀ + σ (idx n) * h ∈ Ioo (0 : ℝ) 1 :=
      hinter.eventually (isOpen_Ioo.mem_nhds hp₀)
    have habs : ∀ᶠ n in atTop, |h| ≤ R (idx n) := by
      have hj := hRidx.eventually (eventually_ge_atTop |h|)
      exact hj.mono (fun n hn => hn)
    have hfin : ∀ᶠ n in atTop,
        (∫⁻ z, ENNReal.ofReal (‖z - (fun _ : Fin 1 => h)‖ ^ 2)
          ∂(μ h n : Measure (Fin 1 → ℝ))) ≤
        ENNReal.ofReal (dpSigmaSq (idx n) (ε (idx n)) (δ (idx n)))⁻¹ *
          worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (K (idx n)).val
            (ContinuousLinearMap.id ℝ (E 1))
            (bernoulliMeanWindow p₀
              (R (idx n) * Real.sqrt (dpSigmaSq (idx n) (ε (idx n)) (δ (idx n))))) := by
      filter_upwards [hevent, habs, hσpos, hσne, hidxpos, hγpos]
        with n hn hhn hs hsne hnidx hγn
      have hp' : p₀ + σ (idx n) * h ∈ Ioo (0 : ℝ) 1 := hn
      have hwindow : |(p₀ + σ (idx n) * h) - p₀| ≤
          R (idx n) * σ (idx n) := by
        rw [show p₀ + σ (idx n) * h - p₀ = σ (idx n) * h by ring,
          abs_mul, abs_of_pos hs]
        calc
          σ (idx n) * |h| ≤ σ (idx n) * R (idx n) :=
            mul_le_mul_of_nonneg_left hhn hs.le
          _ = R (idx n) * σ (idx n) := by ring
      have hbase := bernoulli_normalized_finite_risk_le p₀ (σ (idx n)) h hp'
        hsne (R (idx n) * σ (idx n)) hwindow (K (idx n)).val
      have hpLocal : pLocal h (idx n) = ⟨p₀ + σ (idx n) * h, hp'⟩ := by
        dsimp [pLocal]
        apply Subtype.ext
        rw [bernoulliLocalProbabilityTotal_val]
        simp [σ, hp']
      have hsquare : (σ (idx n)) ^ 2 =
          dpSigmaSq (idx n) (ε (idx n)) (δ (idx n)) := by
        exact Real.sq_sqrt (le_of_lt (dpSigmaSq_pos_of_pos
          hnidx (hε (idx n)) (hδ (idx n))
          (ne_of_gt hγn)))
      have hinv : (σ (idx n))⁻¹ ^ 2 =
          (dpSigmaSq (idx n) (ε (idx n)) (δ (idx n)))⁻¹ := by
        rw [inv_pow, hsquare]
      rw [hinv] at hbase
      simpa [μ, idx, hMmap, hpLocal, σ] using hbase
    exact (Filter.liminf_le_liminf hfin (by isBoundedDefault) (by isBoundedDefault)).trans_eq
      hlimrisk.liminf_eq
  have hμ : ∀ h : ℝ, Tendsto (fun n => onePointMap (μ h n)) atTop
      (𝓝 (kernelOutputProbabilityMeasure L.kernel
        (⟨gaussianReal (Real.sqrt (1 + l) * h)
          ⟨l * (p₀ * (1 - p₀)), by
            exact mul_nonneg hl0
              (mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le))⟩,
          inferInstance⟩ : ProbabilityMeasure ℝ))) := by
    intro h
    have hh := hL (fun _ : ℕ => h) h (tendsto_const_nhds)
    simpa [μ, idx, pLocal, σ, bernoulliNormalizedOutputLaw, iidOutputLaw] using hh
  exact gaussianScaledConstant_le_of_compactified_output hκ0 hκ1
    ⟨l, hl0⟩ ⟨p₀ * (1 - p₀),
      mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le)⟩ L μ C hμ hbound
end FormalDP

namespace FormalDP

private lemma exists_index_above_of_tendsto_nat
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) (N B : ℕ) :
    ∃ n, N < n ∧ B < v n := by
  have hev : ∀ᶠ n in atTop, B + 1 ≤ v n :=
    hv.eventually (eventually_ge_atTop (B + 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  let n := max (N + 1) N₀
  refine ⟨n, ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_max_left _ _)
  · exact lt_of_lt_of_le (Nat.lt_succ_self B) (hN₀ n (Nat.le_max_right _ _))

private noncomputable def choose_index_above
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) (N B : ℕ) : ℕ :=
  (exists_index_above_of_tendsto_nat v hv N B).choose

private lemma choose_index_above_spec
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) (N B : ℕ) :
    N < choose_index_above v hv N B ∧ B < v (choose_index_above v hv N B) := by
  simpa [choose_index_above] using
    (exists_index_above_of_tendsto_nat v hv N B).choose_spec

private noncomputable def strict_index_subsequence
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) : ℕ → ℕ :=
  Nat.rec (choose_index_above v hv 0 0)
    (fun n m => choose_index_above v hv m (v m))

private lemma strict_index_subsequence_succ
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) (n : ℕ) :
    strict_index_subsequence v hv n <
      strict_index_subsequence v hv (n + 1) ∧
    v (strict_index_subsequence v hv n) <
      v (strict_index_subsequence v hv (n + 1)) := by
  cases n with
  | zero =>
      exact choose_index_above_spec v hv
        (choose_index_above v hv 0 0) (v (choose_index_above v hv 0 0))
  | succ n =>
      exact choose_index_above_spec v hv
        (strict_index_subsequence v hv (n + 1))
        (v (strict_index_subsequence v hv (n + 1)))

private lemma exists_strictMono_comp_of_tendsto_atTop_nat
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ StrictMono (v ∘ w) := by
  let w := strict_index_subsequence v hv
  have hw_succ : ∀ n, w n < w (n + 1) := by
    intro n
    exact (strict_index_subsequence_succ v hv n).1
  have hvw_succ : ∀ n, (v ∘ w) n < (v ∘ w) (n + 1) := by
    intro n
    exact (strict_index_subsequence_succ v hv n).2
  exact ⟨w, strictMono_nat_of_lt_succ hw_succ,
    strictMono_nat_of_lt_succ hvw_succ⟩

set_option maxHeartbeats 1200000 in
/-- The preceding core, with the risk-liminf subsequence and the actual
original-budget profile extraction discharged. -/
theorem bernoulli_finite_profile_lower_for_sequence
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (R ε δ : ℕ → ℝ) (hRnonneg : ∀ n, 0 ≤ R n)
    (hR : Tendsto R atTop atTop)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ l : ℝ}
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l))
    (K : ∀ n : ℕ,
      {K : EstimatorKernel (Option (Fin 1)) n 1 // IsApproxDP K (ε n) (δ n)}) :
    ENNReal.ofReal ((l * (p₀ * (1 - p₀)) + scalarProfileMoment κ) / (1 + l)) ≤
      liminf (fun n => ENNReal.ofReal
        ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (K n).val
          (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliMeanWindow p₀
            (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop := by
  let risk : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal
        ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (K n).val
          (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliMeanWindow p₀
            (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))
  obtain ⟨v₀, hvlim₀, hv₀⟩ := exists_seq_tendsto_liminf
    (u := risk) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)
  obtain ⟨w, hw, hvw⟩ := exists_strictMono_comp_of_tendsto_atTop_nat v₀ hv₀
  let v := v₀ ∘ w
  have hv : StrictMono v := by
    simpa [v] using hvw
  have hvlim : Tendsto (risk ∘ v) atTop (𝓝 (liminf risk atTop)) := by
    simpa [v, Function.comp_def, Function.comp_assoc] using
      hvlim₀.comp hw.tendsto_atTop
  have hl0x : 0 ≤ l := dpLambda_tendsto_limit_nonneg ε δ hl
  have hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    apply tendsto_nonneg_of_nat_mul_sq_tendsto_finite
      (fun n => dpGamma (ε n) (δ n))
      (fun n => dpGamma_nonneg (hε n) (hδ n))
    simpa [dpLambda] using hl
  have hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 :=
    dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ0 : 0 ≤ κ := ge_of_tendsto hκ (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hκ (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  let M : ∀ n : ℕ, Mechanism Bool (E 1) n := fun n =>
    (K n).val.mapRecords boolOptionFinOneEquiv boolOptionFinOneEquiv.measurable
  have hM : ∀ n, IsApproxDP (M n) (ε n) (δ n) := by
    intro n
    exact mapRecords_isApproxDP_boolOptionFinOneEquiv
      (K n).val (hε n) (hδ n) (K n).property
  have hMmap : ∀ n, M n =
      (K n).val.mapRecords boolOptionFinOneEquiv boolOptionFinOneEquiv.measurable := by
    intro n
    rfl
  have hactual₀ :=
    exists_dpBernoulli_actual_iid_output_profile_subseq_of_preselected
      (p₀ := (⟨p₀, hp₀⟩ : Set.Ioo (0 : ℝ) 1))
      ε δ hε hδ hτ hκ hl v hv M hM
      (fun n => scalarCenteredReadout p₀
        (Real.sqrt (dpSigmaSq n (ε n) (δ n))))
      (fun n => scalarCenteredReadout_measurable p₀
        (Real.sqrt (dpSigmaSq n (ε n) (δ n))))
  have hactual :
      ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ L : ProfileKernel κ ℝ (OnePoint (Fin 1 → ℝ)),
        ∀ (h : ℕ → ℝ) (h_lim : ℝ), Tendsto h atTop (𝓝 h_lim) →
          Tendsto
            (fun n => onePointMap
              (bernoulliNormalizedOutputLaw M p₀ hp₀
                (fun k => Real.sqrt (dpSigmaSq k (ε k) (δ k))) h
                (v (u n))))
            atTop
            (𝓝 (kernelOutputProbabilityMeasure L.kernel
              (⟨gaussianReal (Real.sqrt (1 + l) * h_lim)
                ⟨l * (p₀ * (1 - p₀)), by
                  exact mul_nonneg hl0x
                    (mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le))⟩,
                inferInstance⟩ : ProbabilityMeasure ℝ))) := by
    obtain ⟨u, hu, L, hL⟩ := hactual₀
    refine ⟨u, hu, L, ?_⟩
    intro h h_lim hh
    simpa [bernoulliNormalizedOutputLaw, iidOutputLaw] using hL h h_lim hh
  apply bernoulli_finite_profile_lower_for_sequence_core
    p₀ hp₀ R ε δ hRnonneg hR hε hδ hγ0 hτ hκ0 hκ1 hl0x K M hM hMmap
    v hv (liminf risk atTop)
  · simpa [risk] using hvlim
  · exact hactual

end FormalDP
namespace FormalDP

/-- Full global-DP minimax lower bound in the finite regime. -/
theorem bernoulliDP_finite_approxDP_minimax_lower
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (R ε δ : ℕ → ℝ)
    (hRnonneg : ∀ n, 0 ≤ R n) (hR : Tendsto R atTop atTop)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ l : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    ENNReal.ofReal ((l * (p₀ * (1-p₀)) + scalarProfileMoment κ)/(1+l)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliMeanWindow p₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop := by
  apply (approxDPMinimax_liminf_iff_sequences closedCategoricalLaw Subtype.val
    ε δ hε hδ (ContinuousLinearMap.id ℝ (E 1))
    (fun n => bernoulliMeanWindow p₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))
    (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹) _).mpr
  intro K
  exact bernoulli_finite_profile_lower_for_sequence p₀ hp₀ R ε δ
    hRnonneg hR hε hδ hτ hk hl K

/-- Exact local minimax value for every admissible expanding window. -/
theorem bernoulliDP_finite_approxDP_minimax_tendsto
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (R ε δ : ℕ → ℝ)
    (hRnonneg : ∀ n, 0 ≤ R n) (hR : Tendsto R atTop atTop)
    (hphysical : Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 0))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ l : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (bernoulliMeanWindow p₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop
      (𝓝 (ENNReal.ofReal ((l * (p₀ * (1-p₀)) + scalarProfileMoment κ)/(1+l)))) := by
  exact tendsto_of_le_liminf_of_limsup_le
    (bernoulliDP_finite_approxDP_minimax_lower p₀ hp₀ R ε δ hRnonneg hR hε hδ hτ hk hl)
    (bernoulliDP_finite_approxDP_minimax_upper p₀ hp₀ R ε δ hRnonneg hphysical
      hε hδ hγ0 hτ hk hl) (by isBoundedDefault) (by isBoundedDefault)


/-- A common slow window gives the exact finite-regime minimax value and
attainment by the same projected mean under the original budgets. -/
theorem exists_bernoulliDP_finite_endpoint
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ l : ℝ}
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hscaleLim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    ∃ R : ℕ → ℝ≥0,
      Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto
        (fun n => (R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
          ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1))
          (bernoulliMeanWindow p₀
            ((R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop
        (𝓝 (ENNReal.ofReal ((l * (p₀ * (1 - p₀)) + scalarProfileMoment κ) / (1+l)))) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
          ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        (⨆ q : {q : ClosedCategoricalParameter 1 //
            q ∈ bernoulliMeanWindow p₀
              ((R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))},
          mechanismRisk
            (dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
              (by norm_num) n (ε n) (δ n) (hε n) (hδ n))
            (iidLaw (closedCategoricalLaw q.val) n)
            (fun z => ENNReal.ofReal
              (‖z - ∫ x, bernoulliMeanStatistic.toFun x
                ∂closedCategoricalLaw q.val‖ ^ 2)))) atTop
        (𝓝 (ENNReal.ofReal ((l * (p₀ * (1 - p₀)) + scalarProfileMoment κ) / (1+l)))) := by
  obtain ⟨R, hR, hphysical⟩ := exists_dp_commonScale_slowWindow ε δ hτ
  refine ⟨R, hR, hphysical, ?_, ?_⟩
  · exact bernoulliDP_finite_approxDP_minimax_tendsto p₀ hp₀
      (fun n => (R n : ℝ)) ε δ (fun n => (R n).coe_nonneg) hR hphysical
      hε hδ hγ0 hτ hshare hscaleLim
  · exact bernoulliDP_finite_projected_mechanism_tendsto p₀ hp₀
      (fun n => (R n : ℝ)) ε δ (fun n => (R n).coe_nonneg) hphysical
      hε hδ hγ0 hτ hshare hscaleLim


private theorem bernoulliDP_power_risk_rescale (ε δ : ℕ → ℝ) (risk : ℕ → ℝ≥0∞)
    {a C v : ℝ} (ha : 1/2 < a) (hC : 0 < C)
    (hγ : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n)/(n : ℝ)^(-a)) atTop (𝓝 C))
    (hσ : ∀ᶠ n in atTop, 0 < dpSigmaSq n (ε n) (δ n))
    (hr : Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹)*risk n)
      atTop (𝓝 (ENNReal.ofReal v))) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^(2-2*a))*risk n)
      atTop (𝓝 (ENNReal.ofReal (v/C^2))) := by
  have hs := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (dpPowerScale_sigmaSq_privacy ε δ ha hC hγ)
  have hp := ENNReal.Tendsto.mul hs (Or.inr ENNReal.ofReal_ne_top) hr (Or.inr ENNReal.ofReal_ne_top)
  have hc : ENNReal.ofReal (1/C^2)*ENNReal.ofReal v = ENNReal.ofReal (v/C^2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hc] at hp
  apply hp.congr'
  filter_upwards [hσ] with n hn
  dsimp only [Function.comp_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hn.le)]
  rw [mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]

/-- The original Bernoulli window, projected mean and complete minimax risk,
with an explicit power normalization and one common sufficiently slow radius. -/
def BernoulliDPPowerEfficiency (p₀ a : ℝ) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) (C : ℝ) : Prop :=
  ∃ R : ℕ → ℝ≥0,
    Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
    Tendsto (fun n => (R n : ℝ)*Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
    (∀ n, IsApproxDP (dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
      (by norm_num) n (ε n) (δ n) (hε n) (hδ n)) (ε n) (δ n)) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^(2-2*a)) *
      approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (bernoulliMeanWindow p₀ ((R n : ℝ)*Real.sqrt (dpSigmaSq n (ε n) (δ n)))))
      atTop (𝓝 (ENNReal.ofReal C)) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^(2-2*a)) *
      (⨆ q : {q : ClosedCategoricalParameter 1 // q ∈ bernoulliMeanWindow p₀
          ((R n : ℝ)*Real.sqrt (dpSigmaSq n (ε n) (δ n)))},
        mechanismRisk (dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
          (by norm_num) n (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, bernoulliMeanStatistic.toFun x ∂closedCategoricalLaw q.val‖^2))))
      atTop (𝓝 (ENNReal.ofReal C))

/-- A power-asymptotic budget scale yields the exact original Bernoulli minimax
constant and the same projected-mean risk on a common local window. -/
theorem bernoulliDP_power_efficiency (p₀ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    {a C κ : ℝ} (ha : 1/2 < a) (ha1 : a < 1) (hC : 0 < C)
    (hγ : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n)/(n : ℝ)^(-a)) atTop (𝓝 C))
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    BernoulliDPPowerEfficiency p₀ a ε δ hε hδ (scalarProfileMoment κ/C^2) := by
  have hg0 := dpPowerScale_gamma_zero ε δ (show 0 < a by linarith) hγ
  have ht := dpPowerScale_tau_atTop ε δ ha1 hC hγ
  have hl := dpPowerScale_lambda_zero ε δ ha hγ
  obtain ⟨R, hR, hphysical, hmin, hmean⟩ := exists_bernoulliDP_finite_endpoint p₀ hp₀ ε δ hε hδ hg0 ht hκ hl
  simp only [zero_mul, zero_add, add_zero, div_one] at hmin hmean
  have hσ : ∀ᶠ n in atTop, 0 < dpSigmaSq n (ε n) (δ n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ ht] with n hn hgn
    exact dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hgn.ne'
  exact ⟨R, hR, hphysical, (fun n => dpFiniteBudgetProjectedMeanMechanism_isApproxDP _ _ _ _ n (hε n) (hδ n)),
    bernoulliDP_power_risk_rescale ε δ _ ha hC hγ hσ hmin,
    bernoulliDP_power_risk_rescale ε δ _ ha hC hγ hσ hmean⟩

/-- DP introduction: matched power budgets attain v_{c/(c+d)}/(c+d)^2 after
normalization by n^(2-2a). Both zero-coefficient share endpoints are included. -/
theorem bernoulliDP_matchedPower_efficiency (p₀ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    {a c d : ℝ} (ha : 1/2 < a) (ha1 : a < 1) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c+d) :
    BernoulliDPPowerEfficiency p₀ a
      (fun n : ℕ => c*(n : ℝ)^(-a)) (fun n : ℕ => d*(n : ℝ)^(-a))
      (fun n => mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (fun n => mul_nonneg hd (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (scalarProfileMoment (c/(c+d))/(c+d)^2) := by
  obtain ⟨_, hg, hk, _, _⟩ := dpPowerBudget_limits (show 0 < a by linarith) hc hd hcd
  exact bernoulliDP_power_efficiency p₀ hp₀ _ _ _ _ ha ha1 hcd hg hk

/-- DP introduction: delta=o(1/n) gives constant 2/c^2 for power epsilon,
with the original approximate-DP budgets and the same projected mean. -/
theorem bernoulliDP_smallDeltaPower_efficiency (p₀ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) {a c : ℝ}
    (ha : 1/2 < a) (ha1 : a < 1) (hc : 0 < c)
    (hd : δ =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹)) :
    BernoulliDPPowerEfficiency p₀ a (fun n : ℕ => c*(n : ℝ)^(-a)) δ
      (fun n => mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hδ (2/c^2) := by
  obtain ⟨_, hg, _, hk⟩ := dpSmallDelta_powerBudget_limits δ (show 0 < a by linarith) ha1 hc hδ
    ((dpSmallDelta_iff_natDelta_zero δ).mp hd)
  simpa only [scalarProfileMoment_one] using bernoulliDP_power_efficiency p₀ hp₀ _ _ _ hδ ha ha1 hc hg hk

end FormalDP
