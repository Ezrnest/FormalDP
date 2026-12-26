import FormalDP.PrivateStatistics.ApproximateDPTV
import FormalDP.Statistics.Decision.QuadraticRisk
import FormalDP.Statistics.Decision.Minimax
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Finite-sample TV-modulus bounds for private estimation of metric-valued targets. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FormalDP

variable {T : Type*} [MetricSpace T]

/-- Squared metric loss, valued in the extended nonnegative reals. -/
def metricSquaredLoss (a z : T) : ℝ≥0∞ := ENNReal.ofReal (dist z a ^ 2)

theorem measurable_metricSquaredLoss [MeasurableSpace T] [BorelSpace T] (a : T) :
    Measurable (metricSquaredLoss a) :=
  ((continuous_id.dist continuous_const).pow 2).measurable.ennreal_ofReal

/-- The sum of the two squared risks controls the risk of the nearest-target test. -/
theorem metricSquaredLoss_pair_lower_of_probabilityTV_le [MeasurableSpace T] [BorelSpace T]
    (P Q : Measure T) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a b : T) {u : ℝ≥0∞} (hTV : probabilityTV P Q ≤ u) :
    ENNReal.ofReal (dist a b ^ 2 / 4) * (1 - u) ≤
      (∫⁻ z, metricSquaredLoss a z ∂P) + ∫⁻ z, metricSquaredLoss b z ∂Q := by
  let A := {z | dist z a ≤ dist z b}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_id.dist continuous_const).measurable
      (continuous_id.dist continuous_const).measurable
  let c := ENNReal.ofReal (dist a b ^ 2 / 4)
  have ha : ∀ z ∈ Aᶜ, c ≤ metricSquaredLoss a z := by
    intro z hz
    have hz' : dist z b < dist z a := lt_of_not_ge hz
    have htri := dist_triangle_left a b z
    have hhalf : dist a b / 2 ≤ dist z a := by linarith
    apply ENNReal.ofReal_le_ofReal
    calc
      dist a b ^ 2 / 4 = (dist a b / 2) ^ 2 := by ring
      _ ≤ dist z a ^ 2 := by gcongr
  have hb : ∀ z ∈ A, c ≤ metricSquaredLoss b z := by
    intro z hz
    change dist z a ≤ dist z b at hz
    have htri := dist_triangle_left a b z
    have hhalf : dist a b / 2 ≤ dist z b := by linarith
    apply ENNReal.ofReal_le_ofReal
    calc
      dist a b ^ 2 / 4 = (dist a b / 2) ^ 2 := by ring
      _ ≤ dist z b ^ 2 := by gcongr
  have htest : 1 - u ≤ P Aᶜ + Q A := by
    apply tsub_le_iff_right.mpr
    have hle := (probabilityTV_event_oneSided_le P Q A hA).trans (add_le_add_right hTV (Q A))
    calc
      1 = P A + P Aᶜ := by rw [measure_add_measure_compl hA, measure_univ]
      _ ≤ P Aᶜ + Q A + u := by
        simpa only [add_comm, add_left_comm, add_assoc] using add_le_add_right hle (P Aᶜ)
  have ha' := (mul_le_mul_right (measure_mono (show Aᶜ ⊆ {z | c ≤ metricSquaredLoss a z} from fun z hz => ha z hz)) c).trans
    (mul_meas_ge_le_lintegral (μ := P) (measurable_metricSquaredLoss a) c)
  have hb' := (mul_le_mul_right (measure_mono (show A ⊆ {z | c ≤ metricSquaredLoss b z} from fun z hz => hb z hz)) c).trans
    (mul_meas_ge_le_lintegral (μ := Q) (measurable_metricSquaredLoss b) c)
  calc
    c * (1 - u) ≤ c * (P Aᶜ + Q A) := mul_le_mul_right htest c
    _ ≤ _ := by rw [mul_add]; exact add_le_add ha' hb'

variable {X Θ : Type*} [MeasurableSpace X]

/-- The TV modulus ranges over every eligible pair, also for unbounded targets. -/
def functionalTVModulus (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (target : Θ → T) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ s : Θ, ⨆ t : Θ, ⨆ (_ : probabilityTV (P s) (P t) ≤ r), edist (target s) (target t)

/-- The radius for the functional TV modulus. The extended reciprocal
is infinite at zero budget, so the full TV radius is used there. -/
def functionalTVRadius (n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  min 1 (8 * (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp ε - 1 + δ))⁻¹

theorem functionalTVRadius_zero_budget (n : ℕ) : functionalTVRadius n 0 0 = 1 := by
  simp [functionalTVRadius]

variable [MeasurableSpace T] [BorelSpace T]

/-- All private metric-valued releases are eligible, with globally quantified
replace-one privacy. An arbitrary measurable readout can be postprocessed into such a release. -/
def approxDPMetricMinimaxRisk (P : Θ → Measure X) (target : Θ → T)
    (n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  Minimax.value (fun (M : {M : Mechanism X T n // IsApproxDP M ε δ}) θ =>
    mechanismRisk M.val (iidLaw (P θ) n) (metricSquaredLoss (target θ)))

/-- The metric-valued minimax risk also bounds the risk of any private release
with an arbitrary output space followed by a measurable readout. -/
theorem approxDPMetricMinimaxRisk_le_readout {Y : Type*} [MeasurableSpace Y]
    (P : Θ → Measure X) (target : Θ → T) {n : ℕ} {ε δ : ℝ}
    (M : Mechanism X Y n) (hM : IsApproxDP M ε δ) (a : Y → T) (ha : Measurable a) :
    approxDPMetricMinimaxRisk P target n ε δ ≤
      ⨆ θ, mechanismRisk M (iidLaw (P θ) n) (metricSquaredLoss (target θ) ∘ a) := by
  unfold approxDPMetricMinimaxRisk
  refine (Minimax.value_le _ ⟨M.postprocess a ha, hM.postprocess M a ha⟩).trans ?_
  apply iSup_mono
  intro θ
  exact le_of_eq (mechanismRisk_postprocess M a ha (iidLaw (P θ) n) _
    (measurable_metricSquaredLoss _))

/-- Squared metric risk is bounded
below by `3/32` of the squared TV modulus, without assuming a maximizing pair. -/
theorem approxDPMetricMinimaxRisk_ge_tvModulus (P : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (P θ)] (target : Θ → T) {n : ℕ} (_hn : 1 ≤ n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (_hδlt : δ < 1) :
    (3 / 32 : ℝ≥0∞) * (functionalTVModulus P target (functionalTVRadius n ε δ)) ^ 2 ≤
      approxDPMetricMinimaxRisk P target n ε δ := by
  rw [approxDPMetricMinimaxRisk, Minimax.le_value_iff]
  intro M
  simp only [functionalTVModulus, ENNReal.iSup_pow_of_ne_zero (by decide : 2 ≠ 0),
    ENNReal.mul_iSup]
  refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
  let b := (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp ε - 1 + δ)
  have hradius : functionalTVRadius n ε δ ≤ (8 * b)⁻¹ := by
    unfold functionalTVRadius b
    rw [← mul_assoc]
    exact min_le_right _ _
  have hr := hst.trans hradius
  have hsmall : b * probabilityTV (P s) (P t) ≤ 1 / 8 := by
    apply (ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inl (by norm_num))).2
    simpa only [mul_comm, mul_left_comm, mul_assoc] using ENNReal.le_inv_iff_mul_le.mp hr
  have hOut : probabilityTV (iidOutputLaw M.val (P s)) (iidOutputLaw M.val (P t)) ≤ 1 / 8 :=
    (probabilityTV_iidLaw_bind_approxDP_le (P s) (P t) M.val M.property hε hδ).trans hsmall
  have hpair := metricSquaredLoss_pair_lower_of_probabilityTV_le
    (iidOutputLaw M.val (P s)) (iidOutputLaw M.val (P t)) (target s) (target t) hOut
  rw [← mechanismRisk_iidOutputLaw _ _ _ (measurable_metricSquaredLoss _),
    ← mechanismRisk_iidOutputLaw _ _ _ (measurable_metricSquaredLoss _)] at hpair
  let R := ⨆ θ, mechanismRisk M.val (iidLaw (P θ) n) (metricSquaredLoss (target θ))
  have hR (θ : Θ) : mechanismRisk M.val (iidLaw (P θ) n) (metricSquaredLoss (target θ)) ≤ R :=
    le_iSup (fun p => mechanismRisk M.val (iidLaw (P p) n) (metricSquaredLoss (target p))) θ
  have htwo : ENNReal.ofReal (dist (target s) (target t) ^ 2 / 4) * (1 - 1 / 8) ≤ 2 * R :=
    hpair.trans (by rw [two_mul]; exact add_le_add (hR s) (hR t))
  have hnum : (2 * (3 / 32) : ℝ≥0∞) ≤ (1 / 4) * (1 - 1 / 8) := by
    have h : (1 / 8 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    have hnn : (2 * (3 / 32) : ℝ≥0) ≤ (1 / 4) * (1 - 1 / 8) := by
      rw [← NNReal.coe_le_coe]
      push_cast [NNReal.coe_sub h]
      norm_num
    simpa only [ENNReal.coe_mul, ENNReal.coe_sub,
      ENNReal.coe_div (by norm_num : (32 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0),
      ENNReal.coe_one, ENNReal.coe_ofNat] using ENNReal.coe_le_coe.mpr hnn
  have hconstant : 2 * ((3 / 32 : ℝ≥0∞) * edist (target s) (target t) ^ 2) ≤
      ENNReal.ofReal (dist (target s) (target t) ^ 2 / 4) * (1 - 1 / 8) := by
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
    have he : ENNReal.ofReal (dist (target s) (target t) ^ 2 / 4) =
        ENNReal.ofReal (dist (target s) (target t) ^ 2) * (1 / 4 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (4 : ℝ)), div_eq_mul_inv, one_div]
      norm_num
    rw [he]
    let D := ENNReal.ofReal (dist (target s) (target t) ^ 2)
    calc
      2 * ((3 / 32) * D) = (2 * (3 / 32)) * D := (mul_assoc _ _ _).symm
      _ ≤ ((1 / 4) * (1 - 1 / 8)) * D := by
        simpa only [mul_comm D] using mul_le_mul_right hnum D
      _ = D * (1 / 4) * (1 - 1 / 8) := by ac_rfl
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp (hconstant.trans htwo)

end FormalDP
end
