import FormalDP.LinearAlgebra.Factorization
import FormalDP.Statistics.Decision.Risk
import FormalDP.Analysis.Asymptotics
import FormalDP.Probability.OnePointLaws
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Quadratic loss on compactified actions

The finite-action squared loss extends to infinity at the cemetery point.
Continuous capped losses retain its full extended risk under weak limits.
This is the risk-closure step in the DP finite-window experiment argument.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace FormalDP

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared error at finite actions and infinite error at the cemetery. -/
def onePointSquaredLoss (target : E) (z : OnePoint E) : ℝ≥0∞ :=
  z.elim ⊤ (fun x => ENNReal.ofReal (‖x - target‖ ^ 2))

/-- The continuous cap takes the cap value at the cemetery. -/
def onePointSquaredLossCap (target : E) (R : ℝ) (z : OnePoint E) : ℝ :=
  z.elim R (fun x => min (‖x - target‖ ^ 2) R)

@[simp] theorem onePointSquaredLoss_coe (target x : E) :
    onePointSquaredLoss target (x : OnePoint E) = ENNReal.ofReal (‖x - target‖ ^ 2) := rfl

@[simp] theorem onePointSquaredLoss_infty (target : E) :
    onePointSquaredLoss target OnePoint.infty = ⊤ := rfl

@[simp] theorem onePointSquaredLossCap_coe (target x : E) (R : ℝ) :
    onePointSquaredLossCap target R (x : OnePoint E) = min (‖x - target‖ ^ 2) R := rfl

@[simp] theorem onePointSquaredLossCap_infty (target : E) (R : ℝ) :
    onePointSquaredLossCap target R OnePoint.infty = R := rfl

theorem continuous_onePointSquaredLossCap [ProperSpace E] (target : E) (R : ℝ) :
    Continuous (onePointSquaredLossCap target R) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  induction z using OnePoint.rec with
  | infty =>
    apply OnePoint.continuousAt_infty.mpr
    intro s hs
    refine ⟨closedBall target (|R| + 1), isClosed_closedBall, isCompact_closedBall _ _, ?_⟩
    intro x hx
    have hdist : |R| + 1 < ‖x - target‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hsq : R ≤ ‖x - target‖ ^ 2 := by
      have ha := le_abs_self R
      nlinarith [norm_nonneg (x - target), abs_nonneg R]
    simpa [Function.comp_def, onePointSquaredLossCap, min_eq_right hsq] using mem_of_mem_nhds hs
  | coe x =>
    apply OnePoint.continuousAt_coe.mpr
    change ContinuousAt (fun x : E => min (‖x - target‖ ^ 2) R) x
    fun_prop

theorem onePointSquaredLossCap_nonneg (target : E) {R : ℝ} (hR : 0 ≤ R)
    (z : OnePoint E) : 0 ≤ onePointSquaredLossCap target R z := by
  induction z using OnePoint.rec with
  | infty => exact hR
  | coe x => exact le_min (sq_nonneg _) hR

theorem onePointSquaredLossCap_le (target : E) (R : ℝ) (z : OnePoint E) :
    ENNReal.ofReal (onePointSquaredLossCap target R z) ≤ onePointSquaredLoss target z := by
  induction z using OnePoint.rec with
  | infty => exact le_top
  | coe x => exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

theorem onePointSquaredLoss_eq_iSup_cap (target : E) (z : OnePoint E) :
    onePointSquaredLoss target z =
      ⨆ n : ℕ, ENNReal.ofReal (onePointSquaredLossCap target n z) := by
  induction z using OnePoint.rec with
  | infty => simp [onePointSquaredLoss, onePointSquaredLossCap, ENNReal.iSup_natCast]
  | coe x =>
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_ge (‖x - target‖ ^ 2)
      exact le_iSup_of_le n (by simp [onePointSquaredLossCap_coe, min_eq_left hn])
    · exact iSup_le (fun n => onePointSquaredLossCap_le target n x)

/-- The extended loss at the cemetery is genuinely lower semicontinuous. -/
theorem lowerSemicontinuous_onePointSquaredLoss
    [ProperSpace E] (target : E) :
    LowerSemicontinuous (onePointSquaredLoss target) := by
  change LowerSemicontinuous (fun z => onePointSquaredLoss target z)
  simp_rw [onePointSquaredLoss_eq_iSup_cap]
  apply lowerSemicontinuous_iSup
  intro n
  exact (ENNReal.continuous_ofReal.comp
    (continuous_onePointSquaredLossCap target n)).lowerSemicontinuous

variable [ProperSpace E]

theorem measurable_onePointSquaredLoss (target : E) :
    Measurable (onePointSquaredLoss target) := by
  change Measurable (fun z => onePointSquaredLoss target z)
  simp_rw [onePointSquaredLoss_eq_iSup_cap]
  exact Measurable.iSup fun n => ENNReal.measurable_ofReal.comp
    (continuous_onePointSquaredLossCap target n).measurable

/-- Compactification preserves the complete extended finite-action risk. -/
theorem onePointMap_squaredLoss
    [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure E) (target : E) :
    (∫⁻ z, onePointSquaredLoss target z ∂(onePointMap P : Measure (OnePoint E))) =
      ∫⁻ x, ENNReal.ofReal (‖x - target‖ ^ 2) ∂(P : Measure E) := by
  change (∫⁻ z, onePointSquaredLoss target z
    ∂((P : Measure E).map ((↑) : E → OnePoint E))) = _
  rw [lintegral_map (measurable_onePointSquaredLoss target)
    OnePoint.continuous_coe.measurable]
  rfl

/-- Portmanteau for the coercive loss, including an infinite cemetery penalty.
No moment convergence or uniform integrability is assumed. -/
theorem onePointSquaredLoss_le_liminf
    (P : ℕ → ProbabilityMeasure (OnePoint E)) (Q : ProbabilityMeasure (OnePoint E))
    (hP : Tendsto P atTop (𝓝 Q)) (target : E) :
    (∫⁻ z, onePointSquaredLoss target z ∂(Q : Measure (OnePoint E))) ≤
      liminf (fun n => ∫⁻ z, onePointSquaredLoss target z
        ∂(P n : Measure (OnePoint E))) atTop := by
  have hm (n : ℕ) : Measurable
      (fun z => ENNReal.ofReal (onePointSquaredLossCap target n z)) :=
    ENNReal.measurable_ofReal.comp (continuous_onePointSquaredLossCap target n).measurable
  have hmono : Monotone
      (fun n : ℕ => fun z => ENNReal.ofReal (onePointSquaredLossCap target n z)) := by
    intro n m hnm z
    induction z using OnePoint.rec with
    | infty => simpa using ENNReal.ofReal_le_ofReal (show (n : ℝ) ≤ m by exact_mod_cast hnm)
    | coe x => exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hnm))
  conv_lhs => arg 2; ext z; rw [onePointSquaredLoss_eq_iSup_cap]
  rw [lintegral_iSup hm hmono]
  apply iSup_le
  intro k
  let F : OnePoint E →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => ⟨onePointSquaredLossCap target k z,
      onePointSquaredLossCap_nonneg target (Nat.cast_nonneg k) z⟩,
      (continuous_onePointSquaredLossCap target k).subtype_mk _⟩
  have hcap := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hP F
  have heq (z : OnePoint E) : (F z : ℝ≥0∞) =
      ENNReal.ofReal (onePointSquaredLossCap target k z) := by
    exact ENNReal.ofReal_coe_nnreal.symm
  simp_rw [heq] at hcap
  rw [← hcap.liminf_eq]
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  exact Eventually.of_forall fun n => lintegral_mono (onePointSquaredLossCap_le target k)

/-- A finite extended risk rules out escaped mass at infinity. -/
theorem onePointSquaredLoss_cemetery_eq_zero
    (Q : Measure (OnePoint E)) (target : E)
    (hQ : (∫⁻ z, onePointSquaredLoss target z ∂Q) ≠ ⊤) :
    Q {OnePoint.infty} = 0 := by
  have h := measure_eq_top_of_lintegral_ne_top
    (measurable_onePointSquaredLoss target).aemeasurable hQ
  have heq : {z : OnePoint E | onePointSquaredLoss target z = ⊤} =
      {OnePoint.infty} := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp
    | coe x => simp
  rwa [heq] at h

/-- A common Borel readout restores finite actions and sends infinity to a fixed point. -/
def onePointRestore (fallback : E) (z : OnePoint E) : E := z.elim fallback id

omit [NormedAddCommGroup E] [ProperSpace E] in
@[simp] theorem onePointRestore_coe (fallback x : E) :
    onePointRestore fallback (x : OnePoint E) = x := rfl

omit [NormedAddCommGroup E] [ProperSpace E] in
@[simp] theorem onePointRestore_infty (fallback : E) :
    onePointRestore fallback OnePoint.infty = fallback := rfl

omit [ProperSpace E] in
theorem measurable_onePointRestore [MeasurableSpace E] [BorelSpace E] (fallback : E) :
    Measurable (onePointRestore fallback) := by
  apply measurable_of_continuousOn_compl_singleton (OnePoint.infty : OnePoint E)
  intro z hz
  induction z using OnePoint.rec with
  | infty => simp at hz
  | coe x =>
    apply ContinuousAt.continuousWithinAt
    apply OnePoint.continuousAt_coe.mpr
    exact continuousAt_id

/-- The same restoration map preserves risk whenever the compactified risk is finite. -/
theorem onePointRestore_squaredRisk_eq
    [MeasurableSpace E] [BorelSpace E]
    (Q : Measure (OnePoint E)) (target fallback : E)
    (hQ : (∫⁻ z, onePointSquaredLoss target z ∂Q) ≠ ⊤) :
    (∫⁻ x, ENNReal.ofReal (‖x - target‖ ^ 2) ∂Q.map (onePointRestore fallback)) =
      ∫⁻ z, onePointSquaredLoss target z ∂Q := by
  rw [lintegral_map (by fun_prop) (measurable_onePointRestore fallback)]
  apply lintegral_congr_ae
  have hzero := onePointSquaredLoss_cemetery_eq_zero Q target hQ
  have hae : ∀ᵐ z ∂Q, z ≠ OnePoint.infty := by
    simpa only [ae_iff, not_not, setOf_eq_eq_singleton] using hzero
  filter_upwards [hae] with z hz
  induction z using OnePoint.rec with
  | infty => exact (hz rfl).elim
  | coe x => rfl

/-- A weak limit of compactified finite-action laws retains the original
squared-risk lower bound, with no moment assumption on the sequence. -/
theorem onePointMap_squaredLoss_le_liminf
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure (OnePoint E))
    (hP : Tendsto (fun n => onePointMap (P n)) atTop (𝓝 Q)) (target : E) :
    (∫⁻ z, onePointSquaredLoss target z ∂(Q : Measure (OnePoint E))) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖x - target‖ ^ 2)
        ∂(P n : Measure E)) atTop := by
  simpa only [onePointMap_squaredLoss] using
    onePointSquaredLoss_le_liminf (fun n => onePointMap (P n)) Q hP target

/-- The common restoration of a finite-risk compactified limit gives the
same risk and hence a lower bound for the original sequence's liminf. -/
theorem onePointRestore_squaredRisk_le_liminf
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure (OnePoint E))
    (hP : Tendsto (fun n => onePointMap (P n)) atTop (𝓝 Q))
    (target fallback : E)
    (hfinite : liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖x - target‖ ^ 2)
      ∂(P n : Measure E)) atTop ≠ ⊤) :
    (Q : Measure (OnePoint E)) {OnePoint.infty} = 0 ∧
      (∫⁻ x, ENNReal.ofReal (‖x - target‖ ^ 2)
        ∂(Q : Measure (OnePoint E)).map (onePointRestore fallback)) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖x - target‖ ^ 2)
        ∂(P n : Measure E)) atTop := by
  have hle := onePointMap_squaredLoss_le_liminf P Q hP target
  have hQ := ne_top_of_le_ne_top hfinite hle
  refine ⟨onePointSquaredLoss_cemetery_eq_zero Q target hQ, ?_⟩
  rw [onePointRestore_squaredRisk_eq Q target fallback hQ]
  exact hle

omit [ProperSpace E] in
/-- Restoring infinity to one fixed finite action never increases extended
squared risk. This applies simultaneously to all target points, including
those whose compactified risk is infinite. -/
theorem onePointRestore_squaredRisk_le
    [MeasurableSpace E] [BorelSpace E]
    (Q : Measure (OnePoint E)) (target fallback : E) :
    (∫⁻ x, ENNReal.ofReal (‖x - target‖ ^ 2) ∂Q.map (onePointRestore fallback)) ≤
      ∫⁻ z, onePointSquaredLoss target z ∂Q := by
  rw [lintegral_map (by fun_prop) (measurable_onePointRestore fallback)]
  apply lintegral_mono
  intro z
  induction z using OnePoint.rec with
  | infty => exact le_top
  | coe x => exact le_rfl

/-- The fixed Borel restoration yields a real-action risk lower bound without
requiring finite liminf in advance. -/
theorem onePointRestore_squaredRisk_le_liminf_of_weak_tendsto
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure (OnePoint E))
    (hP : Tendsto (fun n => onePointMap (P n)) atTop (𝓝 Q))
    (target fallback : E) :
    (∫⁻ x, ENNReal.ofReal (‖x - target‖ ^ 2)
      ∂(Q : Measure (OnePoint E)).map (onePointRestore fallback)) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖x - target‖ ^ 2)
        ∂(P n : Measure E)) atTop :=
  (onePointRestore_squaredRisk_le Q target fallback).trans
    (onePointMap_squaredLoss_le_liminf P Q hP target)

omit [ProperSpace E] in
/-- Manuscript `lem:profile-decompactification`: a compactified weak limit
with no mass at infinity is also the weak limit on the original action space.
The same Borel restoration may be used for all inputs of an ambient kernel. -/
theorem onePointRestore_tendsto_of_cemetery_eq_zero
    [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed (OnePoint E)]
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure (OnePoint E))
    (hP : Tendsto (fun n => onePointMap (P n)) atTop (𝓝 Q))
    (fallback : E) (hzero : (Q : Measure (OnePoint E)) {OnePoint.infty} = 0) :
    Tendsto P atTop (𝓝 (Q.map (measurable_onePointRestore fallback).aemeasurable)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  have hGc : IsOpen (((↑) : E → OnePoint E) '' G) := OnePoint.isOpen_image_coe.mpr hG
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP hGc
  have hfin : ∀ᵐ z ∂(Q : Measure (OnePoint E)), z ≠ OnePoint.infty := by
    simpa only [ae_iff, not_not, setOf_eq_eq_singleton] using hzero
  have heq : (onePointRestore fallback ⁻¹' G) =ᵐ[(Q : Measure (OnePoint E))]
      (((↑) : E → OnePoint E) '' G) := by
    filter_upwards [hfin] with z hz
    induction z using OnePoint.rec with
    | infty => exact (hz rfl).elim
    | coe x =>
      apply propext
      change x ∈ G ↔ ∃ y, y ∈ G ∧ (y : OnePoint E) = (x : OnePoint E)
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, he⟩
        exact (OnePoint.coe_injective he) ▸ hy
  have hmap : ((Q.map (measurable_onePointRestore fallback).aemeasurable :
      ProbabilityMeasure E) : Measure E) G =
      (Q : Measure (OnePoint E)) (((↑) : E → OnePoint E) '' G) := by
    rw [ProbabilityMeasure.map_apply' _ _ hG.measurableSet]
    exact measure_congr heq
  rw [hmap]
  convert hlim using 1
  congr 1
  funext n
  rw [onePointMap_apply _ _ hGc.measurableSet]
  simp [Set.preimage_image_eq _ OnePoint.coe_injective]

end FormalDP

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace FormalDP

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Finite-action extended squared risk, written separately to expose the moving target. -/
def movingSquaredRisk (P : ProbabilityMeasure E) (target : E) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖z - target‖ ^ 2) ∂(P : Measure E)

theorem measurable_movingSquaredLoss (target : E) :
    Measurable (fun z : E => ENNReal.ofReal (‖z - target‖ ^ 2)) := by
  fun_prop

/-- The square-root risk comparison in DP supplement S2, with infinite risks retained. -/
theorem movingSquaredRisk_sqrt_target_perturbation
    (P : ProbabilityMeasure E) (s t : E) :
    movingSquaredRisk P t ^ (1 / 2 : ℝ) ≤
      movingSquaredRisk P s ^ (1 / 2 : ℝ) + ENNReal.ofReal ‖s - t‖ := by
  let f : E → ℝ≥0∞ := fun z => ENNReal.ofReal ‖z - s‖
  let g : E → ℝ≥0∞ := fun _ => ENNReal.ofReal ‖s - t‖
  have hf : AEMeasurable f (P : Measure E) := by fun_prop
  have hg : AEMeasurable g (P : Measure E) := by fun_prop
  have hpoint (z : E) : ENNReal.ofReal ‖z - t‖ ≤ f z + g z := by
    change ENNReal.ofReal ‖z - t‖ ≤ ENNReal.ofReal ‖z - s‖ + ENNReal.ofReal ‖s - t‖
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      ‖z - t‖ = ‖(z - s) + (s - t)‖ := by congr 1; abel
      _ ≤ ‖z - s‖ + ‖s - t‖ := norm_add_le _ _
  have hle : movingSquaredRisk P t ≤ ∫⁻ z, (f + g) z ^ (2 : ℝ) ∂(P : Measure E) := by
    apply lintegral_mono
    intro z
    simpa only [Pi.add_apply, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)] using
      ENNReal.rpow_le_rpow (hpoint z) (by norm_num : (0 : ℝ) ≤ 2)
  have hM := ENNReal.lintegral_Lp_add_le hf hg (by norm_num : (1 : ℝ) ≤ 2)
  have hconst : (∫⁻ z, g z ^ (2 : ℝ) ∂(P : Measure E)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ‖s - t‖ := by
    simp only [g, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hs : (∫⁻ z, f z ^ (2 : ℝ) ∂(P : Measure E)) = movingSquaredRisk P s := by
    simp only [f, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _), movingSquaredRisk]
  rw [hs, hconst] at hM
  exact (ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hM

/-- Young comparison for the ordinary squared loss, valid for every probability law. -/
theorem movingSquaredRisk_target_perturbation
    (P : ProbabilityMeasure E) {s t : E} {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hst : ‖s - t‖ ≤ δ) :
    movingSquaredRisk P t ≤
      ENNReal.ofReal (1 + ε) * movingSquaredRisk P s +
        ENNReal.ofReal ((1 + ε⁻¹) * δ ^ 2) := by
  have hpoint : ∀ z : E,
      ENNReal.ofReal (‖z - t‖ ^ 2) ≤
        ENNReal.ofReal (1 + ε) * ENNReal.ofReal (‖z - s‖ ^ 2) +
          ENNReal.ofReal ((1 + ε⁻¹) * δ ^ 2) := by
    intro z
    have hn : ‖z - t‖ ≤ ‖z - s‖ + δ := by
      have he : z - t = (z - s) + (s - t) := by abel
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hst)
    have hy : (‖z - s‖ + δ) ^ 2 ≤
        (1 + ε) * ‖z - s‖ ^ 2 + (1 + ε⁻¹) * δ ^ 2 := by
      apply (mul_le_mul_iff_right₀ hε).mp
      field_simp
      nlinarith [sq_nonneg (ε * ‖z - s‖ - δ)]
    have hh : ‖z - t‖ ^ 2 ≤
        (1 + ε) * ‖z - s‖ ^ 2 + (1 + ε⁻¹) * δ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn |>.trans hy
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + ε),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hh
  unfold movingSquaredRisk
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (1 + ε) *
          ENNReal.ofReal (‖z - s‖ ^ 2) +
          ENNReal.ofReal ((1 + ε⁻¹) * δ ^ 2) ∂(P : Measure E) :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal (1 + ε) *
          ∫⁻ z, ENNReal.ofReal (‖z - s‖ ^ 2) ∂(P : Measure E) +
          ENNReal.ofReal ((1 + ε⁻¹) * δ ^ 2) := by
      rw [lintegral_add_left
        (measurable_const.mul (measurable_movingSquaredLoss s))]
      rw [lintegral_const_mul _ (measurable_movingSquaredLoss s)]
      rw [lintegral_const]
      simp [isProbabilityMeasure_iff.mp inferInstance]

/-- An eventual multiplicative-plus-vanishing additive comparison transfers a liminf. -/
private theorem liminf_le_liminf_of_eventually_le_mul_add
    {x y a b : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0))
    (hxy : ∀ᶠ n in atTop, y n ≤ a n * x n + b n) :
    liminf y atTop ≤ liminf x atTop := by
  have h := liminf_le_liminf hxy
  have he := ENNReal.liminf_add_of_right_tendsto_zero hb (fun n => a n * x n)
  change liminf (fun n => a n * x n + b n) atTop = _ at he
  rw [he] at h
  have hm := ENNReal.liminf_mul_le (u := a) (v := x) (f := atTop)
    (Or.inl (by rw [ha.limsup_eq]; exact one_ne_zero))
    (Or.inl (by rw [ha.limsup_eq]; exact ENNReal.one_ne_top))
  rw [ha.limsup_eq, one_mul] at hm
  exact h.trans hm

end FormalDP

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace FormalDP

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace E]

/-- Moving-target compactified LSC for ordinary squared loss.  The target is
allowed to move at an arbitrary rate; no moment or UI assumption is used. -/
theorem onePointSquaredLoss_le_liminf_moving_target
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure (OnePoint E))
    (hP : Tendsto (fun n => onePointMap (P n)) atTop (𝓝 Q))
    (target : ℕ → E) (target₀ : E)
    (htarget : Tendsto target atTop (𝓝 target₀)) :
    (∫⁻ z, onePointSquaredLoss target₀ z ∂(Q : Measure (OnePoint E))) ≤
      liminf (fun n => movingSquaredRisk (P n) (target n)) atTop := by
  let d : ℕ → ℝ := fun n => ‖target n - target₀‖
  let e : ℕ → ℝ := fun n => d n + ((n : ℝ) + 1)⁻¹
  let a : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 + e n)
  let b : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal ((1 + (e n)⁻¹) * d n ^ 2)
  have hdiff : Tendsto (fun n => target n - target₀) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => target₀) atTop (𝓝 target₀) :=
      tendsto_const_nhds
    simpa using htarget.sub hconst
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d, Function.comp_def] using tendsto_norm.comp hdiff
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using hd.add hinv
  have ha : Tendsto a atTop (𝓝 1) := by
    have hreal : Tendsto (fun n => 1 + e n) atTop (𝓝 (1 : ℝ)) := by
      simpa using he.const_add 1
    simpa [a] using ENNReal.tendsto_ofReal hreal
  have hdbound : ∀ n, 0 ≤ d n := fun n => norm_nonneg _
  have hepos : ∀ n, 0 < e n := by
    intro n
    dsimp [e]
    have hn : 0 < (n : ℝ) + 1 := by positivity
    positivity
  have hde : ∀ n, d n ≤ e n := by
    intro n
    dsimp [e]
    linarith [inv_pos.mpr (show 0 < (n : ℝ) + 1 by positivity)]
  have hquot : ∀ n, (e n)⁻¹ * d n ^ 2 ≤ d n := by
    intro n
    have hdiv : d n ^ 2 / e n ≤ d n := by
      apply (div_le_iff₀ (hepos n)).2
      have hmul : d n * d n ≤ d n * e n :=
        mul_le_mul_of_nonneg_left (hde n) (hdbound n)
      nlinarith [hmul]
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have hbreal_bound : ∀ n,
      0 ≤ (1 + (e n)⁻¹) * d n ^ 2 ∧
      (1 + (e n)⁻¹) * d n ^ 2 ≤ d n ^ 2 + d n := by
    intro n
    constructor
    · positivity
    · nlinarith [hquot n]
  have hc : Tendsto (fun n => d n ^ 2 + d n) atTop (𝓝 0) := by
    have hd2 : Tendsto (fun n => d n ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa using hd.pow 2
    simpa using hd2.add hd
  have hbreal : Tendsto (fun n => (1 + (e n)⁻¹) * d n ^ 2)
      atTop (𝓝 0) := by
    apply squeeze_zero'
    · exact Eventually.of_forall (fun n => (hbreal_bound n).1)
    · exact Eventually.of_forall (fun n => (hbreal_bound n).2)
    · exact hc
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using ENNReal.tendsto_ofReal hbreal
  have hcompare : ∀ᶠ n in atTop,
      movingSquaredRisk (P n) target₀ ≤ a n *
        movingSquaredRisk (P n) (target n) + b n := by
    filter_upwards [] with n
    have hpert := movingSquaredRisk_target_perturbation (P n)
      (s := target n) (t := target₀) (δ := d n) (ε := e n)
      (hdbound n) (hepos n) (by rfl)
    exact hpert
  have hfixed := onePointMap_squaredLoss_le_liminf P Q hP target₀
  exact hfixed.trans (liminf_le_liminf_of_eventually_le_mul_add ha hb hcompare)


/-- Moving-target compactified LSC for ordinary squared loss.  The target is
allowed to move at an arbitrary rate; no moment or UI assumption is used. -/
theorem onePointRestore_squaredRisk_le_liminf_moving_target
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure (OnePoint E))
    (hP : Tendsto (fun n => onePointMap (P n)) atTop (𝓝 Q))
    (target : ℕ → E) (target₀ fallback : E)
    (htarget : Tendsto target atTop (𝓝 target₀)) :
    (∫⁻ x, ENNReal.ofReal (‖x - target₀‖ ^ 2)
      ∂(Q : Measure (OnePoint E)).map (onePointRestore fallback)) ≤
      liminf (fun n => movingSquaredRisk (P n) (target n)) atTop := by
  exact (onePointRestore_squaredRisk_le Q target₀ fallback).trans
    (onePointSquaredLoss_le_liminf_moving_target P Q hP target target₀ htarget)

end FormalDP

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction RealInnerProductSpace
namespace FormalDP

variable {d : ℕ}

/-- The compactified law commutes with pushing a finite law through a linear
homeomorphism. -/
theorem weighted_onePointMap_map_linearEquiv
    (P : ProbabilityMeasure (E d)) (B : E d ≃L[ℝ] E d)
    (hB : Continuous (OnePoint.map (B : E d → E d))) :
    onePointMap (P.map B.continuous.measurable.aemeasurable) =
      (onePointMap P).map hB.measurable.aemeasurable := by
  apply Subtype.ext
  change Measure.map ((↑) : E d → OnePoint (E d))
      (Measure.map (B : E d → E d) (P : Measure (E d))) =
    Measure.map (OnePoint.map (B : E d → E d))
      (Measure.map ((↑) : E d → OnePoint (E d)) (P : Measure (E d)))
  rw [Measure.map_map OnePoint.continuous_coe.measurable B.continuous.measurable,
    Measure.map_map hB.measurable OnePoint.continuous_coe.measurable]
  congr 1

/-- A Gram factor converts transformed ordinary squared risk to weighted
quadratic risk, including infinite extended values. -/
theorem weighted_movingSquaredRisk_map_linearEquiv
    (P : ProbabilityMeasure (E d)) (B : E d ≃L[ℝ] E d)
    (W : E d →L[ℝ] E d) (hBquad : ∀ x, ‖B x‖ ^ 2 = ⟪x, W x⟫)
    (target : E d) :
    movingSquaredRisk (P.map B.continuous.measurable.aemeasurable) (B target) =
      ∫⁻ z, quadraticLoss W target z ∂(P : Measure (E d)) := by
  unfold movingSquaredRisk quadraticLoss
  change (∫⁻ z, ENNReal.ofReal (‖z - B target‖ ^ 2)
      ∂Measure.map (B : E d → E d) (P : Measure (E d))) = _
  rw [lintegral_map (measurable_movingSquaredLoss (B target))
    B.continuous.measurable]
  apply lintegral_congr
  intro z
  rw [show B z - B target = B (z - target) by rw [map_sub]]
  rw [hBquad]

/-- The weighted Minkowski comparison appearing in the score-slice risk closure. -/
theorem quadraticLoss_integral_sqrt_target_perturbation
    {W : E d →L[ℝ] E d} (hW : PositiveDefinite W)
    (P : ProbabilityMeasure (E d)) (s t : E d) :
    (∫⁻ z, quadraticLoss W t z ∂(P : Measure (E d))) ^ (1 / 2 : ℝ) ≤
      (∫⁻ z, quadraticLoss W s z ∂(P : Measure (E d))) ^ (1 / 2 : ℝ) +
        quadraticLoss W t s ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  have h := movingSquaredRisk_sqrt_target_perturbation
    (P.map B.continuous.measurable.aemeasurable) (B s) (B t)
  rw [weighted_movingSquaredRisk_map_linearEquiv P B W hB t,
    weighted_movingSquaredRisk_map_linearEquiv P B W hB s, ← map_sub] at h
  have he : quadraticLoss W t s ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖B (s - t)‖ := by
    rw [quadraticLoss, ← hB, ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rwa [he]

/-- Positive-definite weighted loss, extended by infinity at the cemetery,
has the exact lower-semicontinuity required in DP supplement S2. -/
theorem lowerSemicontinuous_onePointQuadraticLoss
    {W : E d →L[ℝ] E d} (hW : PositiveDefinite W) (target : E d) :
    LowerSemicontinuous (fun z : OnePoint (E d) => z.elim ⊤ (quadraticLoss W target)) := by
  obtain ⟨B, hBquad⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  have hB : Continuous (OnePoint.map (B : E d → E d)) := by
    apply OnePoint.continuous_map B.continuous
    have hm := B.toHomeomorph.map_coclosedCompact
    have ht : Tendsto (B.toHomeomorph : E d → E d)
        (coclosedCompact (E d))
        (Filter.map (B.toHomeomorph : E d → E d) (coclosedCompact (E d))) := tendsto_map
    rw [hm] at ht
    exact ht
  have hl := (lowerSemicontinuous_onePointSquaredLoss (B target)).comp hB
  have he : (onePointSquaredLoss (B target) ∘ OnePoint.map (B : E d → E d)) =
      (fun z : OnePoint (E d) => z.elim ⊤ (quadraticLoss W target)) := by
    funext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x =>
      change ENNReal.ofReal (‖B x - B target‖ ^ 2) = quadraticLoss W target x
      rw [← map_sub, hBquad]
      rfl
  rwa [he] at hl

end FormalDP

namespace FormalDP
variable {d : ℕ}

/-- Restored weighted risk commutes with the same invertible Gram factor. -/
theorem weighted_onePointRestore_risk_map_linearEquiv
    (Q : ProbabilityMeasure (OnePoint (E d))) (B : E d ≃L[ℝ] E d)
    (hB : Continuous (OnePoint.map (B : E d → E d)))
    (W : E d →L[ℝ] E d) (hBquad : ∀ x, ‖B x‖ ^ 2 = ⟪x, W x⟫)
    (target fallback : E d) :
    (∫⁻ x, ENNReal.ofReal (‖x - B target‖ ^ 2)
      ∂((Q.map hB.measurable.aemeasurable : ProbabilityMeasure (OnePoint (E d))) :
        Measure (OnePoint (E d))).map (onePointRestore (B fallback))) =
      ∫⁻ x, quadraticLoss W target x ∂
        ((Q.map (measurable_onePointRestore fallback).aemeasurable :
          ProbabilityMeasure (E d)) : Measure (E d)) := by
  have hrestore (z : OnePoint (E d)) :
      onePointRestore (B fallback) (OnePoint.map (B : E d → E d) z) =
        B (onePointRestore fallback z) := by
    induction z using OnePoint.rec <;> rfl
  have hleft : Measurable (fun z : OnePoint (E d) =>
      ENNReal.ofReal (‖onePointRestore (B fallback) z - B target‖ ^ 2)) :=
    (measurable_movingSquaredLoss (B target)).comp
      (measurable_onePointRestore (B fallback))
  change (∫⁻ x, ENNReal.ofReal (‖x - B target‖ ^ 2) ∂
      Measure.map (onePointRestore (B fallback))
        (Measure.map (OnePoint.map (B : E d → E d)) (Q : Measure (OnePoint (E d))))) =
    ∫⁻ x, quadraticLoss W target x ∂
      Measure.map (onePointRestore fallback) (Q : Measure (OnePoint (E d)))
  rw [lintegral_map (measurable_movingSquaredLoss (B target))
    (measurable_onePointRestore (B fallback))]
  rw [lintegral_map hleft hB.measurable]
  rw [lintegral_map (measurable_quadraticLoss W target)
    (measurable_onePointRestore fallback)]
  apply lintegral_congr
  intro z
  rw [hrestore]
  rw [show B (onePointRestore fallback z) - B target =
      B (onePointRestore fallback z - target) by rw [map_sub]]
  rw [hBquad]
  rfl

end FormalDP

namespace FormalDP
variable {d : ℕ}

/-- The finite moving-target risk bound in `lem:score-slice-risk-closure`
excludes mass at infinity for the original positive-definite weighted loss.
Only the liminf need be finite; no uniform integrability is required. -/
theorem onePointMap_cemetery_eq_zero_of_quadraticRisk_liminf_ne_top
    {W : E d →L[ℝ] E d} (hW : PositiveDefinite W)
    (P : ℕ → ProbabilityMeasure (E d)) (Q : ProbabilityMeasure (OnePoint (E d)))
    (hP : Tendsto (fun n => onePointMap (P n)) atTop (𝓝 Q))
    (target : ℕ → E d) (target₀ : E d)
    (htarget : Tendsto target atTop (𝓝 target₀))
    (hfinite : liminf (fun n => ∫⁻ x, quadraticLoss W (target n) x
      ∂(P n : Measure (E d))) atTop ≠ ⊤) :
    (Q : Measure (OnePoint (E d))) {OnePoint.infty} = 0 := by
  obtain ⟨B, hBquad⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  have hB : Continuous (OnePoint.map (B : E d → E d)) := by
    apply OnePoint.continuous_map B.continuous
    have hm := B.toHomeomorph.map_coclosedCompact
    have ht : Tendsto (B.toHomeomorph : E d → E d)
        (coclosedCompact (E d))
        (Filter.map (B.toHomeomorph : E d → E d) (coclosedCompact (E d))) := tendsto_map
    rw [hm] at ht
    exact ht
  have hweak0 : Tendsto
      (fun n => (onePointMap (P n)).map hB.measurable.aemeasurable)
      atTop (𝓝 (Q.map hB.measurable.aemeasurable)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => onePointMap (P n)) Q hP hB
  have hweak : Tendsto
      (fun n => onePointMap ((P n).map B.continuous.measurable.aemeasurable))
      atTop (𝓝 (Q.map hB.measurable.aemeasurable)) := by
    simpa only [weighted_onePointMap_map_linearEquiv (B := B) (hB := hB)] using hweak0
  have htargetB : Tendsto (fun n => B (target n)) atTop (𝓝 (B target₀)) := by
    exact B.continuous.continuousAt.tendsto.comp htarget
  have hLSC := onePointSquaredLoss_le_liminf_moving_target
    (fun n => (P n).map B.continuous.measurable.aemeasurable)
    (Q.map hB.measurable.aemeasurable) hweak
    (fun n => B (target n)) (B target₀) htargetB
  simp only [weighted_movingSquaredRisk_map_linearEquiv _ B W hBquad] at hLSC
  have hz := onePointSquaredLoss_cemetery_eq_zero
    (Q.map hB.measurable.aemeasurable) (B target₀)
    (ne_top_of_le_ne_top hfinite hLSC)
  rw [ProbabilityMeasure.map_apply' _ _ (measurableSet_singleton _)] at hz
  have hpre : (OnePoint.map (B : E d → E d)) ⁻¹' {OnePoint.infty} =
      ({OnePoint.infty} : Set (OnePoint (E d))) := by
    ext z
    induction z using OnePoint.rec <;> simp
  rwa [hpre] at hz

/-- Positive-definite weighted quadratic risk is lower semicontinuous after
compactification, even when the target moves and the finite risks are
extended-valued. -/
theorem onePointRestore_quadraticRisk_le_liminf_moving_target
    {W : E d →L[ℝ] E d} (hW : PositiveDefinite W)
    (P : ℕ → ProbabilityMeasure (E d)) (Q : ProbabilityMeasure (OnePoint (E d)))
    (hP : Tendsto (fun n => onePointMap (P n)) atTop (𝓝 Q))
    (target : ℕ → E d) (target₀ fallback : E d)
    (htarget : Tendsto target atTop (𝓝 target₀)) :
    (∫⁻ x, quadraticLoss W target₀ x ∂
      ((Q : Measure (OnePoint (E d))).map
        (onePointRestore fallback))) ≤
      liminf (fun n => ∫⁻ x, quadraticLoss W (target n) x
        ∂(P n : Measure (E d))) atTop := by
  obtain ⟨B, hBquad⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  have hB : Continuous (OnePoint.map (B : E d → E d)) := by
    apply OnePoint.continuous_map B.continuous
    have hm := B.toHomeomorph.map_coclosedCompact
    have ht : Tendsto (B.toHomeomorph : E d → E d)
        (coclosedCompact (E d))
        (Filter.map (B.toHomeomorph : E d → E d) (coclosedCompact (E d))) := tendsto_map
    rw [hm] at ht
    exact ht
  have hweak0 : Tendsto
      (fun n => (onePointMap (P n)).map hB.measurable.aemeasurable)
      atTop (𝓝 (Q.map hB.measurable.aemeasurable)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => onePointMap (P n)) Q hP hB
  have hweak : Tendsto
      (fun n => onePointMap ((P n).map B.continuous.measurable.aemeasurable))
      atTop (𝓝 (Q.map hB.measurable.aemeasurable)) := by
    simpa only [weighted_onePointMap_map_linearEquiv (B := B) (hB := hB)] using hweak0
  have htargetB : Tendsto (fun n => B (target n)) atTop (𝓝 (B target₀)) := by
    exact B.continuous.continuousAt.tendsto.comp htarget
  have hLSC := onePointRestore_squaredRisk_le_liminf_moving_target
    (fun n => (P n).map B.continuous.measurable.aemeasurable)
    (Q.map hB.measurable.aemeasurable) hweak
    (fun n => B (target n)) (B target₀) (B fallback) htargetB
  have hleft := weighted_onePointRestore_risk_map_linearEquiv
    Q B hB W hBquad target₀ fallback
  have hright : ∀ n,
      movingSquaredRisk ((P n).map B.continuous.measurable.aemeasurable)
          (B (target n)) =
        ∫⁻ x, quadraticLoss W (target n) x ∂(P n : Measure (E d)) := by
    intro n
    exact weighted_movingSquaredRisk_map_linearEquiv
      (P n) B W hBquad (target n)
  calc
    (∫⁻ x, quadraticLoss W target₀ x ∂
        ((Q : Measure (OnePoint (E d))).map
          (onePointRestore fallback))) =
      ∫⁻ x, ENNReal.ofReal (‖x - B target₀‖ ^ 2) ∂
        (((Q.map hB.measurable.aemeasurable : ProbabilityMeasure (OnePoint (E d))) :
          Measure (OnePoint (E d))).map (onePointRestore (B fallback))) :=
      hleft.symm
    _ ≤ liminf (fun n => movingSquaredRisk
        ((P n).map B.continuous.measurable.aemeasurable) (B (target n))) atTop := hLSC
    _ = liminf (fun n => ∫⁻ x, quadraticLoss W (target n) x
        ∂(P n : Measure (E d))) atTop := by
      apply liminf_congr
      exact Eventually.of_forall hright

end FormalDP

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP

/-- Finite original normalized risk excludes infinity from the actual
compactified output limit for a differentiable target. -/
theorem normalized_iid_cemetery_eq_zero_of_risk_liminf_ne_top
    {X : Type*} [MeasurableSpace X] {p d : ℕ}
    (N : ℕ → ℕ) (M : ∀ n, EstimatorKernel X (N n) d) (P : ℕ → ProbabilityMeasure X)
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (θ₀ h : E p)
    (hψ : HasFDerivAt ψ J θ₀) (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop atTop)
    {W : E d →L[ℝ] E d} (hW : PositiveDefinite W)
    (Q : ProbabilityMeasure (OnePoint (E d)))
    (hweak : Tendsto (fun n => onePointMap
      (⟨iidOutputLaw ((M n).postprocess
        (centeredScaledReadout (ψ θ₀) (τ n))
        (centeredScaledReadout_measurable (ψ θ₀) (τ n)))
        (P n : Measure X), inferInstance⟩ : ProbabilityMeasure (E d)))
      atTop (𝓝 Q))
    (hfinite : liminf (fun n => ENNReal.ofReal ((τ n)^2) *
      quadraticRisk (M n) (iidLaw (P n : Measure X) (N n)) W
        (ψ (θ₀ + (τ n)⁻¹ • h))) atTop ≠ ⊤) :
    (Q : Measure (OnePoint (E d))) {OnePoint.infty} = 0 := by
  have ht := centeredScaledReadout_target_tendsto ψ J θ₀ h hψ τ hτ
  apply onePointMap_cemetery_eq_zero_of_quadraticRisk_liminf_ne_top hW
    (fun n => (⟨iidOutputLaw ((M n).postprocess
        (centeredScaledReadout (ψ θ₀) (τ n))
        (centeredScaledReadout_measurable (ψ θ₀) (τ n)))
        (P n : Measure X), inferInstance⟩ : ProbabilityMeasure (E d)))
    Q hweak
    (fun n => centeredScaledReadout (ψ θ₀) (τ n)
      (ψ (θ₀ + (τ n)⁻¹ • h))) (J h) ht
  convert hfinite using 1
  congr 1
  funext n
  exact centeredScaledReadout_iidQuadraticRisk (M n) (P n : Measure X)
    (ψ θ₀) (ψ (θ₀ + (τ n)⁻¹ • h)) (τ n) W

/-- Weak limits of the actual centered estimator retain the original scaled
risk for a differentiable target, without moment assumptions. -/
theorem normalized_iid_quadraticRisk_liminf_of_compactified_output_indexed
    {X : Type*} [MeasurableSpace X] {p d : ℕ}
    (N : ℕ → ℕ) (M : ∀ n, EstimatorKernel X (N n) d) (P : ℕ → ProbabilityMeasure X)
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (θ₀ h : E p)
    (hψ : HasFDerivAt ψ J θ₀) (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop atTop)
    {W : E d →L[ℝ] E d} (hW : PositiveDefinite W)
    (Q : ProbabilityMeasure (OnePoint (E d))) (fallback : E d)
    (hweak : Tendsto (fun n => onePointMap
      (⟨iidOutputLaw ((M n).postprocess
        (centeredScaledReadout (ψ θ₀) (τ n))
        (centeredScaledReadout_measurable (ψ θ₀) (τ n)))
        (P n : Measure X), inferInstance⟩ : ProbabilityMeasure (E d)))
      atTop (𝓝 Q)) :
    (∫⁻ z, quadraticLoss W (J h) z ∂
      (Q : Measure (OnePoint (E d))).map (onePointRestore fallback)) ≤
      liminf (fun n => ENNReal.ofReal ((τ n)^2) *
        quadraticRisk (M n) (iidLaw (P n : Measure X) (N n)) W
          (ψ (θ₀ + (τ n)⁻¹ • h))) atTop := by
  have ht := centeredScaledReadout_target_tendsto ψ J θ₀ h hψ τ hτ
  have hr := onePointRestore_quadraticRisk_le_liminf_moving_target hW
    (fun n => (⟨iidOutputLaw ((M n).postprocess
        (centeredScaledReadout (ψ θ₀) (τ n))
        (centeredScaledReadout_measurable (ψ θ₀) (τ n)))
        (P n : Measure X), inferInstance⟩ : ProbabilityMeasure (E d)))
    Q hweak
    (fun n => centeredScaledReadout (ψ θ₀) (τ n)
      (ψ (θ₀ + (τ n)⁻¹ • h))) (J h) fallback ht
  convert hr using 1
  apply liminf_congr
  exact Eventually.of_forall (fun n =>
    (centeredScaledReadout_iidQuadraticRisk (M n) (P n : Measure X)
      (ψ θ₀) (ψ (θ₀ + (τ n)⁻¹ • h)) (τ n) W).symm)

/-- Weak limits of the actual centered estimator retain the original scaled
risk for a differentiable target, without moment assumptions. -/
theorem normalized_iid_quadraticRisk_liminf_of_compactified_output
    {X : Type*} [MeasurableSpace X] {p d : ℕ}
    (M : ∀ n, EstimatorKernel X n d) (P : ℕ → ProbabilityMeasure X)
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (θ₀ h : E p)
    (hψ : HasFDerivAt ψ J θ₀) (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop atTop)
    {W : E d →L[ℝ] E d} (hW : PositiveDefinite W)
    (Q : ProbabilityMeasure (OnePoint (E d))) (fallback : E d)
    (hweak : Tendsto (fun n => onePointMap
      (⟨iidOutputLaw ((M n).postprocess
        (centeredScaledReadout (ψ θ₀) (τ n))
        (centeredScaledReadout_measurable (ψ θ₀) (τ n)))
        (P n : Measure X), inferInstance⟩ : ProbabilityMeasure (E d)))
      atTop (𝓝 Q)) :
    (∫⁻ z, quadraticLoss W (J h) z ∂
      (Q : Measure (OnePoint (E d))).map (onePointRestore fallback)) ≤
      liminf (fun n => ENNReal.ofReal ((τ n)^2) *
        quadraticRisk (M n) (iidLaw (P n : Measure X) n) W
          (ψ (θ₀ + (τ n)⁻¹ • h))) atTop := by
  exact normalized_iid_quadraticRisk_liminf_of_compactified_output_indexed
    id M P ψ J θ₀ h hψ τ hτ hW Q fallback hweak

end FormalDP
