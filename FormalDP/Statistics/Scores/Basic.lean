import FormalDP.LinearAlgebra.Operators
import FormalDP.Probability.BoundedStatistics
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Statistics / Scores / Basic

Square-integrable centered scores define linear operators and Fisher information.
-/

section

/-! Fixed-distribution score geometry: `eq:score-stat-operator`,
`prop:dc-info-prop` (i), and the zero/positive-semidefinite generators. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X H K : Type*} [MeasurableSpace X] {p : ℕ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Fixed-distribution interface. Derivation from manuscript regularity is a later bridge. -/
structure Score (μ : Measure X) (p : ℕ) where
  toFun : X → E p
  memLp : MemLp toFun 2 μ
  centered : ∫ x, toFun x ∂μ = 0

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem score_integrand_integrable (s : Score μ p) {Φ : X → H}
    (hΦ : MemLp Φ 2 μ) (h : E p) :
    Integrable (fun x => ⟪s.toFun x, h⟫ • Φ x) μ :=
  memLp_one_iff_integrable.mp ((s.memLp.inner_const (𝕜 := ℝ) h).smul hΦ)

/-- Bochner integral is used only after proving integrability from L². -/
def scoreOperator (s : Score μ p) (Φ : X → H) (hΦ : MemLp Φ 2 μ) : E p →L[ℝ] H :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h => ∫ x, ⟪s.toFun x, h⟫ • Φ x ∂μ
    map_add' := by
      intro h k
      simp only [inner_add_right, add_smul]
      exact integral_add (score_integrand_integrable s hΦ h) (score_integrand_integrable s hΦ k)
    map_smul' := by
      intro r h
      simp only [inner_smul_right, mul_smul]
      exact integral_smul r _ }

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
@[simp] theorem scoreOperator_apply (s : Score μ p) (Φ : X → H)
    (hΦ : MemLp Φ 2 μ) (h : E p) :
    scoreOperator s Φ hΦ h = ∫ x, ⟪s.toFun x, h⟫ • Φ x ∂μ := rfl

theorem score_mean_inner (s : Score μ p) (h : E p) :
    ∫ x, ⟪s.toFun x, h⟫ ∂μ = 0 := by
  calc
    _ = ∫ x, ⟪h, s.toFun x⟫ ∂μ := integral_congr_ae
      (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
    _ = 0 := by rw [integral_inner (s.memLp.integrable (by norm_num)),
      s.centered, inner_zero_right]

theorem scoreOperator_const (s : Score μ p) (c : H) :
    scoreOperator s (fun _ => c) (memLp_const c) = 0 := by
  ext h
  simp only [scoreOperator_apply, zero_apply]
  rw [integral_smul_const, score_mean_inner, zero_smul]

theorem scoreOperator_translate (s : Score μ p) {Φ : X → H}
    (hΦ : MemLp Φ 2 μ) (c : H) :
    scoreOperator s (fun x => Φ x + c) (hΦ.add (memLp_const c)) =
      scoreOperator s Φ hΦ := by
  ext h
  simp only [scoreOperator_apply, smul_add]
  rw [integral_add (score_integrand_integrable s hΦ h)
    (score_integrand_integrable s (memLp_const c) h),
    integral_smul_const, score_mean_inner, zero_smul, add_zero]

omit [IsProbabilityMeasure μ] in
theorem scoreOperator_map (s : Score μ p) {Φ : X → H}
    (hΦ : MemLp Φ 2 μ) (T : H →L[ℝ] K) :
    scoreOperator s (fun x => T (Φ x)) (hΦ.continuousLinearMap_comp T) =
      T.comp (scoreOperator s Φ hΦ) := by
  ext h
  simp only [scoreOperator_apply, ContinuousLinearMap.comp_apply]
  rw [← T.integral_comp_comm (score_integrand_integrable s hΦ h)]
  simp only [map_smul]

omit [IsProbabilityMeasure μ] in
/-- The integral formula for the adjoint in `eq:score-stat-operator`. -/
theorem scoreOperator_adjoint_apply (s : Score μ p) {Φ : X → H}
    (hΦ : MemLp Φ 2 μ) (v : H) :
    (scoreOperator s Φ hΦ).adjoint v = ∫ x, ⟪Φ x, v⟫ • s.toFun x ∂μ := by
  have hi : Integrable (fun x => ⟪Φ x, v⟫ • s.toFun x) μ :=
    memLp_one_iff_integrable.mp ((hΦ.inner_const (𝕜 := ℝ) v).smul (r := 1) s.memLp)
  apply ext_inner_left ℝ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_right, ← integral_inner hi]
  calc
    ⟪scoreOperator s Φ hΦ h, v⟫ = ⟪v, scoreOperator s Φ hΦ h⟫ := real_inner_comm _ _
    _ = ∫ x, ⟪v, ⟪s.toFun x, h⟫ • Φ x⟫ ∂μ :=
      (integral_inner (score_integrand_integrable s hΦ h) v).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [inner_smul_right]
      rw [real_inner_comm v (Φ x), real_inner_comm h (s.toFun x), mul_comm])

theorem constant_information_zero (s : Score μ p) (c : H) :
    gram (scoreOperator s (fun _ => c) (memLp_const c)) = 0 := by
  rw [scoreOperator_const, gram_zero]
end FormalDP
end

end

section

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
/-- A common finite bound independent of the statistic and its output dimension. -/
def scoreNormMean (s : Score μ p) : ℝ := ∫ x, ‖s.toFun x‖ ∂μ

omit [IsProbabilityMeasure μ] in
theorem scoreNormMean_nonneg (s : Score μ p) : 0 ≤ scoreNormMean s :=
  integral_nonneg fun _ => norm_nonneg _

theorem scoreOperator_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Score μ p) (Φ : UnitDiameterStatistic X H) :
    ‖scoreOperator s Φ.toFun (Φ.memLp μ 2)‖ ≤ scoreNormMean s := by
  classical
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let x₀ : X := Classical.arbitrary X
  let Ψ := Φ.translate (-Φ.toFun x₀)
  have heq : scoreOperator s Ψ.toFun (Ψ.memLp μ 2) =
      scoreOperator s Φ.toFun (Φ.memLp μ 2) :=
    scoreOperator_translate s (Φ.memLp μ 2) _
  rw [← heq]
  apply ContinuousLinearMap.opNorm_le_bound _ (scoreNormMean_nonneg s)
  intro h
  rw [scoreOperator_apply]
  calc
    ‖∫ x, ⟪s.toFun x, h⟫ • Ψ.toFun x ∂μ‖ ≤
        ∫ x, ‖⟪s.toFun x, h⟫ • Ψ.toFun x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖s.toFun x‖ * ‖h‖ ∂μ := by
      apply integral_mono (score_integrand_integrable s (Ψ.memLp μ 2) h).norm
        ((s.memLp.integrable (by norm_num)).norm.mul_const ‖h‖)
      intro x
      have hb : ‖Ψ.toFun x‖ ≤ 1 := by
        simpa [Ψ, UnitDiameterStatistic.translate, sub_eq_add_neg] using Φ.diameter_le x x₀
      calc
        ‖⟪s.toFun x, h⟫ • Ψ.toFun x‖ = ‖⟪s.toFun x, h⟫‖ * ‖Ψ.toFun x‖ := norm_smul _ _
        _ ≤ ‖⟪s.toFun x, h⟫‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ ≤ ‖s.toFun x‖ * ‖h‖ := by simpa using norm_inner_le_norm (𝕜 := ℝ) (s.toFun x) h
    _ = scoreNormMean s * ‖h‖ := integral_mul_const _ _

/-- On the same bounded statistic, the L¹ score discrepancy controls operator discrepancy.
The Hilbert target may be the actual output L² space. -/
theorem scoreOperator_sub_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s t : Score μ p) (Φ : UnitDiameterStatistic X H) :
    ‖scoreOperator s Φ.toFun (Φ.memLp μ 2) - scoreOperator t Φ.toFun (Φ.memLp μ 2)‖ ≤
      ∫ x, ‖s.toFun x - t.toFun x‖ ∂μ := by
  classical
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let x₀ : X := Classical.arbitrary X
  let Ψ := Φ.translate (-Φ.toFun x₀)
  have he (u : Score μ p) : scoreOperator u Ψ.toFun (Ψ.memLp μ 2) =
      scoreOperator u Φ.toFun (Φ.memLp μ 2) := scoreOperator_translate u (Φ.memLp μ 2) _
  rw [← he s, ← he t]
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro a
  rw [sub_apply, scoreOperator_apply, scoreOperator_apply,
    ← integral_sub (score_integrand_integrable s (Ψ.memLp μ 2) a)
      (score_integrand_integrable t (Ψ.memLp μ 2) a)]
  calc
    _ ≤ ∫ x, ‖⟪s.toFun x, a⟫ • Ψ.toFun x - ⟪t.toFun x, a⟫ • Ψ.toFun x‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖s.toFun x - t.toFun x‖ * ‖a‖ ∂μ := by
      apply integral_mono ((score_integrand_integrable s (Ψ.memLp μ 2) a).sub
        (score_integrand_integrable t (Ψ.memLp μ 2) a)).norm
        (((s.memLp.sub t.memLp).integrable (by norm_num)).norm.mul_const ‖a‖)
      intro x
      have hb : ‖Ψ.toFun x‖ ≤ 1 := by
        simpa [Ψ, UnitDiameterStatistic.translate, sub_eq_add_neg] using Φ.diameter_le x x₀
      simp only [Pi.sub_apply]
      rw [← sub_smul, ← inner_sub_left, norm_smul]
      exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
        (by simpa using norm_inner_le_norm (𝕜 := ℝ) (s.toFun x - t.toFun x) a)
    _ = _ := integral_mul_const _ _

end FormalDP
end

end

section

/-! Finite averages of actual globally bounded-diameter statistics. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
section Average
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {n : ℕ}

/-- The empty average is zero; every finite average preserves the global unit diameter. -/
def UnitDiameterStatistic.average (Φ : Fin n → UnitDiameterStatistic X H) : UnitDiameterStatistic X H where
  toFun := fun x => (n : ℝ)⁻¹ • ∑ i, (Φ i).toFun x
  measurable_toFun := (Finset.measurable_sum _ (fun i _ => (Φ i).measurable_toFun)).const_smul _
  diameter_le := by
    intro x y
    by_cases hn : n = 0
    · subst n
      simp
    · rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      have hb : ‖∑ i : Fin n, ((Φ i).toFun x - (Φ i).toFun y)‖ ≤ (n : ℝ) := by
        calc
          _ ≤ ∑ i : Fin n, ‖(Φ i).toFun x - (Φ i).toFun y‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (Φ i).diameter_le x y
          _ = n := by simp
      exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
        (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn))

end Average

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}

omit [CompleteSpace H] in
/-- Score operators commute with finite averaging, also for the empty family. -/
theorem scoreOperator_average (s : Score P p) (Φ : Fin n → UnitDiameterStatistic X H) :
    scoreOperator s (UnitDiameterStatistic.average Φ).toFun ((UnitDiameterStatistic.average Φ).memLp P 2) =
      (n : ℝ)⁻¹ • ∑ i, scoreOperator s (Φ i).toFun ((Φ i).memLp P 2) := by
  apply ContinuousLinearMap.ext
  intro a
  simp only [scoreOperator_apply, UnitDiameterStatistic.average, smul_apply, sum_apply]
  simp_rw [smul_comm (⟪s.toFun _, a⟫ : ℝ) ((n : ℝ)⁻¹), Finset.smul_sum]
  have hi (i : Fin n) : Integrable (fun x => (n : ℝ)⁻¹ •
      (⟪s.toFun x, a⟫ • (Φ i).toFun x)) P :=
    (score_integrand_integrable s ((Φ i).memLp P 2) a).smul (n : ℝ)⁻¹
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_smul _ _
end FormalDP
end

end

section

/-! Score operators under the manuscript's weighted moment assumption.
In `lem:cond-score-operator`, the Hilbert statistic need not itself be L² under the input law. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The weighted second moment gives an integrable product of the two norms. -/
theorem score_weight_integrable (s : Score P p) {Φ : X → H}
    (hΦ : AEStronglyMeasurable Φ P)
    (hw : Integrable (fun x => ‖Φ x‖^2 * ‖s.toFun x‖^2) P) :
    Integrable (fun x => ‖Φ x‖ * ‖s.toFun x‖) P := by
  have hm : AEStronglyMeasurable (fun x => ‖Φ x‖ * ‖s.toFun x‖) P :=
    hΦ.norm.mul s.memLp.aestronglyMeasurable.norm
  have h2 : MemLp (fun x => ‖Φ x‖ * ‖s.toFun x‖) 2 P := by
    apply (memLp_two_iff_integrable_sq hm).mpr
    simpa only [mul_pow] using hw
  exact h2.integrable (by norm_num)

omit [CompleteSpace H] in
/-- Every directional Hilbert-valued integrand is integrable under the weighted condition. -/
theorem weightedScore_integrand_integrable (s : Score P p) {Φ : X → H}
    (hΦ : AEStronglyMeasurable Φ P)
    (hw : Integrable (fun x => ‖Φ x‖^2 * ‖s.toFun x‖^2) P) (a : E p) :
    Integrable (fun x => ⟪s.toFun x, a⟫ • Φ x) P := by
  apply ((score_weight_integrable s hΦ hw).mul_const ‖a‖).mono'
    ((s.memLp.inner_const a).aestronglyMeasurable.fun_smul hΦ)
  exact Filter.Eventually.of_forall fun x => by
    rw [norm_smul]
    calc
      ‖⟪s.toFun x, a⟫‖ * ‖Φ x‖ ≤ (‖s.toFun x‖ * ‖a‖) * ‖Φ x‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = _ := by ring

/-- The manuscript operator under its weighted moment hypothesis, without an extra Φ∈L² assumption. -/
def weightedScoreOperator (s : Score P p) (Φ : X → H)
    (hΦ : AEStronglyMeasurable Φ P)
    (hw : Integrable (fun x => ‖Φ x‖^2 * ‖s.toFun x‖^2) P) : E p →L[ℝ] H :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => ∫ x, ⟪s.toFun x, a⟫ • Φ x ∂P
    map_add' := by
      intro a b
      simp only [inner_add_right, add_smul]
      exact integral_add (weightedScore_integrand_integrable s hΦ hw a)
        (weightedScore_integrand_integrable s hΦ hw b)
    map_smul' := by
      intro r a
      simp only [inner_smul_right, mul_smul]
      exact integral_smul r _ }

omit [CompleteSpace H] in
@[simp] theorem weightedScoreOperator_apply (s : Score P p) (Φ : X → H)
    (hΦ : AEStronglyMeasurable Φ P)
    (hw : Integrable (fun x => ‖Φ x‖^2 * ‖s.toFun x‖^2) P) (a : E p) :
    weightedScoreOperator s Φ hΦ hw a = ∫ x, ⟪s.toFun x, a⟫ • Φ x ∂P := rfl

/-- Inner products pass through the Bochner integral with the proved weighted integrability. -/
theorem weightedScoreOperator_pairing (s : Score P p) (Φ : X → H)
    (hΦ : AEStronglyMeasurable Φ P)
    (hw : Integrable (fun x => ‖Φ x‖^2 * ‖s.toFun x‖^2) P) (a : E p) (v : H) :
    ⟪weightedScoreOperator s Φ hΦ hw a, v⟫ =
      ∫ x, ⟪s.toFun x, a⟫ * ⟪Φ x, v⟫ ∂P := by
  rw [real_inner_comm, weightedScoreOperator_apply,
    ← integral_inner (weightedScore_integrand_integrable s hΦ hw a)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [inner_smul_right, real_inner_comm v (Φ x)]

omit [CompleteSpace H] in
/-- Whenever both interfaces apply, they are the same continuous linear operator. -/
theorem weightedScoreOperator_eq_scoreOperator (s : Score P p) (Φ : X → H)
    (hΦ : MemLp Φ 2 P)
    (hw : Integrable (fun x => ‖Φ x‖^2 * ‖s.toFun x‖^2) P) :
    weightedScoreOperator s Φ hΦ.aestronglyMeasurable hw = scoreOperator s Φ hΦ := by
  ext a
  rfl

/-- Continuous linear postprocessing commutes with the weighted score operator.
The transformed weighted second moment is derived from the original one, so no
separate L² hypothesis on the statistic is needed. -/
theorem weightedScoreOperator_map {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (s : Score P p) (Φ : X → H)
    (hΦ : AEStronglyMeasurable Φ P)
    (hw : Integrable (fun x => ‖Φ x‖^2 * ‖s.toFun x‖^2) P)
    (T : H →L[ℝ] K) :
    weightedScoreOperator s (fun x => T (Φ x))
        (T.continuous.comp_aestronglyMeasurable hΦ)
        (by
          have hTΦ := T.continuous.comp_aestronglyMeasurable hΦ
          have hmeas : AEStronglyMeasurable
              (fun x => ‖T (Φ x)‖ ^ 2 * ‖s.toFun x‖ ^ 2) P :=
            hTΦ.norm.pow 2 |>.mul (s.memLp.aestronglyMeasurable.norm.pow 2)
          apply (hw.const_mul (‖T‖ ^ 2)).mono' hmeas
          filter_upwards [] with x
          calc
            ‖‖T (Φ x)‖ ^ 2 * ‖s.toFun x‖ ^ 2‖ =
                ‖T (Φ x)‖ ^ 2 * ‖s.toFun x‖ ^ 2 := by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
                (sq_nonneg _) (sq_nonneg _))]
            _ ≤
                (‖T‖ * ‖Φ x‖) ^ 2 * ‖s.toFun x‖ ^ 2 := by
              exact mul_le_mul_of_nonneg_right
                ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg
                  (ContinuousLinearMap.opNorm_nonneg T) (norm_nonneg _))).2
                  (T.le_opNorm _)) (sq_nonneg _)
            _ = ‖T‖ ^ 2 * (‖Φ x‖ ^ 2 * ‖s.toFun x‖ ^ 2) := by ring)
      = T.comp (weightedScoreOperator s Φ hΦ hw) := by
  ext a
  simp only [weightedScoreOperator_apply, ContinuousLinearMap.comp_apply]
  rw [← T.integral_comp_comm (weightedScore_integrand_integrable s hΦ hw a)]
  simp only [map_smul]

/-- A normalized density functional annihilates the resulting score operator.
This is the abstract centering step for the output-integral functional on L². -/
theorem weightedScoreOperator_centered (s : Score P p) (Φ : X → H)
    (hΦ : AEStronglyMeasurable Φ P)
    (hw : Integrable (fun x => ‖Φ x‖^2 * ‖s.toFun x‖^2) P)
    (ℓ : H →L[ℝ] ℝ) (hn : ∀ᵐ x ∂P, ℓ (Φ x) = 1) (a : E p) :
    ℓ (weightedScoreOperator s Φ hΦ hw a) = 0 := by
  rw [weightedScoreOperator_apply,
    ← ℓ.integral_comp_comm (weightedScore_integrand_integrable s hΦ hw a)]
  calc
    _ = ∫ x, ⟪s.toFun x, a⟫ ∂P := by
      apply integral_congr_ae
      filter_upwards [hn] with x hx
      simp only [map_smul, smul_eq_mul, hx, mul_one]
    _ = 0 := score_mean_inner s a
end FormalDP
end

end

section

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
/-- Fisher information at the fixed-distribution score interface. -/
def fisherInformation (s : Score μ p) : E p →L[ℝ] E p :=
  scoreOperator s s.toFun s.memLp

/-- Fisher information depends only on the almost-everywhere score class. -/
theorem fisherInformation_congr_ae (s t : Score μ p) (hst : s.toFun =ᵐ[μ] t.toFun) :
    fisherInformation s = fisherInformation t := by
  apply ContinuousLinearMap.ext
  intro h
  simp only [fisherInformation, scoreOperator_apply]
  apply integral_congr_ae
  filter_upwards [hst] with x hx
  rw [hx]

theorem fisherInformation_selfAdjoint (s : Score μ p) :
    (fisherInformation s).adjoint = fisherInformation s := by
  apply ContinuousLinearMap.ext
  intro h
  exact scoreOperator_adjoint_apply s s.memLp h

theorem fisherInformation_quadratic (s : Score μ p) (h : E p) :
    ⟪h, fisherInformation s h⟫ = ∫ x, ⟪s.toFun x, h⟫ ^ 2 ∂μ := by
  rw [fisherInformation, scoreOperator_apply, ← integral_inner (score_integrand_integrable s s.memLp h)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [inner_smul_right, real_inner_comm h, pow_two]

/-- Fisher information in the standard orthonormal coordinates. -/
theorem fisherInformation_matrix_apply (s : Score μ p) (i j : Fin p) :
    operatorMatrix p (fisherInformation s) i j =
      ∫ x, ⟪s.toFun x, EuclideanSpace.basisFun (Fin p) ℝ i⟫ *
        ⟪s.toFun x, EuclideanSpace.basisFun (Fin p) ℝ j⟫ ∂μ := by
  rw [operatorMatrix_apply, fisherInformation, scoreOperator_apply,
    ← integral_inner (score_integrand_integrable s s.memLp (EuclideanSpace.basisFun (Fin p) ℝ j))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [inner_smul_right, real_inner_comm (EuclideanSpace.basisFun (Fin p) ℝ i), mul_comm]


theorem fisherInformation_positiveSemidefinite (s : Score μ p) :
    PositiveSemidefinite (fisherInformation s) := by
  refine ⟨fisherInformation_selfAdjoint s, fun h => ?_⟩
  rw [fisherInformation_quadratic]
  exact integral_nonneg fun _ => sq_nonneg _

theorem fisherInformation_quadratic_eq_zero_iff (s : Score μ p) (h : E p) :
    ⟪h, fisherInformation s h⟫ = 0 ↔ (fun x => ⟪s.toFun x, h⟫) =ᵐ[μ] 0 := by
  rw [fisherInformation_quadratic,
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (s.memLp.inner_const h).integrable_sq]
  constructor
  · intro heq
    filter_upwards [heq] with x hx
    exact sq_eq_zero_iff.mp hx
  · intro heq
    filter_upwards [heq] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [hx, zero_pow (by norm_num : 2 ≠ 0)]

end FormalDP
end

end
