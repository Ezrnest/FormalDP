import FormalDP.Statistics.Models.BinomialThreeQueries
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetMean
import FormalDP.PrivateStatistics.Risk.ScalarProfileConstant

/-!
# Binomial(3,p) queries and actual approximate-DP releases

Source: `prop:binomial-transition`, `eq:binomial-query-optimum`,
`eq:binomial-optimal-query`, and `eq:binomial-private-estimator`.
The full centered calibrated four-category query class has the stated
attained optimum. The fixed optimal query drives an actual raw and projected
release, with original-budget privacy, exact output law, and finite-sample
risk. The unrestricted kernel constant and expanding-window risk limits
require separate arguments.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP

def binomialDPOptimalQueryScale (lam v : ℝ) : ℝ := max (1/3) (lam / (2*lam+8*v))
def binomialDPQueryBound (lam v : ℝ) : ℝ :=
  if lam ≤ 8*v then (lam+4*v)/(9*(1+lam))
  else lam*(lam+16*v)/(12*(lam+4*v)*(1+lam))

theorem binomialDPOptimalQueryScale_mem {lam v : ℝ} (hl : 0 ≤ lam) (hv : 0 < v) :
    binomialDPOptimalQueryScale lam v ∈ Icc (1/3 : ℝ) (1/2) := by
  have hd : 0 < 2*lam+8*v := by positivity
  constructor
  · exact le_max_left _ _
  · apply max_le (by norm_num)
    apply (div_le_iff₀ hd).mpr
    linarith

theorem binomialDPOptimalQueryScale_low {lam v : ℝ} (hl : 0 ≤ lam) (hv : 0 < v)
    (h : lam ≤ 8*v) : binomialDPOptimalQueryScale lam v = 1/3 := by
  apply max_eq_left
  apply (div_le_iff₀ (by positivity : 0 < 2*lam+8*v)).mpr
  linarith

theorem binomialDPOptimalQueryScale_high {lam v : ℝ} (hl : 0 ≤ lam) (hv : 0 < v)
    (h : 8*v ≤ lam) : binomialDPOptimalQueryScale lam v = lam/(2*lam+8*v) := by
  apply max_eq_right
  apply (le_div_iff₀ (by positivity : 0 < 2*lam+8*v)).mpr
  linarith

theorem binomialDPQueryBound_eq_optimal {lam v : ℝ} (hl : 0 ≤ lam) (hv : 0 < v) :
    let a := binomialDPOptimalQueryScale lam v
    (lam*(a^2-a+1/3)+v*(2*a)^2)/(1+lam) = binomialDPQueryBound lam v := by
  have hden : 1+lam ≠ 0 := by positivity
  dsimp only
  by_cases h : lam ≤ 8*v
  · rw [binomialDPOptimalQueryScale_low hl hv h, binomialDPQueryBound, ite_eq_left h]
    field_simp
    ring
  · rw [binomialDPOptimalQueryScale_high hl hv (le_of_not_ge h),
      binomialDPQueryBound, ite_eq_right h]
    have h1 : lam+4*v ≠ 0 := by positivity
    have h2 : 2*lam+8*v ≠ 0 := by positivity
    field_simp
    ring

/-- A lower bound for arbitrary calibrated-query second moments and diameter.
The two odd coordinate differences supply the only geometry needed. -/
theorem binomialDPQueryBound_le {lam v a m d : ℝ}
    (hl : 0 ≤ lam) (hv : 0 < v) (hd : 0 ≤ d)
    (hm : a^2-a+1/3 ≤ m) (ha : 2*|a| ≤ d) (hb : 2*(2/3-a) ≤ d) :
    binomialDPQueryBound lam v ≤ (lam*m+v*d^2)/(1+lam) := by
  have hden : 0 < 1+lam := by positivity
  have hm' := mul_le_mul_of_nonneg_left hm hl
  have hda : 4*a^2 ≤ d^2 := by
    have hn := abs_nonneg a
    nlinarith [sq_abs a]
  have hda' := mul_le_mul_of_nonneg_left hda hv.le
  by_cases hlv : lam ≤ 8*v
  · rw [binomialDPQueryBound, ite_eq_left hlv]
    have he : (lam+4*v)/(9*(1+lam)) = ((lam+4*v)/9)/(1+lam) := by rw [div_div]
    rw [he]
    apply (div_le_div_iff_of_pos_right hden).mpr
    by_cases hac : a ≤ 1/3
    · have hdb : 4*(2/3-a)^2 ≤ d^2 := by nlinarith
      have hdb' := mul_le_mul_of_nonneg_left hdb hv.le
      have hsq := mul_nonneg (by positivity : 0 ≤ lam+4*v) (sq_nonneg (a-1/3))
      have hlin := mul_nonneg (by positivity : 0 ≤ lam+8*v) (by linarith : 0 ≤ 1/3-a)
      nlinarith
    · have hsq := mul_nonneg (by positivity : 0 ≤ lam+4*v) (sq_nonneg (a-1/3))
      have hlin := mul_nonneg (sub_nonneg.mpr hlv) (by linarith : 0 ≤ a-1/3)
      nlinarith
  · rw [binomialDPQueryBound, ite_eq_right hlv]
    have hp : 0 < lam+4*v := by positivity
    have he : lam*(lam+16*v)/(12*(lam+4*v)*(1+lam)) =
        (lam*(lam+16*v)/(12*(lam+4*v)))/(1+lam) := by rw [div_div]
    rw [he]
    apply (div_le_div_iff_of_pos_right hden).mpr
    apply (div_le_iff₀ (by positivity : 0 < 12*(lam+4*v))).mpr
    have hm'' := mul_le_mul_of_nonneg_right hm' hp.le
    have hda'' := mul_le_mul_of_nonneg_right hda' hp.le
    nlinarith [sq_nonneg (2*(lam+4*v)*a-lam)]

/-- The finite-category calibrated-query objective from `eq:binomial-query-optimum`. -/
def binomialDPQueryObjective (lam v : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  (lam * (∫ x, (binomialThreeQueryExtension q x)^2 ∂binomialThreeCenterLaw) +
    v * scalarOscillation q ^ 2) / (1+lam)

theorem binomialDPQueryObjective_odd {a : ℝ} (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (lam v : ℝ) :
    binomialDPQueryObjective lam v (binomialThreeQueryValues a) =
      (lam*(a^2-a+1/3)+v*(2*a)^2)/(1+lam) := by
  unfold binomialDPQueryObjective
  change (lam*(∫ x, (binomialThreeQuery a x)^2 ∂binomialThreeCenterLaw)+
    v*scalarOscillation (binomialThreeQueryValues a)^2)/(1+lam) = _
  rw [binomialThreeQuery_secondMoment, binomialThreeQueryValues_oscillation ha]

/-- The lower bound ranges over all four-category queries with the prescribed
score response, not only over the displayed odd family. -/
theorem binomialDPQueryObjective_lower {lam v : ℝ} (hl : 0 ≤ lam) (hv : 0 < v)
    (q : Fin 4 → ℝ)
    (hr : (∫ x, binomialThreeScoreValue x * binomialThreeQueryExtension q x
      ∂binomialThreeCenterLaw) = 1) :
    binomialDPQueryBound lam v ≤ binomialDPQueryObjective lam v q := by
  have hd := diameterLE_scalarOscillation q (Set.finite_range _).bddAbove
    (Set.finite_range _).bddBelow
  have hd0 := scalarOscillation_nonneg q (Set.finite_range _).bddAbove
    (Set.finite_range _).bddBelow
  have ha : 2*|(q 3-q 0)/2| ≤ scalarOscillation q := by
    have hh := hd 3 0
    rw [Real.norm_eq_abs] at hh
    rw [abs_div]
    norm_num
    linarith
  have hb : 2*(2/3-(q 3-q 0)/2) ≤ scalarOscillation q := by
    have hh := hd 2 1
    rw [Real.norm_eq_abs] at hh
    have he := hr
    rw [binomialThreeQueryExtension_response] at he
    linarith [le_abs_self (q 2-q 1)]
  exact binomialDPQueryBound_le hl hv hd0
    (binomialThreeQueryExtension_secondMoment_lower q hr) ha hb

/-- The exact infimum is attained in the full centered calibrated-query class. -/
theorem binomialDPQueryObjective_isLeast {lam v : ℝ} (hl : 0 ≤ lam) (hv : 0 < v) :
    IsLeast {r : ℝ | ∃ q : Fin 4 → ℝ,
      (∫ x, binomialThreeQueryExtension q x ∂binomialThreeCenterLaw) = 0 ∧
      (∫ x, binomialThreeScoreValue x * binomialThreeQueryExtension q x
        ∂binomialThreeCenterLaw) = 1 ∧
      r = binomialDPQueryObjective lam v q} (binomialDPQueryBound lam v) := by
  constructor
  · refine ⟨binomialThreeQueryValues (binomialDPOptimalQueryScale lam v), ?_, ?_, ?_⟩
    · exact binomialThreeQuery_centered _
    · exact binomialThreeQuery_response _
    · rw [binomialDPQueryObjective_odd (binomialDPOptimalQueryScale_mem hl hv),
        binomialDPQueryBound_eq_optimal hl hv]
  · rintro r ⟨q, _, hr, rfl⟩
    exact binomialDPQueryObjective_lower hl hv q hr

theorem binomialDPQueryObjective_sInf {lam v : ℝ} (hl : 0 ≤ lam) (hv : 0 < v) :
    sInf {r : ℝ | ∃ q : Fin 4 → ℝ,
      (∫ x, binomialThreeQueryExtension q x ∂binomialThreeCenterLaw) = 0 ∧
      (∫ x, binomialThreeScoreValue x * binomialThreeQueryExtension q x
        ∂binomialThreeCenterLaw) = 1 ∧
      r = binomialDPQueryObjective lam v q} = binomialDPQueryBound lam v :=
  (binomialDPQueryObjective_isLeast hl hv).csInf_eq


/-- The actual normalized bounded query used by the binomial release. -/
def binomialDPStatistic (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2)) :
    UnitDiameterStatistic ℕ (E 1) :=
  dpUnitScalarStatistic (fun x => binomialThreeQuery a x / (2*a)) Measurable.of_discrete (by
    intro x
    have hp : 0 < 2*a := by linarith [ha.1]
    rw [abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    linarith [binomialThreeQuery_abs_le ha x])

/-- The unprojected mechanism, with the source's fixed output for zero budget
or zero sample size. It is defined on every natural-number data set. -/
def binomialDPRawMechanism (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Mechanism ℕ (E 1) n :=
  dpFiniteBudgetAffineMeanMechanism (binomialDPStatistic a ha) (scalarE1 (1/2)) (2*a)
    n ε δ hε hδ

/-- `eq:binomial-private-estimator`, with a fixed admissible query parameter. -/
def binomialDPMechanism (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Mechanism ℕ (E 1) n :=
  (binomialDPRawMechanism a ha n ε δ hε hδ).postprocess
    (scalarIntervalProjection 0 1 (by norm_num))
    (scalarIntervalProjection_measurable 0 1 (by norm_num))

theorem binomialDPRawMechanism_isApproxDP (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (binomialDPRawMechanism a ha n ε δ hε hδ) ε δ :=
  dpFiniteBudgetAffineMeanMechanism_isApproxDP _ _ _ _ hε hδ

theorem binomialDPMechanism_isApproxDP (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (binomialDPMechanism a ha n ε δ hε hδ) ε δ :=
  IsApproxDP.postprocess _ (binomialDPRawMechanism_isApproxDP a ha n hε hδ) _ _

theorem binomialDPStatistic_scaled_mean (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (P : Measure ℕ) :
    (2*a) • (∫ x, (binomialDPStatistic a ha).toFun x ∂P) =
      scalarE1 (∫ x, binomialThreeQuery a x ∂P) := by
  have hp : 2*a ≠ 0 := by linarith [ha.1]
  have ha0 : a ≠ 0 := by linarith [ha.1]
  rw [binomialDPStatistic, dpUnitScalarStatistic_mean, integral_div]
  unfold scalarE1
  rw [smul_smul]
  congr 1
  field_simp

theorem binomialDPStatistic_scaled_variance (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (P : Measure ℕ) [IsProbabilityMeasure P] :
    (2*a)^2 * Matrix.trace (statisticCovarianceMatrix (binomialDPStatistic a ha) P) =
      variance (binomialThreeQuery a) P := by
  have hp : 2*a ≠ 0 := by linarith [ha.1]
  have ha0 : a ≠ 0 := by linarith [ha.1]
  rw [binomialDPStatistic, dpUnitScalarStatistic_trace]
  simp_rw [div_eq_mul_inv]
  rw [variance_mul_const]
  field_simp

/-- The actual raw output law is the source's empirical query plus
independent calibrated finite-budget noise in the original parameter units. -/
theorem binomialDPRawMechanism_release_law (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) (S : Dataset ℕ n) :
    (binomialDPRawMechanism a ha n ε δ hε hδ).kernel S =
      (dpFiniteBudgetNormalizedNoise ε δ hε hδ).law.map
        (fun z => scalarE1 (1/2 + (n : ℝ)⁻¹ * ∑ i, binomialThreeQuery a (S i)) +
          (2*a/dpTau n ε δ) • z) := by
  have ha0 : a ≠ 0 := by linarith [ha.1]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold binomialDPRawMechanism dpFiniteBudgetAffineMeanMechanism
  rw [Mechanism.postprocess_apply, dpFiniteBudgetMeanMechanism_of_positive_scale _ hn hε hδ hγ,
    FiniteDimensionalCenteredNoise.mechanism_apply,
    FiniteDimensionalCenteredNoise.noiseKernel_apply,
    FiniteDimensionalCenteredNoise.translatedLaw,
    FiniteDimensionalCenteredNoise.scaledNoise_law,
    FiniteDimensionalCenteredNoise.scaledLaw]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  apply PiLp.ext
  intro i
  fin_cases i
  simp [Function.comp_def, empiricalMean, binomialDPStatistic, dpUnitScalarStatistic,
    scalarE1, EuclideanSpace.basisFun_apply, ← Finset.sum_div]
  field_simp
  ring

/-- The projected output is exactly the source's clipped noisy empirical query. -/
theorem binomialDPMechanism_release_law (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) (S : Dataset ℕ n) :
    (binomialDPMechanism a ha n ε δ hε hδ).kernel S =
      (dpFiniteBudgetNormalizedNoise ε δ hε hδ).law.map
        (fun z => scalarIntervalProjection 0 1 (by norm_num)
          (scalarE1 (1/2 + (n : ℝ)⁻¹ * ∑ i, binomialThreeQuery a (S i)) +
            (2*a/dpTau n ε δ) • z)) := by
  rw [binomialDPMechanism, Mechanism.postprocess_apply,
    binomialDPRawMechanism_release_law a ha hn hε hδ hγ S,
    Measure.map_map (scalarIntervalProjection_measurable 0 1 (by norm_num)) (by fun_prop)]
  rfl

/-- The finite zero-budget and empty-sample branches release the fixed center. -/
theorem binomialDPRawMechanism_fallback (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hz : n = 0 ∨ dpGamma ε δ = 0) :
    binomialDPRawMechanism a ha n ε δ hε hδ =
      Mechanism.deterministic (fun _ => scalarE1 (1/2)) measurable_const := by
  apply Mechanism.ext
  apply Kernel.ext
  intro S
  unfold binomialDPRawMechanism dpFiniteBudgetAffineMeanMechanism dpFiniteBudgetMeanMechanism
  rw [ite_eq_left hz, Mechanism.postprocess_apply, Mechanism.deterministic_apply]
  simp [Mechanism.deterministic_apply]

theorem binomialDPMechanism_fallback (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hz : n = 0 ∨ dpGamma ε δ = 0) :
    binomialDPMechanism a ha n ε δ hε hδ =
      Mechanism.deterministic (fun _ => scalarE1 (1/2)) measurable_const := by
  apply Mechanism.ext
  apply Kernel.ext
  intro S
  rw [binomialDPMechanism, binomialDPRawMechanism_fallback a ha n hε hδ hz,
    Mechanism.postprocess_apply, Mechanism.deterministic_apply]
  simp only [Measure.map_dirac,
    scalarIntervalProjection_eq_self 0 1 (by norm_num) (by norm_num : (1/2 : ℝ) ∈ Icc 0 1)]

/-- Exact risk under the actual Binomial(3,p) iid law: sampling variance,
finite-budget noise, and the source's cubic bias. -/
theorem binomialDPRawMechanism_squaredRisk (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (p : Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (binomialDPRawMechanism a ha n ε δ hε hδ)
      (iidLaw (binomial 3 p) n)
      (fun z => ENNReal.ofReal (‖z-scalarE1 p.val‖^2)) =
      ENNReal.ofReal (variance (binomialThreeQuery a) (binomial 3 p) / n +
        4*a^2*(dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ)^2 +
        (8*a-4)^2*(p.val-1/2)^6) := by
  rw [binomialDPRawMechanism, dpFiniteBudgetAffineMeanMechanism_squaredRisk _ _ _ _ _ hn hε hδ hγ,
    binomialDPStatistic_scaled_variance, binomialDPStatistic_scaled_mean, binomialThreeQuery_mean]
  congr 1
  have he : scalarE1 p.val - scalarE1 (1/2) -
      scalarE1 ((p.val-1/2)+(8*a-4)*(p.val-1/2)^3) =
        scalarE1 (-((8*a-4)*(p.val-1/2)^3)) := by
    unfold scalarE1
    rw [← sub_smul, ← sub_smul]
    congr 1
    ring
  rw [he]
  simp only [scalarE1, norm_smul, Real.norm_eq_abs,
    (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0, mul_one, sq_abs]
  ring

/-- Projection onto the parameter interval preserves privacy and does not
increase the actual risk. -/
theorem binomialDPMechanism_squaredRisk_le (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (p : Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (binomialDPMechanism a ha n ε δ hε hδ)
      (iidLaw (binomial 3 p) n)
      (fun z => ENNReal.ofReal (‖z-scalarE1 p.val‖^2)) ≤
      ENNReal.ofReal (variance (binomialThreeQuery a) (binomial 3 p) / n +
        4*a^2*(dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ)^2 +
        (8*a-4)^2*(p.val-1/2)^6) := by
  rw [← binomialDPRawMechanism_squaredRisk a ha p hn hε hδ hγ]
  exact mechanismRisk_scalarIntervalProjection_le _ _ 0 1 p.val (by norm_num)
    p.property

/-- The source's complete query-class optimum at every privacy share. -/
theorem binomialDPQuery_minimum {lam κ : ℝ} (hl : 0 ≤ lam) (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) :
    sInf {r : ℝ | ∃ q : Fin 4 → ℝ,
      (∫ x, binomialThreeQueryExtension q x ∂binomialThreeCenterLaw) = 0 ∧
      (∫ x, binomialThreeScoreValue x * binomialThreeQueryExtension q x
        ∂binomialThreeCenterLaw) = 1 ∧
      r = binomialDPQueryObjective lam (scalarProfileMoment κ) q} =
        binomialDPQueryBound lam (scalarProfileMoment κ) :=
  binomialDPQueryObjective_sInf hl (scalarProfileMoment_pos hk0 hk1)

/-- Strict improvements over the sign and efficient fixed queries in the
high-ratio branch concern the query upper bound, not an equality for all kernels. -/
theorem binomialDPQueryBound_high_gaps {lam v : ℝ} (hv : 0 < v) (h : 8*v < lam) :
    (lam+4*v)/(9*(1+lam))-binomialDPQueryBound lam v =
      (lam-8*v)^2/(36*(lam+4*v)*(1+lam)) ∧
    (lam/12+v)/(1+lam)-binomialDPQueryBound lam v =
      4*v^2/((lam+4*v)*(1+lam)) := by
  have hl : 0 < lam := by linarith
  have h1 : lam+4*v ≠ 0 := by positivity
  have h2 : 1+lam ≠ 0 := by positivity
  rw [binomialDPQueryBound, ite_eq_right (not_le.mpr h)]
  constructor <;> field_simp <;> ring

theorem binomialDPQueryBound_strict_improvement {lam v : ℝ} (hv : 0 < v) (h : 8*v < lam) :
    binomialDPQueryBound lam v < (lam+4*v)/(9*(1+lam)) ∧
    binomialDPQueryBound lam v < (lam/12+v)/(1+lam) := by
  have hl : 0 < lam := by linarith
  obtain ⟨h1, h2⟩ := binomialDPQueryBound_high_gaps hv h
  have hp : 0 < (lam-8*v)^2/(36*(lam+4*v)*(1+lam)) := by
    exact div_pos (sq_pos_of_pos (sub_pos.mpr h)) (by positivity)
  have hp2 : 0 < 4*v^2/((lam+4*v)*(1+lam)) := by positivity
  constructor <;> linarith

theorem binomialDPQueryBound_zero {v : ℝ} (hv : 0 < v) :
    binomialDPQueryBound 0 v = 4*v/9 := by
  rw [binomialDPQueryBound, ite_eq_left (by positivity)]
  ring

/-- The fully specified source estimator chooses its query only from the
limiting privacy coordinates, before observing any data. -/
def binomialDPOptimalMechanism (lam κ : ℝ) (hl : 0 ≤ lam) (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Mechanism ℕ (E 1) n :=
  binomialDPMechanism (binomialDPOptimalQueryScale lam (scalarProfileMoment κ))
    (binomialDPOptimalQueryScale_mem hl (scalarProfileMoment_pos hk0 hk1)) n ε δ hε hδ

theorem binomialDPOptimalMechanism_isApproxDP (lam κ : ℝ)
    (hl : 0 ≤ lam) (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (binomialDPOptimalMechanism lam κ hl hk0 hk1 n ε δ hε hδ) ε δ :=
  binomialDPMechanism_isApproxDP _ _ _ hε hδ

end FormalDP
