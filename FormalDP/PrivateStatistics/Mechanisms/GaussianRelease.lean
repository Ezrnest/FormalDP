import FormalDP.Probability.IID
import FormalDP.Probability.Datasets
import FormalDP.Probability.BoundedStatistics
import FormalDP.Privacy.ZCDP
import FormalDP.Privacy.ApproximateDP
import FormalDP.Privacy.Gaussian
import FormalDP.Privacy.GDP.Gaussian
import FormalDP.Statistics.Scores.Moments.SecondMoment
import FormalDP.Probability.Gaussian
import FormalDP.Statistics.Decision.Risk
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.CharacteristicFunction
import FormalDP.LinearAlgebra.Factorization

/-!
# PrivateStatistics / Mechanisms / GaussianRelease

Record transformations and Gaussian noise produce private empirical-mean estimators.
-/


section

/-! Deterministic recordwise experiment embeddings preserve replacement privacy. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {n : ℕ}

/-- Apply one fixed observation map to every record before running the mechanism. -/
def Mechanism.mapRecords (M : Mechanism X Z n) (f : Y → X) (hf : Measurable f) : Mechanism Y Z n where
  kernel := M.kernel.comap (fun S i => f (S i)) (by fun_prop)
  markov := inferInstance

/-- Injectivity is unnecessary: an adjacent pair may map to equal datasets. -/
theorem Mechanism.mapRecords_isZCDP (M : Mechanism X Z n) (f : Y → X) (hf : Measurable f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) : IsZCDP (M.mapRecords f hf) ρ := by
  intro S T hST a
  change renyiDivergence a (M.kernel (fun i => f (S i))) (M.kernel (fun i => f (T i))) ≤ _
  apply (isZCDP_iff_atMostOneChange M ρ hρ).mp hM
  intro i j hi hj
  apply (atMostOneChange_iff S T).mpr (Or.inr hST)
  · exact fun h => hi (congrArg f h)
  · exact fun h => hj (congrArg f h)

/-- Recordwise preprocessing preserves event-wise approximate DP.  Distinct
record values may collapse under `f`, so the proof uses the reflexive
`AtMostOneChange` formulation of approximate DP rather than trying to show
that every mapped adjacent pair is still strictly adjacent. -/
theorem Mechanism.mapRecords_isApproxDP (M : Mechanism X Z n) (f : Y → X)
    (hf : Measurable f) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    IsApproxDP (M.mapRecords f hf) ε δ := by
  intro S T hST A hA
  change M.kernel (fun i => f (S i)) A ≤
    approxDPFactor ε * M.kernel (fun i => f (T i)) A +
      approxDPDefect δ
  have hM' := (isApproxDP_iff_atMostOneChange M hε hδ).mp hM
  apply hM' _ _ ?_ A hA
  intro i j hi hj
  have hi' : S i ≠ T i := fun h => hi (congrArg f h)
  have hj' : S j ≠ T j := fun h => hj (congrArg f h)
  exact ((atMostOneChange_iff S T).mpr (Or.inr hST)) i j hi' hj'

/-- Recordwise preprocessing preserves GDP even when distinct records collapse. -/
theorem Mechanism.mapRecords_isGDP (M : Mechanism X Z n) (f : Y → X) (hf : Measurable f)
    {μ : ℝ} (hM : IsGDP M μ) : IsGDP (M.mapRecords f hf) μ := by
  intro S T hST a ha
  apply (isGDP_iff_atMostOneChange M μ).mp hM _ _ _ a ha
  intro i j hi hj
  apply (atMostOneChange_iff S T).mpr (Or.inr hST)
  · exact fun h => hi (congrArg f h)
  · exact fun h => hj (congrArg f h)

/-- The actual iid dataset distribution commutes with recordwise pushforward. -/
theorem iidLaw_mapRecords (P : Measure Y) [IsProbabilityMeasure P] (f : Y → X) (hf : Measurable f) (n : ℕ) :
    (iidLaw P n).map (fun S i => f (S i)) = iidLaw (P.map f) n := by
  haveI : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact Measure.pi_map_pi (fun _ => hf.aemeasurable)

/-- Exact output law for the embedded experiment, before taking any risk. -/
theorem Mechanism.mapRecords_iidLaw (M : Mechanism X Z n) (P : Measure Y) [IsProbabilityMeasure P]
    (f : Y → X) (hf : Measurable f) :
    (M.mapRecords f hf).kernel ∘ₘ iidLaw P n = M.kernel ∘ₘ iidLaw (P.map f) n := by
  rw [← iidLaw_mapRecords P f hf n]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (M.kernel.measurable_coe hB) (by fun_prop)]
  rfl

end FormalDP
end

end

section

/-! The private Gaussian empirical mean in `eq:moment-map-inverse-estimator`.
The inverse-map estimator's accuracy and regularity remain separate obligations. -/
noncomputable section
open MeasureTheory
open scoped NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- Exact equality with the manuscript variance, using τ = n sqrt ρ. -/
theorem empiricalGaussian_variance_eq (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (n : ℝ)⁻¹ ^ 2 / (2 * ρ) = 1 / (2 * ((n : ℝ) * Real.sqrt ρ) ^ 2) := by
  rw [mul_pow, Real.sq_sqrt hρ]
  simp only [div_eq_mul_inv, mul_inv, inv_pow, one_mul]
  ring

/-- Actual Gaussian release of the empirical mean at the paper's variance. -/
def gaussianEmpiricalMean (Φ : UnitDiameterStatistic X (E d)) (n : ℕ) (ρ : ℝ) : Mechanism X (E d) n :=
  gaussianMechanism (empiricalMean Φ n) (empiricalMean_measurable Φ n)
    (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ) ^ 2)))

theorem gaussianEmpiricalMean_isZCDP (Φ : UnitDiameterStatistic X (E d)) (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    IsZCDP (gaussianEmpiricalMean Φ n ρ) ρ := by
  unfold gaussianEmpiricalMean
  rw [← empiricalGaussian_variance_eq n ρ hρ.le]
  apply isZCDP_gaussian_calibrated _ _ _ _ (inv_nonneg.mpr (Nat.cast_nonneg n)) hρ
  intro S T hST
  exact empiricalMean_adjacent_sensitivity Φ hST

theorem gaussianEmpiricalMean_apply (Φ : UnitDiameterStatistic X (E d)) (n : ℕ) (ρ : ℝ)
    (S : Dataset X n) :
    (gaussianEmpiricalMean Φ n ρ).kernel S = coordinateGaussian (empiricalMean Φ n S)
      (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ) ^ 2))) :=
  gaussianMechanism_apply _ _ _ S

/-- The paper's existing variance at ρ=μ²/2 is exactly the GDP calibration. -/
theorem empiricalGaussian_variance_gdp (n : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt (μ ^ 2 / 2)) ^ 2)) =
      (⟨((n : ℝ)⁻¹ / μ) ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
  apply NNReal.eq
  rw [Real.toNNReal_of_nonneg (by positivity)]
  change 1 / (2 * ((n : ℝ) * Real.sqrt (μ ^ 2 / 2)) ^ 2) = ((n : ℝ)⁻¹ / μ) ^ 2
  rw [← empiricalGaussian_variance_eq n (μ ^ 2 / 2) (by positivity)]
  simp only [div_pow]
  congr 1
  ring

/-- The same empirical-mean release used in the zCDP upper bound is μ-GDP.
The empty dataset is included; no positive sample-size assumption is added. -/
theorem gaussianEmpiricalMean_isGDP (Φ : UnitDiameterStatistic X (E d)) (n : ℕ)
    (μ : ℝ) (hμ : 0 < μ) : IsGDP (gaussianEmpiricalMean Φ n (μ ^ 2 / 2)) μ := by
  unfold gaussianEmpiricalMean
  rw [empiricalGaussian_variance_gdp n μ hμ]
  apply isGDP_gaussianMechanism_calibrated _ _ _ _ (by positivity) hμ
  intro S T hST
  exact empiricalMean_adjacent_sensitivity Φ hST.symm

/-- GDP calibration in the paper's original positive zCDP budget parameter. -/
theorem gaussianEmpiricalMean_isGDP_sqrt (Φ : UnitDiameterStatistic X (E d)) (n : ℕ)
    (ρ : ℝ) (hρ : 0 < ρ) : IsGDP (gaussianEmpiricalMean Φ n ρ) (Real.sqrt (2 * ρ)) := by
  have hh := gaussianEmpiricalMean_isGDP Φ n (Real.sqrt (2 * ρ)) (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ ρ (by norm_num : (2 : ℝ) ≠ 0)] at hh
  exact hh

/-- Every measurable inverse, projection, or target readout retains the GDP budget. -/
theorem gaussianEmpiricalMean_postprocess_isGDP {Y : Type*} [MeasurableSpace Y]
    (Φ : UnitDiameterStatistic X (E d)) (n : ℕ) (μ : ℝ) (hμ : 0 < μ)
    (F : E d → Y) (hF : Measurable F) :
    IsGDP ((gaussianEmpiricalMean Φ n (μ ^ 2 / 2)).postprocess F hF) μ :=
  (gaussianEmpiricalMean_isGDP Φ n μ hμ).postprocess _ F hF

/-- Any proved-measurable inversion or projection preserves the release's privacy budget. -/
theorem gaussianEmpiricalMean_postprocess_isZCDP {Y : Type*} [MeasurableSpace Y]
    (Φ : UnitDiameterStatistic X (E d)) (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (F : E d → Y) (hF : Measurable F) :
    IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hF) ρ :=
  (gaussianEmpiricalMean_isZCDP Φ n ρ hρ).postprocess _ F hF
end FormalDP
end

end

section

/-! The actual joint experiment and marginal noise law of a Gaussian statistic release. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

omit [IsProbabilityMeasure P] in
/-- The released law is exactly the pushforward of the actual iid sample and independent
Gaussian noise, rather than a surrogate experiment. -/
theorem iidOutputLaw_gaussianMechanism (n : ℕ) (f : Dataset X n → E p)
    (hf : Measurable f) (v : ℝ≥0) :
    iidOutputLaw (gaussianMechanism f hf v) P =
      ((iidLaw P n).prod (coordinateGaussian (0 : E p) v)).map
        (fun z => f z.1 + z.2) := by
  ext A hA
  rw [iidOutputLaw_event _ _ A hA,
    Measure.map_apply (by fun_prop) hA,
    Measure.prod_apply ((by fun_prop : Measurable (fun z : Dataset X n × E p => f z.1 + z.2)) hA)]
  apply lintegral_congr
  intro S
  rw [gaussianMechanism_apply, coordinateGaussian_eq_add_noise,
    Measure.map_apply (by fun_prop) hA]
  rfl

/-- Centered output noise of the empirical Gaussian release. -/
def centeredReleaseLaw (Φ : UnitDiameterStatistic X (E p)) (P : Measure X) (n : ℕ) (v : ℝ≥0) : Measure (E p) :=
  ((iidLaw P n).prod (coordinateGaussian (0 : E p) v)).map
    (fun z => empiricalMean Φ n z.1 - (∫ x, Φ.toFun x ∂P) + z.2)

instance centeredReleaseLaw_isProbability (Φ : UnitDiameterStatistic X (E p)) (n : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (centeredReleaseLaw Φ P n v) := by
  unfold centeredReleaseLaw
  refine (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  have hm := empiricalMean_measurable Φ n
  fun_prop

omit [IsProbabilityMeasure P] in
/-- Centering the actual output law gives the declared release-noise law. -/
theorem centeredReleaseLaw_eq_centered_output (Φ : UnitDiameterStatistic X (E p)) (n : ℕ) (v : ℝ≥0) :
    centeredReleaseLaw Φ P n v =
      (iidOutputLaw (gaussianMechanism (empiricalMean Φ n) (empiricalMean_measurable Φ n) v) P).map
        (fun y => y - ∫ x, Φ.toFun x ∂P) := by
  rw [iidOutputLaw_gaussianMechanism, Measure.map_map (by fun_prop) (by
    have hm := empiricalMean_measurable Φ n
    fun_prop)]
  unfold centeredReleaseLaw
  congr 1
  funext z
  dsimp
  abel

/-- All finite moments of the actual combined noise exist. -/
theorem centeredReleaseLaw_memLp (Φ : UnitDiameterStatistic X (E p)) (n : ℕ) (v : ℝ≥0)
    (q : ℝ≥0∞) (hq : q ≠ ∞) : MemLp (fun z : E p => z) q (centeredReleaseLaw Φ P n v) := by
  have hS := (empiricalNoise_memLp (P := P) Φ n q).comp_fst (coordinateGaussian (0 : E p) v)
  have hG := (coordinateGaussian_memLp (0 : E p) v q hq).comp_snd (iidLaw P n)
  rw [centeredReleaseLaw, memLp_map_measure_iff (by fun_prop) (by
    have hm := empiricalMean_measurable Φ n
    fun_prop)]
  exact hS.add hG

/-- A product-law sum has the usual power-moment bound. This bound itself does not
need centering or independence beyond the stated marginal product representation. -/
theorem integral_prod_norm_add_pow_le {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure D) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : A → E p) (g : D → E p) (k : ℕ)
    (hf : MemLp f k μ) (hg : MemLp g k ν) :
    (∫ z, ‖f z.1 + g z.2‖ ^ k ∂μ.prod ν) ≤
      2 ^ (k - 1) * ((∫ x, ‖f x‖ ^ k ∂μ) + (∫ y, ‖g y‖ ^ k ∂ν)) := by
  have hF := hf.comp_fst ν
  have hG := hg.comp_snd μ
  have hsum : Integrable (fun z : A × D => ‖f z.1‖ ^ k + ‖g z.2‖ ^ k) (μ.prod ν) :=
    hF.integrable_norm_pow'.add hG.integrable_norm_pow'
  have hb := integral_mono (hF.add hG).integrable_norm_pow'
    (hsum.const_mul (2 ^ (k - 1) : ℝ)) (fun z =>
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) k).trans
        (add_pow_le (norm_nonneg _) (norm_nonneg _) k))
  rw [integral_const_mul, integral_add hF.integrable_norm_pow' hG.integrable_norm_pow',
    integral_fun_fst (fun x => ‖f x‖ ^ k), integral_fun_snd (fun y => ‖g y‖ ^ k)] at hb
  simpa only [Pi.add_apply, probReal_univ, one_smul] using hb
omit [IsProbabilityMeasure P] in
/-- The actual release noise has second/fourth moments of order s and s² for
s=1/n+v, with constants uniform over the model, statistic, n>0 and v≥0. -/
theorem centeredReleaseLaw_second_fourth_moments :
    ∃ C₂ C₄ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₄ ∧
      ∀ (P : Measure X), IsProbabilityMeasure P → ∀ (Φ : UnitDiameterStatistic X (E p)) (n : ℕ), 0 < n → ∀ v : ℝ≥0,
        (∫ z, ‖z‖ ^ 2 ∂centeredReleaseLaw Φ P n v) ≤ C₂ * ((n : ℝ)⁻¹ + v) ∧
        (∫ z, ‖z‖ ^ 4 ∂centeredReleaseLaw Φ P n v) ≤ C₄ * ((n : ℝ)⁻¹ + v) ^ 2 := by
  obtain ⟨G₂, G₄, hG₂, hG₄, hG⟩ := coordinateGaussian_second_fourth_moments (p := p)
  refine ⟨2 * ((p : ℝ) + G₂), 8 * (3 * (p : ℝ) ^ 2 + G₄), by positivity, by positivity, ?_⟩
  intro P hP Φ n hn v
  letI := hP
  let f := fun S => empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P
  have hi (k : ℕ) : (∫ z, ‖z‖ ^ k ∂centeredReleaseLaw Φ P n v) =
      ∫ z : Dataset X n × E p, ‖f z.1 + z.2‖ ^ k
        ∂(iidLaw P n).prod (coordinateGaussian 0 v) := by
    rw [centeredReleaseLaw, integral_map (by
      have hm := empiricalMean_measurable Φ n
      fun_prop) (by fun_prop)]
  have hb2 := integral_prod_norm_add_pow_le (iidLaw P n) (coordinateGaussian (0 : E p) v)
    f id 2 (empiricalNoise_memLp Φ n 2) (coordinateGaussian_memLp 0 v 2 (by norm_num))
  have hb4 := integral_prod_norm_add_pow_le (iidLaw P n) (coordinateGaussian (0 : E p) v)
    f id 4 (empiricalNoise_memLp Φ n 4) (coordinateGaussian_memLp 0 v 4 (by norm_num))
  have hsample := empiricalNoise_second_fourth_moments (P := P) Φ hn
  obtain ⟨_, _, hg2, hg4⟩ := hG v
  simp only [id_eq, show (2 : ℝ) ^ (2 - 1 : ℕ) = 2 by norm_num,
    show (2 : ℝ) ^ (4 - 1 : ℕ) = 8 by norm_num, hg2, hg4] at hb2 hb4
  rw [hi 2, hi 4]
  have hn0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hv0 : 0 ≤ (v : ℝ) := NNReal.coe_nonneg v
  constructor
  · dsimp [f] at hb2
    nlinarith [hsample.1, mul_nonneg (Nat.cast_nonneg p) hv0, mul_nonneg hG₂ hn0]
  · have hs1 : (n : ℝ)⁻¹ ^ 2 ≤ ((n : ℝ)⁻¹ + v) ^ 2 := by nlinarith
    have hs2 : (v : ℝ) ^ 2 ≤ ((n : ℝ)⁻¹ + v) ^ 2 := by nlinarith
    have hm1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 3 * (p : ℝ) ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hs2 hG₄
    dsimp [f] at hb4
    nlinarith [hsample.2]
/-- The actual Gaussian empirical output has every finite moment, before centering. -/
theorem gaussianOutput_memLp (Φ : UnitDiameterStatistic X (E p)) (n : ℕ) (v : ℝ≥0)
    (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp (fun y : E p => y) q
      (iidOutputLaw (gaussianMechanism (empiricalMean Φ n) (empiricalMean_measurable Φ n) v) P) := by
  have h := centeredReleaseLaw_memLp (P := P) Φ n v q hq
  rw [centeredReleaseLaw_eq_centered_output] at h
  have hc := (h.comp_of_map (by fun_prop)).add (memLp_const (∫ x, Φ.toFun x ∂P))
  convert! hc using 1
  funext y
  simp
end FormalDP
end

end

section

/-! Uniform concentration tools for actual bounded-statistic releases.
Manuscript: `lem:private-localization`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Two-sided tail bound, retaining the zero variance proxy endpoint. -/
theorem subgaussian_abs_tail {ξ : X → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF ξ c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {x | t ≤ |ξ x|} ≤ 2 * Real.exp (-t^2 / (2 * (c : ℝ))) := by
  have he : {x | t ≤ |ξ x|} = {x | t ≤ ξ x} ∪ {x | t ≤ -ξ x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  rw [he]
  exact (measureReal_union_le _ _).trans (by
    have hh := add_le_add (h.measure_ge_le ht) (h.neg.measure_ge_le ht)
    simpa only [Pi.neg_apply, ← two_mul] using hh)

/-- Bounded centered observations give a sub-Gaussian actual iid mean. -/
theorem iid_bounded_centered_mean_subgaussian (ξ : X → ℝ) (hm : Measurable ξ)
    (hb : ∀ x, ‖ξ x‖ ≤ 1) (hz : ∫ x, ξ x ∂P = 0) (n : ℕ) :
    HasSubgaussianMGF (fun S : Dataset X n => (n : ℝ)⁻¹ * ∑ i : Fin n, ξ (S i))
      (n : ℝ≥0)⁻¹ (iidLaw P n) := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := P) hm.aemeasurable
    (a := -1) (b := 1) (ae_of_all _ (fun x => by
      have hh := hb x
      rw [Real.norm_eq_abs, abs_le] at hh
      exact hh))
  rw [hz] at h
  have hp : ((‖(1 : ℝ) - (-1)‖₊ / 2)^2 : ℝ≥0) = 1 := by
    apply NNReal.eq; norm_num
  have hξ : HasSubgaussianMGF ξ 1 P := by simpa only [hp, sub_zero] using h
  have hi : iIndepFun (fun i : Fin n => fun S : Dataset X n => ξ (S i)) (iidLaw P n) :=
    iIndepFun_pi (fun _ => hm.aemeasurable)
  have hl (i : Fin n) : HasSubgaussianMGF (fun S : Dataset X n => ξ (S i)) 1 (iidLaw P n) := by
    have he : HasSubgaussianMGF ξ 1 ((iidLaw P n).map (fun S => S i)) := by
      rw [iidLaw_coordinate]; exact hξ
    exact HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable he
  have hs := (HasSubgaussianMGF.sum_of_iIndepFun hi (s := Finset.univ)
    (c := fun _ => 1) (fun i _ => hl i)).const_mul (n : ℝ)⁻¹
  convert hs using 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  apply NNReal.eq
  change (n : ℝ)⁻¹ = (n : ℝ)⁻¹ ^ 2 * (n : ℝ)
  by_cases hn : n = 0
  · simp [hn]
  · have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

/-- The actual centered scalar Gaussian has its variance as sub-Gaussian proxy. -/
theorem gaussianReal_zero_subgaussian (v : ℝ≥0) :
    HasSubgaussianMGF (fun x : ℝ => x) v (gaussianReal 0 v) := by
  refine ⟨fun t => integrable_exp_mul_gaussianReal t, ?_⟩
  intro t
  rw [mgf_fun_id_gaussianReal]
  simp

/-- Each coordinate of the actual centered empirical mean has proxy 1/n,
uniformly over all probability laws and all diameter-one statistics. -/
theorem empiricalNoise_coordinate_subgaussian {p : ℕ} (Φ : UnitDiameterStatistic X (E p))
    {n : ℕ} (hn : 0 < n) (j : Fin p) :
    HasSubgaussianMGF (fun S => (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P) j)
      (n : ℝ≥0)⁻¹ (iidLaw P n) := by
  let ξ : X → ℝ := fun x => (centeredStatistic Φ P x) j
  have hm : Measurable ξ := by
    have hΦ := Φ.measurable_toFun
    dsimp [ξ, centeredStatistic]
    fun_prop
  have hb (x : X) : ‖ξ x‖ ≤ 1 :=
    (PiLp.norm_apply_le (centeredStatistic Φ P x) j).trans (statistic_sub_mean_norm_le Φ x)
  have hz : (∫ x, ξ x ∂P) = 0 := by
    have he := integral_inner (𝕜 := ℝ) ((centeredStatistic_memLp (μ := P) Φ).integrable (by norm_num))
      (EuclideanSpace.basisFun (Fin p) ℝ j)
    simpa only [ξ, EuclideanSpace.basisFun_inner, centeredStatistic_integral, inner_zero_right] using he
  have hcoord (S : Dataset X n) : (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P) j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ξ (S i) := by
    have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hs : (∑ i : Fin n, Φ.toFun (S i)).ofLp j = ∑ i : Fin n, (Φ.toFun (S i)).ofLp j := by
      change ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)) (∑ i : Fin n, Φ.toFun (S i))) j = _
      rw [map_sum]
      simp only [Finset.sum_apply, PiLp.continuousLinearEquiv_apply]
    simp only [empiricalMean, ξ, centeredStatistic, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hs, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [hcoord]
  exact iid_bounded_centered_mean_subgaussian ξ hm hb hz n

/-- Coordinate marginals of the mechanism's actual Gaussian law have proxy v. -/
theorem coordinateGaussian_coordinate_subgaussian {p : ℕ} (v : ℝ≥0) (j : Fin p) :
    HasSubgaussianMGF (fun z : E p => z j) v (coordinateGaussian 0 v) := by
  have he : (coordinateGaussian (0 : E p) v).map (fun z => z j) = gaussianReal 0 v := by
    rw [coordinateGaussian, Measure.map_map (by fun_prop) (euclideanCoordinateEquiv p).measurable]
    exact (measurePreserving_eval (fun _ : Fin p => gaussianReal 0 v) j).map_eq
  have hh : HasSubgaussianMGF (fun x : ℝ => x) v
      ((coordinateGaussian (0 : E p) v).map (fun z => z j)) := by
    rw [he]; exact gaussianReal_zero_subgaussian v
  exact HasSubgaussianMGF.of_map (by fun_prop) hh

/-- A positive Euclidean deviation forces one coordinate deviation, including
zero-dimensional spaces without a separate division-by-zero convention. -/
theorem exists_coordinate_large_of_norm {p : ℕ} (z : E p) {t : ℝ}
    (ht : 0 < t) (hz : t ≤ ‖z‖) :
    ∃ j : Fin p, t / ((p : ℝ) + 1) ≤ |z j| := by
  by_contra hn
  push Not at hn
  let b := t / ((p : ℝ) + 1)
  have hb : 0 < b := div_pos ht (by positivity)
  have hcoord (j : Fin p) : z j ^ 2 ≤ b ^ 2 := by
    have hh := hn j
    have ha := sq_abs (z j)
    nlinarith [abs_nonneg (z j)]
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcoord j)
  rw [← EuclideanSpace.real_norm_sq_eq] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have he : b * ((p : ℝ) + 1) = t := by dsimp [b]; field_simp
  have hp : (p : ℝ) < ((p : ℝ) + 1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have hh := mul_lt_mul_of_pos_right hp (sq_pos_of_pos hb)
  have he2 := congrArg (fun x : ℝ => x^2) he
  nlinarith [norm_nonneg z]

/-- Coordinate sub-Gaussian bounds imply one uniform Euclidean tail bound. -/
theorem vector_subgaussian_norm_tail {p : ℕ} (Z : X → E p) {c : ℝ≥0}
    (h : ∀ j, HasSubgaussianMGF (fun x => Z x j) c P) {t : ℝ} (ht : 0 < t) :
    P.real {x | t ≤ ‖Z x‖} ≤
      2 * (p : ℝ) * Real.exp (-(t / ((p : ℝ) + 1))^2 / (2 * (c : ℝ))) := by
  have hsub : {x | t ≤ ‖Z x‖} ⊆ ⋃ j : Fin p, {x | t / ((p : ℝ) + 1) ≤ |Z x j|} := by
    intro x hx
    obtain ⟨j, hj⟩ := exists_coordinate_large_of_norm (Z x) ht hx
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  calc
    _ ≤ P.real (⋃ j : Fin p, {x | t / ((p : ℝ) + 1) ≤ |Z x j|}) := measureReal_mono hsub
    _ ≤ ∑ j : Fin p, P.real {x | t / ((p : ℝ) + 1) ≤ |Z x j|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin p, 2 * Real.exp (-(t / ((p : ℝ) + 1))^2 / (2 * (c : ℝ))) :=
      Finset.sum_le_sum (fun j _ => subgaussian_abs_tail (h j) (by positivity))
    _ = _ := by simp; ring

end FormalDP
end

end

section

/-! Risk convergence from a mean-square approximation under varying laws.
The proof is the reverse triangle inequality in L² and retains the exact risk limit. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace NNReal
namespace FormalDP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}

/-- The L² representative has exactly the vector's squared-norm integral. -/
theorem toLp_vector_norm_sq (f : Ω → E p) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [hx, real_inner_self_eq_norm_sq]

/-- Reverse triangle inequality for square-root quadratic risks. -/
theorem sqrt_risk_sub_le (f g : Ω → E p) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) - Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)| ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) := by
  rw [← toLp_vector_norm_sq f hf, ← toLp_vector_norm_sq g hg,
    ← toLp_vector_norm_sq (fun x => f x - g x) (hf.sub hg)]
  simp only [Real.sqrt_sq (norm_nonneg _)]
  exact abs_norm_sub_norm_le _ _

/-- A vanishing normalized L² error transfers the exact quadratic risk limit.
The probability laws may vary arbitrarily; positivity of the scale is only eventual. -/
theorem meanSquare_risk_tendsto {ι : Type*} {l : Filter ι}
    (ν : ι → Measure Ω) (f g : ι → Ω → E p)
    (hf : ∀ i, MemLp (f i) 2 (ν i)) (hg : ∀ i, MemLp (g i) 2 (ν i))
    (s : ι → ℝ) (hs : ∀ᶠ i in l, 0 < s i) {C : ℝ}
    (hlin : Tendsto (fun i => (∫ x, ‖g i x‖ ^ 2 ∂ν i) / s i) l (𝓝 C))
    (hrem : Tendsto (fun i => (∫ x, ‖f i x - g i x‖ ^ 2 ∂ν i) / s i) l (𝓝 0)) :
    Tendsto (fun i => (∫ x, ‖f i x‖ ^ 2 ∂ν i) / s i) l (𝓝 C) := by
  have hd : Tendsto (fun i =>
      Real.sqrt ((∫ x, ‖f i x‖ ^ 2 ∂ν i) / s i) -
        Real.sqrt ((∫ x, ‖g i x‖ ^ 2 ∂ν i) / s i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [Real.sqrt_zero] using hrem.sqrt)
    · filter_upwards [hs] with i hi
      rw [Real.norm_eq_abs, Real.sqrt_div (integral_nonneg (fun x => sq_nonneg _)),
        Real.sqrt_div (integral_nonneg (fun x => sq_nonneg _)),
        Real.sqrt_div (integral_nonneg (fun x => sq_nonneg _)), ← sub_div, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (sqrt_risk_sub_le (f i) (g i) (hf i) (hg i))
        (Real.sqrt_nonneg _)
  have ha := hd.add hlin.sqrt
  have hh := (ha.pow 2).sub (hlin.sqrt.pow 2)
  have ht := hh.add hlin
  simp only [zero_add, sub_self, zero_add] at ht
  apply ht.congr'
  filter_upwards [hs] with i hi
  rw [sub_add_cancel, Real.sq_sqrt (div_nonneg (integral_nonneg (fun x => sq_nonneg _)) hi.le),
    Real.sq_sqrt (div_nonneg (integral_nonneg (fun x => sq_nonneg _)) hi.le)]
  ring
/-- Fixed linear loss factors preserve a negligible normalized mean-square error. -/
theorem meanSquare_linearMap_tendsto_zero {ι : Type*} {l : Filter ι}
    (ν : ι → Measure Ω) (f : ι → Ω → E p) (hf : ∀ i, MemLp (f i) 2 (ν i))
    (R : E p →L[ℝ] E p) (s : ι → ℝ) (hs : ∀ᶠ i in l, 0 < s i)
    (hrem : Tendsto (fun i => (∫ x, ‖f i x‖ ^ 2 ∂ν i) / s i) l (𝓝 0)) :
    Tendsto (fun i => (∫ x, ‖R (f i x)‖ ^ 2 ∂ν i) / s i) l (𝓝 0) := by
  apply squeeze_zero' (g := fun i => ‖R‖ ^ 2 * ((∫ x, ‖f i x‖ ^ 2 ∂ν i) / s i))
  · filter_upwards [hs] with i hi
    exact div_nonneg (integral_nonneg (fun x => sq_nonneg _)) hi.le
  · filter_upwards [hs] with i hi
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hi.le
    rw [← integral_const_mul]
    apply integral_mono ((hf i).continuousLinearMap_comp R).norm.integrable_sq
      ((hf i).norm.integrable_sq.const_mul _)
    intro x
    calc
      ‖R (f i x)‖ ^ 2 ≤ (‖R‖ * ‖f i x‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (R.le_opNorm _)
      _ = _ := mul_pow _ _ _
  · simpa using hrem.const_mul (‖R‖ ^ 2)

/-- A globally Lipschitz estimator preserves square integrability under finite laws. -/
theorem lipschitz_memLp_two {m : ℕ} [IsFiniteMeasure μ] {F : E p → E m} {K : ℝ≥0}
    (hF : LipschitzWith K F) (f : Ω → E p) (hf : MemLp f 2 μ) :
    MemLp (fun x => F (f x)) 2 μ := by
  have hshift : LipschitzWith K (fun y => F y - F 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_right] using hF.dist_le_mul x y
  have h := (hshift.comp_memLp (by simp) hf).add (memLp_const (F 0))
  convert! h using 1
  funext x
  simp
end FormalDP
end

end

section

/-! Characteristic functions of the actual coordinate Gaussian and empirical
Gaussian release, with the standard Borel output structure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- Exact characteristic function of the mechanism's centered Gaussian noise,
including variance zero and dimension zero. -/
theorem charFun_coordinateGaussian_zero (v : ℝ≥0) (t : E p) :
    charFun (coordinateGaussian (0 : E p) v) t =
      Complex.exp (- ((v : ℝ) : ℂ) * (‖t‖ : ℂ)^2 / 2) := by
  have he : (euclideanCoordinateEquiv p : (Fin p → ℝ) → E p) =
      fun x => ∑ i, x i • EuclideanSpace.basisFun (Fin p) ℝ i := by
    funext x
    apply PiLp.ext
    intro i
    simp [euclideanCoordinateEquiv, EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [charFun_apply, coordinateGaussian, integral_map
    (euclideanCoordinateEquiv p).measurable.aemeasurable (by fun_prop)]
  simp only [he]
  simp_rw [sum_inner, ofReal_sum, Finset.sum_mul, exp_sum,
    integral_fintype_prod_eq_prod (f := fun i x => exp (⟪x • EuclideanSpace.basisFun (Fin p) ℝ i, t⟫ * I)),
    real_inner_smul_left, mul_comm _ (⟪_, _⟫), ofReal_mul, ← charFun_apply_real,
    charFun_gaussianReal]
  simp only [PiLp.zero_apply, ofReal_zero, mul_zero, zero_mul, zero_sub]
  simp_rw [← exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  simp_rw [← ofReal_pow, ← ofReal_sum, (EuclideanSpace.basisFun (Fin p) ℝ).sum_sq_inner_right]
  ring
/-- Scaling the actual released noise is exactly the sum of the scaled sampling
law and the independently scaled coordinate Gaussian law. -/
theorem scaled_centeredReleaseLaw_eq {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (Φ : UnitDiameterStatistic X (E p))
    (n : ℕ) (v : ℝ≥0) (c : ℝ) :
    (centeredReleaseLaw Φ P n v).map (fun z => c • z) =
      (((iidLaw P n).map (fun S => c • (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P))).prod
        (coordinateGaussian (0 : E p) (NNReal.mk (c^2) (sq_nonneg c) * v))).map
          (fun z => z.1 + z.2) := by
  have hm : Measurable (empiricalMean Φ n) := empiricalMean_measurable Φ n
  have hf : Measurable (fun S => c • (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P)) := by fun_prop
  have hg : Measurable (fun z : E p => c • z) := by fun_prop
  have hscale := coordinateGaussian_map_smul (0 : E p) v c
  simp only [smul_zero] at hscale
  rw [← hscale,
    Measure.map_prod_map _ _ hf hg, Measure.map_map (by fun_prop) (hf.prodMap hg),
    centeredReleaseLaw, Measure.map_map hg (by fun_prop)]
  congr 1
  funext z
  simp [smul_add]

/-- Exact characteristic function factorization, prior to any limit. -/
theorem charFun_scaled_centeredReleaseLaw {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (Φ : UnitDiameterStatistic X (E p))
    (n : ℕ) (v : ℝ≥0) (c : ℝ) (t : E p) :
    charFun ((centeredReleaseLaw Φ P n v).map (fun z => c • z)) t =
      charFun ((iidLaw P n).map
        (fun S => c • (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P))) t *
      Complex.exp (- (((c^2 * (v : ℝ)) : ℝ) : ℂ) * (‖t‖ : ℂ)^2 / 2) := by
  have hm : Measurable (empiricalMean Φ n) := empiricalMean_measurable Φ n
  have hf : Measurable (fun S => c • (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P)) := by fun_prop
  letI : IsProbabilityMeasure ((iidLaw P n).map
      (fun S => c • (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P))) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [scaled_centeredReleaseLaw_eq, charFun_map_add_prod_eq_mul, Pi.mul_apply,
    charFun_coordinateGaussian_zero]
  rfl
end FormalDP
end

end

section

/-! Uniform exponential tails of the actual centered Gaussian release. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

/-- The actual release is controlled by its sampling and Gaussian tails, with
constants independent of the underlying probability law. -/
theorem centeredReleaseLaw_norm_tail (Φ : UnitDiameterStatistic X (E p)) {n : ℕ} (hn : 0 < n)
    (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    (centeredReleaseLaw Φ P n v).real {z | t ≤ ‖z‖} ≤
      2 * (p : ℝ) * Real.exp (-(t / 2 / ((p : ℝ) + 1))^2 / (2 * (n : ℝ)⁻¹)) +
      2 * (p : ℝ) * Real.exp (-(t / 2 / ((p : ℝ) + 1))^2 / (2 * (v : ℝ))) := by
  let Q := coordinateGaussian (0 : E p) v
  let f : Dataset X n → E p := fun S => empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P
  have hf : Measurable f := (empiricalMean_measurable Φ n).sub measurable_const
  let A : Set (Dataset X n) := {S | t / 2 ≤ ‖f S‖}
  let B : Set (E p) := {z | t / 2 ≤ ‖z‖}
  have he : (centeredReleaseLaw Φ P n v).real {z | t ≤ ‖z‖} =
      ((iidLaw P n).prod Q).real {z | t ≤ ‖f z.1 + z.2‖} := by
    have hset : MeasurableSet {z : E p | t ≤ ‖z‖} :=
      measurableSet_le measurable_const (by fun_prop)
    have hg : Measurable (fun z : Dataset X n × E p => f z.1 + z.2) :=
      (hf.comp measurable_fst).add measurable_snd
    change (((iidLaw P n).prod Q).map (fun z => f z.1 + z.2)).real {z | t ≤ ‖z‖} = _
    rw [measureReal_def, Measure.map_apply hg hset]
    rfl
  have hsub : {z : Dataset X n × E p | t ≤ ‖f z.1 + z.2‖} ⊆
      (A ×ˢ univ) ∪ (univ ×ˢ B) := by
    intro z hz
    by_cases ha : t / 2 ≤ ‖f z.1‖
    · exact Or.inl ⟨ha, mem_univ _⟩
    · right
      refine ⟨mem_univ _, ?_⟩
      change t / 2 ≤ ‖z.2‖
      have hh := norm_add_le (f z.1) z.2
      have hh' : t ≤ ‖f z.1 + z.2‖ := hz
      linarith
  have hA : ((iidLaw P n).prod Q).real (A ×ˢ univ) = (iidLaw P n).real A := by
    simp [measureReal_def, Measure.prod_prod, Q]
  have hB : ((iidLaw P n).prod Q).real (univ ×ˢ B) = Q.real B := by
    simp [measureReal_def, Measure.prod_prod]
  rw [he]
  calc
    _ ≤ ((iidLaw P n).prod Q).real ((A ×ˢ univ) ∪ (univ ×ˢ B)) := measureReal_mono hsub
    _ ≤ ((iidLaw P n).prod Q).real (A ×ˢ univ) +
        ((iidLaw P n).prod Q).real (univ ×ˢ B) := measureReal_union_le _ _
    _ = (iidLaw P n).real A + Q.real B := by rw [hA, hB]
    _ ≤ _ := by
      have hs := vector_subgaussian_norm_tail f
        (fun j => empiricalNoise_coordinate_subgaussian Φ hn j) (half_pos ht)
      have hg := vector_subgaussian_norm_tail (P := Q) (fun z : E p => z)
        (fun j => coordinateGaussian_coordinate_subgaussian v j) (half_pos ht)
      simpa only [NNReal.coe_inv, NNReal.coe_natCast] using add_le_add hs hg

/-- Uniform tail bound after the actual privacy-budget calibration. -/
theorem gaussianEmpiricalMean_noise_tail (Φ : UnitDiameterStatistic X (E p)) {n : ℕ} (hn : 0 < n)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 < t) :
    (iidOutputLaw (gaussianEmpiricalMean Φ n ρ) P).real
      {y | t ≤ ‖y - ∫ x, Φ.toFun x ∂P‖} ≤
      2 * (p : ℝ) * Real.exp (-((t / 2 / ((p : ℝ) + 1))^2 / 2) * (n : ℝ)) +
      2 * (p : ℝ) * Real.exp (-(t / 2 / ((p : ℝ) + 1))^2 * ((n : ℝ)^2 * ρ)) := by
  let v := Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2))
  have hv : (v : ℝ) = 1 / (2 * ((n : ℝ)^2 * ρ)) := by
    change (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2)) : ℝ) = _
    rw [Real.coe_toNNReal _ (by positivity), mul_pow, Real.sq_sqrt hρ.le]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hset : MeasurableSet {z : E p | t ≤ ‖z‖} := measurableSet_le measurable_const (by fun_prop)
  have he : (centeredReleaseLaw Φ P n v).real {z | t ≤ ‖z‖} =
      (iidOutputLaw (gaussianEmpiricalMean Φ n ρ) P).real
        {y | t ≤ ‖y - ∫ x, Φ.toFun x ∂P‖} := by
    have hm : Measurable (fun y : E p => y - ∫ x, Φ.toFun x ∂P) := by fun_prop
    rw [centeredReleaseLaw_eq_centered_output, measureReal_def, Measure.map_apply hm hset]
    rfl
  have hh := centeredReleaseLaw_norm_tail (P := P) Φ hn v ht
  rw [he, hv] at hh
  convert hh using 1
  congr 2 <;> field_simp

end FormalDP
end

end

section

/-! Extended quadratic risk of the actual postprocessed Gaussian estimator.
Finiteness is proved before converting the risk to a real number. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- Factoring a PSD loss gives the same covariance trace used by near-optimality. -/
theorem trace_lossFactor_covariance (R B : E p →L[ℝ] E p)
    (V : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.trace (operatorMatrix p (R.comp B) * V *
      (operatorMatrix p (R.comp B)).conjTranspose) =
    Matrix.trace (operatorMatrix p (gram R) *
      (operatorMatrix p B * V * (operatorMatrix p B).conjTranspose)) := by
  rw [operatorMatrix_comp, Matrix.conjTranspose_mul, operatorMatrix_gram]
  calc
    _ = Matrix.trace (operatorMatrix p R *
      (operatorMatrix p B * V * (operatorMatrix p B).conjTranspose) *
        (operatorMatrix p R).conjTranspose) := by congr 1; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_cycle]; rfl

/-- The actual estimator's extended risk is the finite norm-squared integral for
its loss factor. This includes singular weights, zero variance and zero samples. -/
theorem gaussianEstimator_quadraticRisk_eq {d : ℕ} {P : Measure X} [IsProbabilityMeasure P]
    (Φ : UnitDiameterStatistic X (E p)) (n : ℕ) (ρ : ℝ) {F : E p → E d} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hFm : Measurable F) (R : E d →L[ℝ] E d) (θ : E d) :
    quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hFm)
      (iidLaw P n) (gram R) θ =
      ENNReal.ofReal (∫ y, ‖R (F y - θ)‖ ^ 2 ∂iidOutputLaw (gaussianEmpiricalMean Φ n ρ) P) := by
  have hy := gaussianOutput_memLp (P := P) Φ n
    (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ) ^ 2))) 2 (by norm_num)
  have hi := (((lipschitz_memLp_two hF _ hy).sub (memLp_const θ)).continuousLinearMap_comp R).norm.integrable_sq
  rw [quadraticRisk_postprocess, mechanismRisk_iidOutputLaw _ _ (fun z => quadraticLoss (gram R) θ (F z))
    (by exact (measurable_quadraticLoss _ _).comp hFm)]
  simp only [quadraticLoss, gram_inner, real_inner_self_eq_norm_sq]
  exact (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun y => sq_nonneg _))).symm

/-- Finiteness for every PSD loss is derived from the actual output moments. -/
theorem gaussianEstimator_quadraticRisk_ne_top {d : ℕ} {P : Measure X} [IsProbabilityMeasure P]
    (Φ : UnitDiameterStatistic X (E p)) (n : ℕ) (ρ : ℝ) {F : E p → E d} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hFm : Measurable F)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) (θ : E d) :
    quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hFm) (iidLaw P n) W θ ≠ ⊤ := by
  obtain ⟨R, rfl⟩ := positiveSemidefinite_exists_gram hW
  rw [gaussianEstimator_quadraticRisk_eq Φ n ρ hF hFm R θ]
  exact ENNReal.ofReal_ne_top
end FormalDP
end

end
