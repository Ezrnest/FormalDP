import FormalDP.Papers.FiniteSample.VectorScoreExperiment
import FormalDP.Papers.FiniteSample.VectorPackingRate
import FormalDP.Papers.FiniteSample.VectorPureRate
import FormalDP.Papers.FiniteSample.VectorAdditiveRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import FormalDP.Probability.GaussianSimulation
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Comparing relative and conventional Gaussian calibrations. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace FormalDP

private theorem stdGaussian_coordinate_measurePreserving (d : ℕ) (i : Fin d) :
    MeasurePreserving (fun z : E d => z i) (stdGaussian (E d)) (gaussianReal 0 1) := by
  refine ⟨(EuclideanSpace.proj i).continuous.measurable, ?_⟩
  rw [stdGaussian_eq_coordinateGaussian]
  change ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (euclideanCoordinateEquiv d)).map
    (fun z : E d => z i) = _
  rw [Measure.map_map (g := fun z : E d => z i) (EuclideanSpace.proj i).continuous.measurable
    (euclideanCoordinateEquiv d).measurable]
  exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq

private theorem gaussianReal_Ioi_Iio_positive :
    0 < gaussianReal 0 1 (Ioi (1/2 : ℝ)) ∧
      0 < gaussianReal 0 1 (Iio (-1/2 : ℝ)) := by
  have h := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
  constructor
  · exact pos_iff_ne_zero.2 (fun hz => (Measure.measure_Ioi_pos volume (1/2 : ℝ)).ne' (h hz))
  · exact pos_iff_ne_zero.2 (fun hz => (Measure.measure_Iio_pos volume (-1/2 : ℝ)).ne' (h hz))

private theorem abs_coord_clip_ge {d : ℕ} (y : E d) (i : Fin d) {s : ℝ}
    (hs₁ : s ≤ 1) (hy : s ≤ |y i|) :
    s ≤ |clipVectorScoreOutput y i| := by
  change s ≤ |max (-1 : ℝ) (min 1 (y i))|
  by_cases h : 0 ≤ y i
  · rw [abs_of_nonneg h] at hy
    have hz : 0 ≤ min 1 (y i) := le_min zero_le_one h
    rw [max_eq_right (by linarith), abs_of_nonneg hz]
    exact le_min hs₁ hy
  · have h' : y i ≤ 0 := (lt_of_not_ge h).le
    rw [abs_of_nonpos h'] at hy
    rw [min_eq_right (by linarith : y i ≤ 1),
      abs_of_nonpos (max_le (by norm_num) h')]
    linarith [max_le (show (-1:ℝ) ≤ -s by linarith) (show y i ≤ -s by linarith)]

/-- Uniform in the realized empirical mean, a Gaussian perturbation retains a
constant multiple of its coordinate variance after clipping at the origin. -/
private theorem clipped_gaussian_secondMoment_lower :
    ∃ c > (0 : ℝ), ∀ {d : ℕ} (m : E d) {σ : ℝ}, 0 ≤ σ → σ ≤ 1 →
      ENNReal.ofReal (c * (d : ℝ) * σ^2) ≤
        ∫⁻ W : E d, ENNReal.ofReal (‖clipVectorScoreOutput (m + σ • W)‖^2)
          ∂stdGaussian (E d) := by
  let γ := gaussianReal 0 1
  let p := min (γ (Ioi (1/2 : ℝ))) (γ (Iio (-1/2 : ℝ)))
  have hp : 0 < p := lt_min gaussianReal_Ioi_Iio_positive.1 gaussianReal_Ioi_Iio_positive.2
  have hpT : p ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top γ _) (min_le_left _ _)
  let c := p.toReal / 4
  have hc : 0 < c := div_pos (ENNReal.toReal_pos hp.ne' hpT) (by norm_num)
  refine ⟨c,hc,?_⟩
  intro d m σ hσ hσ₁
  let f (i : Fin d) (W : E d) := ENNReal.ofReal ((clipVectorScoreOutput (m + σ • W) i)^2)
  have hf (i : Fin d) : Measurable (f i) :=
    (((EuclideanSpace.proj i).continuous.measurable.comp
      ((clipVectorScoreOutput_measurable d).comp (f := fun W : E d => m + σ • W) (by fun_prop))).pow_const _).ennreal_ofReal
  have hcoord (i : Fin d) : ENNReal.ofReal (c*σ^2) ≤ ∫⁻ W, f i W ∂stdGaussian (E d) := by
    let B : Set ℝ := if 0 ≤ m i then Ioi (1/2 : ℝ) else Iio (-1/2 : ℝ)
    let S := (fun W : E d => W i) ⁻¹' B
    have hB : MeasurableSet B := by
      unfold B
      split_ifs
      · exact measurableSet_Ioi
      · exact measurableSet_Iio
    have hS : MeasurableSet S := (stdGaussian_coordinate_measurePreserving d i).measurable hB
    have hmass : p ≤ stdGaussian (E d) S := by
      have h := stdGaussian_coordinate_measurePreserving d i
      rw [← Measure.map_apply h.measurable hB, h.map_eq]
      unfold B
      split_ifs
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hfun (W : E d) (hW : W ∈ S) :
        (σ/2)^2 ≤ (clipVectorScoreOutput (m + σ • W) i)^2 := by
      have hval : σ / 2 ≤ |(m + σ • W) i| := by
        change σ/2 ≤ |m i + σ * W i|
        by_cases hm : 0 ≤ m i
        · have hw : (1/2 : ℝ) < W i := by simpa [S, B, hm] using hW
          exact (by nlinarith [mul_le_mul_of_nonneg_left hw.le hσ] :
            σ/2 ≤ m i + σ * W i).trans (le_abs_self _)
        · have hw : W i < (-1/2 : ℝ) := by simpa [S, B, hm] using hW
          exact (by nlinarith [mul_le_mul_of_nonneg_left hw.le hσ] :
            σ/2 ≤ -(m i + σ * W i)).trans (neg_le_abs _)
      have hclip := abs_coord_clip_ge (m + σ • W) i
        (by linarith : σ/2 ≤ 1) hval
      simpa only [sq_abs] using (sq_le_sq₀ (by positivity : 0 ≤ σ/2) (abs_nonneg _)).mpr hclip
    calc
      _ = ENNReal.ofReal ((σ/2)^2) * p := by
        rw [← ENNReal.ofReal_toReal hpT, ← ENNReal.ofReal_mul (sq_nonneg (σ/2))]
        congr 1
        unfold c
        ring
      _ ≤ ENNReal.ofReal ((σ/2)^2) * stdGaussian (E d) S := by gcongr
      _ = ∫⁻ W, S.indicator (fun _ => ENNReal.ofReal ((σ/2)^2)) W ∂stdGaussian (E d) := by
        rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := by
        apply lintegral_mono
        intro W
        by_cases hW : W ∈ S
        · rw [indicator_of_mem hW]
          exact ENNReal.ofReal_le_ofReal (hfun W hW)
        · rw [indicator_of_notMem hW]
          exact zero_le
  calc
    _ = ∑ _ : Fin d, ENNReal.ofReal (c*σ^2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
      congr 1
      ring
    _ ≤ ∑ i : Fin d, ∫⁻ W, f i W ∂stdGaussian (E d) :=
      Finset.sum_le_sum (fun i _ => hcoord i)
    _ = _ := by
      rw [← lintegral_finsetSum _ (fun i _ => hf i)]
      apply lintegral_congr
      intro W
      rw [EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

/-- The conventional calibration is private when its standard deviation is
at least that of the relative-logarithmic Gaussian release. -/
private theorem boundedVectorMean_gaussian_privacy_of_scale {X : Type*} [MeasurableSpace X]
    {d n : ℕ} (f : X → E d) (hf : Measurable f) (hfB : ∀ x, ‖f x‖ ≤ Real.sqrt d)
    {ε δ σ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ) (hσ : 0 < σ)
    (hscale : 2 * Real.sqrt d / (n : ℝ) ≤
      σ * ((Real.exp ε - 1) / (8 * Real.sqrt (relativeGaussianLog ε δ)))) :
    IsApproxDP (gaussianMechanism (boundedVectorMean f n) (boundedVectorMean_measurable f hf n)
      ⟨σ^2, sq_nonneg _⟩) ε δ := by
  apply IsGDP.isApproxDP_relativeGaussian _ hε hε₁ hδ
  apply isGDP_gaussianMechanism_of_bound _ _ _ (show (⟨σ^2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 by
    exact fun h => (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h))
  intro S T hST
  change ‖boundedVectorMean f n T - boundedVectorMean f n S‖ ≤
    Real.sqrt (σ^2) * ((Real.exp ε - 1) / (8 * Real.sqrt (relativeGaussianLog ε δ)))
  rw [Real.sqrt_sq hσ.le]
  exact (boundedVectorMean_sensitivity f hfB hST.symm).trans hscale

private def vectorMeanWorstRisk {X : Type*} [MeasurableSpace X] {d n : ℕ}
    (f : X → E d) (M : Mechanism X (E d) n) (g : E d → E d) : ℝ≥0∞ :=
  ⨆ P : ProbabilityMeasure X, mechanismRisk M (iidLaw (P : Measure X) n)
    (fun z => ENNReal.ofReal (‖g z - ∫ x, f x ∂(P : Measure X)‖^2))

set_option maxHeartbeats 750000 in
private theorem cubeMean_abs_le {X : Type*} [MeasurableSpace X] {d : ℕ}
    (f : X → E d) (hf : Measurable f) (hfB : ∀ x, ‖f x‖ ≤ Real.sqrt d)
    (hfcoord : ∀ x i, |f x i| ≤ 1) (P : ProbabilityMeasure X) (i : Fin d) :
    |(∫ x, f x ∂(P : Measure X)) i| ≤ 1 := by
  have hI : Integrable f (P : Measure X) :=
    Integrable.of_bound hf.aestronglyMeasurable _ (Filter.Eventually.of_forall hfB)
  change ‖(EuclideanSpace.proj i) (∫ x, f x ∂(P : Measure X))‖ ≤ 1
  rw [← (EuclideanSpace.proj i).integral_comp_comm hI]
  have hb : ∀ᵐ x ∂(P : Measure X), ‖(EuclideanSpace.proj i) (f x)‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hfcoord x i
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

private theorem boundedVectorMean_gaussian_cube_worstRisk :
    ∃ c > (0 : ℝ), ∀ {X : Type} [MeasurableSpace X] {d n : ℕ}
      (f : X → E d) (hf : Measurable f), (∀ x, ‖f x‖ ≤ Real.sqrt d) →
      (∀ x i, |f x i| ≤ 1) → ∀ (P₀ : ProbabilityMeasure X),
      (∫ x, f x ∂(P₀ : Measure X)) = 0 → 0 < n →
      ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ 1 →
      let M := gaussianMechanism (boundedVectorMean f n) (boundedVectorMean_measurable f hf n)
        (⟨σ^2, sq_nonneg _⟩ : ℝ≥0)
      ENNReal.ofReal (c * (d : ℝ) * σ^2) ≤ vectorMeanWorstRisk f M clipVectorScoreOutput ∧
      vectorMeanWorstRisk f M clipVectorScoreOutput ≤ vectorMeanWorstRisk f M id ∧
      vectorMeanWorstRisk f M id ≤ ENNReal.ofReal (2 * ((d : ℝ)/n + d*σ^2)) := by
  obtain ⟨c,hc,hclip⟩ := clipped_gaussian_secondMoment_lower
  refine ⟨c,hc,?_⟩
  intro X mX d n f hf hfB hfcoord P₀ hmean hn σ hσ hσ₁
  let v : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩
  let M := gaussianMechanism (boundedVectorMean f n) (boundedVectorMean_measurable f hf n) v
  change ENNReal.ofReal (c*d*σ^2) ≤ vectorMeanWorstRisk f M clipVectorScoreOutput ∧
    vectorMeanWorstRisk f M clipVectorScoreOutput ≤ vectorMeanWorstRisk f M id ∧
    vectorMeanWorstRisk f M id ≤ ENNReal.ofReal (2 * ((d : ℝ)/n + d*σ^2))
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ (le_iSup (fun P : ProbabilityMeasure X => mechanismRisk M
      (iidLaw (P : Measure X) n)
      (fun z => ENNReal.ofReal (‖clipVectorScoreOutput z - ∫ x, f x ∂(P : Measure X)‖^2))) P₀)
    simp only [hmean, sub_zero, mechanismRisk]
    let L (z : E d) := ENNReal.ofReal (‖clipVectorScoreOutput z‖^2)
    have hL : Measurable L := (clipVectorScoreOutput_measurable d).norm.pow_const _ |>.ennreal_ofReal
    change _ ≤ ∫⁻ S, ∫⁻ z, L z ∂M.kernel S ∂iidLaw (P₀ : Measure X) n
    calc
      _ = ∫⁻ _ : Dataset X n, ENNReal.ofReal (c*d*σ^2) ∂iidLaw (P₀ : Measure X) n := by simp
      _ ≤ _ := by
        apply lintegral_mono
        intro S
        have hh := stdGaussian_map_affine (boundedVectorMean f n S) σ
        change (stdGaussian (E d)).map (fun z => boundedVectorMean f n S + σ • z) =
          coordinateGaussian (boundedVectorMean f n S) v at hh
        change ENNReal.ofReal (c * ↑d * σ^2) ≤ ∫⁻ z, L z ∂M.kernel S
        unfold M
        rw [gaussianMechanism_apply, ← hh, lintegral_map hL (by fun_prop)]
        exact hclip (boundedVectorMean f n S) hσ hσ₁
  · apply iSup_le
    intro P
    refine le_trans ?_ (le_iSup (fun Q : ProbabilityMeasure X => mechanismRisk M
      (iidLaw (Q : Measure X) n)
      (fun z => ENNReal.ofReal (‖id z - ∫ x, f x ∂(Q : Measure X)‖^2))) P)
    unfold mechanismRisk
    apply lintegral_mono
    intro S
    apply lintegral_mono
    intro z
    exact ENNReal.ofReal_le_ofReal
      (clipVectorScoreOutput_loss_le (fun i => (∫ x, f x ∂(P : Measure X)) i)
        (cubeMean_abs_le f hf hfB hfcoord P) z)
  · apply iSup_le
    intro P
    exact (boundedVectorMean_gaussian_risk f hf (Real.sqrt_nonneg _) hfB hn v
      (P : Measure X)).trans_eq (by
        congr 1
        rw [Real.sq_sqrt (Nat.cast_nonneg d)]
        rfl)

/-- Along this sequence, the relative-logarithmic risk scale is
log log N. Every fixed positive conventional calibration eventually
dominates the private relative standard deviation and has total variance
of order log N. -/
theorem vectorRelativeGaussianSeparation_calibration {C : ℝ} (hC : 0 < C) :
    ∃ c > (0 : ℝ), ∃ C' > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
        Real.exp ε - 1 = (n : ℝ) ^ (-(1 / 3) : ℝ) →
        δ = (n : ℝ) ^ (-(1 / 3) : ℝ) / Real.log (n : ℝ) →
        let d : ℕ := ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
        let Λ := vectorMeanPrivacyScale n ε δ
        let J := vectorMeanPrivacyLog d ε δ
        let Δ := 2 * Real.sqrt (d : ℝ) / n
        let σ := C * Δ * Real.sqrt (Real.log (1 / δ)) / ε
        0 < n ∧ 0 < d ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < Λ ∧ (d : ℝ) ≤ Λ ∧
        c * Real.log (Real.log (n : ℝ)) ≤ (d : ℝ) * min 1 (1 / (n : ℝ) + (d : ℝ) * J / Λ ^ 2) ∧
        (d : ℝ) * min 1 (1 / (n : ℝ) + (d : ℝ) * J / Λ ^ 2) ≤ C' * Real.log (Real.log (n : ℝ)) ∧
        0 < σ ∧ σ ≤ 1 ∧
        Δ ≤ σ * ((Real.exp ε - 1) / (8 * Real.sqrt (relativeGaussianLog ε δ))) ∧
        c * Real.log (n : ℝ) ≤ (d : ℝ) * σ ^ 2 ∧
        (d : ℝ) / (n : ℝ) + (d : ℝ) * σ ^ 2 ≤ C' * Real.log (n : ℝ) := by
  let c := min (1 / 16 : ℝ) (C ^ 2 / 3)
  let C' := max 3 (1 + 32 * C ^ 2)
  let k := max 4 (64 * C ^ 2)
  let j := max 1 ((8 / C) ^ 2)
  have hk : 0 < k := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  have hj : 0 < j := zero_lt_one.trans_le (le_max_left _ _)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hC' : 0 < C' := (by norm_num : (0 : ℝ) < 3).trans_le (le_max_left _ _)
  refine ⟨c, hc, C', hC', ?_⟩
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hlog2 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (2/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hnat
  have hg : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ (1 / k) * ‖(n : ℝ) ^ (2 / 3 : ℝ)‖ :=
    ((isLittleO_log_rpow_atTop (r := 2 / 3) (by norm_num)).comp_tendsto hnat).bound
      (one_div_pos.mpr hk)
  have hg2 : ∀ᶠ n : ℕ in atTop, ‖Real.log (Real.log (n : ℝ))‖ ≤
      (1 / (6 * j)) * ‖Real.log (n : ℝ)‖ :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hlog).bound (by positivity)
  filter_upwards [hnat.eventually (eventually_ge_atTop (2 : ℝ)),
    hlog.eventually (eventually_ge_atTop (6 * j)),
    hlog2.eventually (eventually_ge_atTop (1 : ℝ)),
    hpow.eventually (eventually_ge_atTop (2 : ℝ)), hg, hg2] with n hn hl hz hb₂ hg hg2 ε δ ha hδ
  let x : ℝ := n
  let l := Real.log x
  let z := Real.log l
  let b := x ^ (2 / 3 : ℝ)
  let a := Real.exp ε - 1
  let d : ℕ := ⌊b⌋₊
  let Λ := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let ell := relativeGaussianLog ε δ
  let H := Real.log (1 / δ)
  let Δ := 2 * Real.sqrt (d : ℝ) / x
  let σ := C * Δ * Real.sqrt H / ε
  change 0 < n ∧ 0 < d ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < Λ ∧ (d : ℝ) ≤ Λ ∧
    c * z ≤ (d : ℝ) * min 1 (1 / x + (d : ℝ) * J / Λ ^ 2) ∧
    (d : ℝ) * min 1 (1 / x + (d : ℝ) * J / Λ ^ 2) ≤ C' * z ∧
    0 < σ ∧ σ ≤ 1 ∧ Δ ≤ σ * (a / (8 * Real.sqrt ell)) ∧
    c * l ≤ (d : ℝ) * σ ^ 2 ∧ (d : ℝ) / x + (d : ℝ) * σ ^ 2 ≤ C' * l
  change 2 ≤ x at hn
  change 6*j ≤ l at hl
  change 1 ≤ z at hz
  change 2 ≤ b at hb₂
  change ‖l‖ ≤ 1 / k * ‖b‖ at hg
  change ‖z‖ ≤ 1 / (6 * j) * ‖l‖ at hg2
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hl1 : 1 < l := by linarith [show 1 ≤ j from le_max_left _ _]
  have hl₀ : 0 < l := zero_lt_one.trans hl1
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hb : 0 < b := by linarith
  have hsmall : k * l ≤ b := by
    simp only [Real.norm_eq_abs, abs_of_pos hl₀, abs_of_pos hb] at hg
    rw [show (1 / k) * b = b / k by ring] at hg
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp hg
  have hsmall2 : z * (6*j) ≤ l := by
    simp only [Real.norm_eq_abs, abs_of_pos hl₀, abs_of_pos hz₀] at hg2
    rw [show (1 / (6 * j)) * l = l / (6*j) by ring] at hg2
    exact (le_div_iff₀ (by positivity)).mp hg2
  have hdlo : b / 2 ≤ (d : ℝ) := by
    have h := Nat.lt_floor_add_one b
    change b < (d : ℝ) + 1 at h
    linarith
  have hdhi : (d : ℝ) ≤ b := Nat.floor_le hb.le
  have hd₀ : 0 < (d : ℝ) := (by positivity : 0 < b / 2).trans_le hdlo
  have hdx : (d : ℝ) ≤ x := hdhi.trans (by
    dsimp [b]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (show (2/3 : ℝ) ≤ 1 by norm_num))
  change a = x ^ (-(1 / 3) : ℝ) at ha
  change δ = x ^ (-(1 / 3) : ℝ) / l at hδ
  have hδ' : δ = a / l := by rw [ha, hδ]
  have ha₀ : 0 < a := ha.symm ▸ Real.rpow_pos_of_pos hx _
  have ha₁ : a ≤ 1 := ha.symm ▸ Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hε : 0 < ε := Real.one_lt_exp_iff.mp (by dsimp [a] at ha₀; linarith)
  have hε₁ : ε ≤ 1 := Real.exp_le_exp.mp
    (by dsimp [a] at ha₁; linarith [Real.add_one_le_exp (1 : ℝ)])
  have hεa : ε ≤ a := by linarith [Real.add_one_le_exp ε]
  have hexp : 1 + a = Real.exp ε := by dsimp [a]; ring
  have hεlo : a / 2 ≤ ε := calc
    _ ≤ 2 * a / (a + 2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg ha₀.le (sub_nonneg.mpr ha₁)]
    _ ≤ Real.log (1 + a) := Real.le_log_one_add_of_nonneg ha₀.le
    _ = _ := by rw [hexp, Real.log_exp]
  have hδ₀ : 0 < δ := by rw [hδ']; positivity
  have hδ₁ : δ < 1 := by
    rw [hδ']
    exact (div_lt_one₀ hl₀).mpr (ha₁.trans_lt hl1)
  have hA : x * a = b := by
    rw [ha]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    dsimp [b]
    congr 1
    norm_num
  have hss : x * δ = b / l := by rw [hδ', ← mul_div_assoc, hA]
  have hΛeq : Λ = b + b / l := by
    change x * (a + δ) = _
    rw [mul_add, hA, hss]
  have hΛlo : b ≤ Λ := by rw [hΛeq]; exact le_add_of_nonneg_right (by positivity)
  have hΛhi : Λ ≤ 2*b := by
    rw [hΛeq]
    linarith [div_le_self hb.le hl1.le]
  have hΛ₀ : 0 < Λ := hb.trans_le hΛlo
  have haδ : a / δ = l := by rw [hδ']; field_simp
  have heq : ell = 1 + z := by
    change 1 + max 0 (Real.log (a / δ)) = _
    rw [haδ, max_eq_right hz₀.le]
  have hell : 0 < ell := by rw [heq]; positivity
  have hH : H = l / 3 + z := by
    change Real.log (1 / δ) = _
    rw [Real.log_div one_ne_zero hδ₀.ne', Real.log_one, hδ,
      Real.log_div (Real.rpow_pos_of_pos hx _).ne' hl₀.ne', Real.log_rpow hx]
    change 0 - (-(1 / 3 : ℝ)*l - z) = _
    ring
  have hHlo : l/3 ≤ H := by rw [hH]; linarith
  have hH₀ : 0 < H := (by positivity : 0 < l/3).trans_le hHlo
  have hz_le : z ≤ l := Real.log_le_self hl₀.le
  have hHhi : H ≤ 2*l := by rw [hH]; linarith
  have hell_l : ell ≤ 2*l := by rw [heq]; linarith
  have h4l : 4*l ≤ b := (mul_le_mul_of_nonneg_right (le_max_left _ _) hl₀.le).trans hsmall
  have hJ : J = ell := by
    dsimp only [J, vectorMeanPrivacyLog]
    rw [ite_eq_right hδ₀.ne']
    exact min_eq_right (by linarith only [hell_l, h4l, hdlo])
  have hdΛ₀ : 0 < (d : ℝ) / Λ := div_pos hd₀ hΛ₀
  have hdΛ : (d : ℝ) / Λ ≤ 1 := (div_le_one₀ hΛ₀).mpr (hdhi.trans hΛlo)
  have hdΛlo : (1 / 4 : ℝ) ≤ (d : ℝ) / Λ := (le_div_iff₀ hΛ₀).mpr (by linarith)
  have hhalf : (d : ℝ) * J / Λ ^ 2 ≤ 1 / 2 := by
    rw [hJ]
    calc
      _ ≤ Λ * ell / Λ ^ 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hdhi.trans hΛlo) hell.le) (sq_nonneg _)
      _ = ell / Λ := by field_simp
      _ ≤ _ := (div_le_iff₀ hΛ₀).mpr (by linarith)
  have hinv : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
  have hcap : min 1 (1/x + (d:ℝ)*J/Λ^2) = 1/x + (d:ℝ)*J/Λ^2 :=
    min_eq_right (by linarith)
  have hrisk :
      (d : ℝ) * min 1 (1 / x + (d : ℝ) * J / Λ ^ 2) =
        (d : ℝ) / x + ((d : ℝ) / Λ) ^ 2 * ell := by rw [hcap,hJ]; ring
  have hrisklo : c*z ≤ (d : ℝ) * min 1 (1 / x + (d : ℝ) * J / Λ ^ 2) := by
    rw [hrisk]
    calc
      _ ≤ (1/16 : ℝ)*z := mul_le_mul_of_nonneg_right (min_le_left (1/16 : ℝ) (C^2/3)) hz₀.le
      _ = (1/4 : ℝ)^2*z := by ring
      _ ≤ ((d:ℝ)/Λ)^2*ell := mul_le_mul ((sq_le_sq₀ (by norm_num) hdΛ₀.le).mpr hdΛlo)
        (by rw [heq]; linarith) hz₀.le (sq_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hriskhi : (d : ℝ) * min 1 (1 / x + (d : ℝ) * J / Λ ^ 2) ≤ C'*z := by
    rw [hrisk]
    calc
      _ ≤ 1 + 1^2*ell := add_le_add ((div_le_one₀ hx).mpr hdx)
        (mul_le_mul_of_nonneg_right ((sq_le_sq₀ hdΛ₀.le zero_le_one).mpr hdΛ) hell.le)
      _ ≤ 3*z := by rw [heq]; norm_num; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hz₀.le
  have hcompare : 8 * Real.sqrt ell ≤ C * Real.sqrt H := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hell.le, Real.sq_sqrt hH₀.le]
    have h_j : j * ell ≤ l/3 := by
      rw [heq,mul_add,mul_one]
      linarith only [hl, show 6*(j*z) ≤ l by linarith only [show 6*(j*z) = z*(6*j) by ring, hsmall2]]
    have h' : (8 / C)^2 * ell ≤ H :=
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hell.le).trans h_j).trans hHlo
    calc
      _ = C^2*((8/C)^2*ell) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (sq_nonneg _)
  have hΔpos : 0 < Δ := by dsimp [Δ]; positivity
  have hσpos : 0 < σ := by dsimp [σ]; positivity
  have hσcompare : Δ ≤ σ * (a / (8 * Real.sqrt ell)) := by
    have h1 : 1 ≤ C * Real.sqrt H / (8 * Real.sqrt ell) :=
      (one_le_div (by positivity)).mpr hcompare
    have h2 : 1 ≤ a / ε := (one_le_div hε).mpr hεa
    calc
      Δ ≤ Δ * ((C*Real.sqrt H / (8*Real.sqrt ell))*(a/ε)) :=
        le_mul_of_one_le_right hΔpos.le (one_le_mul_of_one_le_of_one_le h1 h2)
      _ = _ := by dsimp [σ]; ring
  let t := (d : ℝ) / (x*ε)
  have ht_lo : 1/2 ≤ t := (le_div_iff₀ (mul_pos hx hε)).mpr (by
    have h := mul_le_mul_of_nonneg_left hεa hx.le
    rw [hA] at h
    linarith)
  have ht_hi : t ≤ 2 := (div_le_iff₀ (mul_pos hx hε)).mpr (by
    have h := mul_le_mul_of_nonneg_left hεlo hx.le
    rw [← mul_div_assoc, hA] at h
    linarith)
  have ht : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1/2).trans ht_lo
  have hv : (d : ℝ) * σ^2 = 4*C^2*t^2*H := by
    dsimp [σ,Δ,t]
    rw [div_pow, mul_pow, mul_pow, div_pow, mul_pow, div_pow, mul_pow,
      Real.sq_sqrt hd₀.le, Real.sq_sqrt hH₀.le]
    ring
  have hvlo : C^2*l/3 ≤ (d : ℝ) * σ^2 := by
    rw [hv]
    calc
      _ = (4*C^2) * (1/2 : ℝ)^2 * (l/3) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by norm_num) ht).mpr ht_lo) (by positivity))
        hHlo (by positivity) (by positivity)
  have hvhi : (d : ℝ) * σ^2 ≤ 32*C^2*l := by
    rw [hv]
    calc
      _ ≤ (4*C^2) * (2 : ℝ)^2 * (2*l) := mul_le_mul
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht (by norm_num)).mpr ht_hi) (by positivity))
        hHhi hH₀.le (by positivity)
      _ = _ := by ring
  have hs : σ ≤ 1 := by
    have hsq : σ^2 ≤ 1 := by
      apply le_of_mul_le_mul_left ?_ hd₀
      rw [mul_one]
      exact hvhi.trans (by
        have h : (64*C^2)*l ≤ b :=
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hl₀.le).trans hsmall
        linarith)
    exact (sq_le_sq₀ hσpos.le zero_le_one).mp (by simpa using hsq)
  refine ⟨Nat.cast_pos.mp hx, Nat.cast_pos.mp hd₀, hε, hε₁, hδ₀, hδ₁, hΛ₀, hdhi.trans hΛlo,
    hrisklo, hriskhi, hσpos, hs, hσcompare, ?_, ?_⟩
  · calc
      _ ≤ (C^2/3)*l := mul_le_mul_of_nonneg_right (min_le_right _ _) hl₀.le
      _ = C^2*l/3 := by ring
      _ ≤ _ := hvlo
  · calc
      _ ≤ 1 + 32*C^2*l := add_le_add ((div_le_one₀ hx).mpr hdx) hvhi
      _ ≤ (1+32*C^2)*l := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hl₀.le

private theorem vectorMeanWorstRisk_eq {X : Type*} [MeasurableSpace X] {d n : ℕ}
    (f : X → E d) (M : Mechanism X (E d) n) (g : E d → E d) :
    mechanismWorstCaseRisk (fun P : ProbabilityMeasure X => (P : Measure X))
      (fun P => ∫ x, f x ∂(P : Measure X)) M g (ContinuousLinearMap.id ℝ (E d)) univ =
      vectorMeanWorstRisk f M g := by
  simp [mechanismWorstCaseRisk, vectorMeanWorstRisk, iSup_subtype, quadraticLoss]

private theorem vectorSignRecordValue_abs_coord_le (d : ℕ) (x : VectorSignRecord d) (i : Fin d) :
    |vectorSignRecordValue x i| ≤ 1 := by
  rw [vectorSignRecordValue_apply]
  split <;> norm_num

set_option maxHeartbeats 850000 in
/-- The same explicitly calibrated
Gaussian release is private and has log N worst risk both before and after
coordinate projection. The two cube minimax risks have order log log N. -/
theorem vectorMinimaxRisk_relativeGaussianSeparation {C : ℝ} (hC : 0 < C) :
    ∃ c > (0 : ℝ), ∃ C' > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
        Real.exp ε - 1 = (n : ℝ) ^ (-(1/3) : ℝ) →
        δ = (n : ℝ) ^ (-(1/3) : ℝ) / Real.log n →
        let d : ℕ := ⌊(n : ℝ) ^ (2/3 : ℝ)⌋₊
        let σ := C * (2 * Real.sqrt (d : ℝ) / n) * Real.sqrt (Real.log (1/δ)) / ε
        let v : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩
        let fₛ : VectorSignRecord d → E d := vectorSignRecordValue
        let f_c : VectorCubeRecord d → E d := Subtype.val
        let Mₛ := gaussianMechanism (boundedVectorMean fₛ n)
          (boundedVectorMean_measurable fₛ (measurable_of_finite _) n) v
        let M_c := gaussianMechanism (boundedVectorMean f_c n)
          (boundedVectorMean_measurable f_c measurable_subtypeVal n) v
        let Wₛ (g : E d → E d) := mechanismWorstCaseRisk
          (fun P : ProbabilityMeasure (VectorSignRecord d) => (P : Measure (VectorSignRecord d)))
          (fun P => ∫ x, fₛ x ∂(P : Measure (VectorSignRecord d))) Mₛ g
          (ContinuousLinearMap.id ℝ (E d)) univ
        let W_c (g : E d → E d) := mechanismWorstCaseRisk
          (fun P : ProbabilityMeasure (VectorCubeRecord d) => (P : Measure (VectorCubeRecord d)))
          (fun P => ∫ x, f_c x ∂(P : Measure (VectorCubeRecord d))) M_c g
          (ContinuousLinearMap.id ℝ (E d)) univ
        (ENNReal.ofReal (c * Real.log (Real.log n)) ≤ vectorSignMinimaxRisk d n ε δ ∧
          vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (C' * Real.log (Real.log n))) ∧
        (ENNReal.ofReal (c * Real.log (Real.log n)) ≤ vectorCubeMinimaxRisk d n ε δ ∧
          vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (C' * Real.log (Real.log n))) ∧
        IsApproxDP Mₛ ε δ ∧ IsApproxDP M_c ε δ ∧
        IsApproxDP (Mₛ.postprocess clipVectorScoreOutput (clipVectorScoreOutput_measurable d)) ε δ ∧
        IsApproxDP (M_c.postprocess clipVectorScoreOutput (clipVectorScoreOutput_measurable d)) ε δ ∧
        (ENNReal.ofReal (c * Real.log n) ≤ Wₛ clipVectorScoreOutput ∧
          Wₛ clipVectorScoreOutput ≤ Wₛ id ∧ Wₛ id ≤ ENNReal.ofReal (C' * Real.log n)) ∧
        (ENNReal.ofReal (c * Real.log n) ≤ W_c clipVectorScoreOutput ∧
          W_c clipVectorScoreOutput ≤ W_c id ∧ W_c id ≤ ENNReal.ofReal (C' * Real.log n)) := by
  obtain ⟨c,hc,C',hC',hcal⟩ := vectorRelativeGaussianSeparation_calibration hC
  obtain ⟨a,ha,hgaussian⟩ := boundedVectorMean_gaussian_cube_worstRisk
  let B : ℝ := 384000000000000
  let c' := min (c/B) (a*c)
  have hc' : 0 < c' := lt_min (div_pos hc (by norm_num [B])) (mul_pos ha hc)
  refine ⟨c',hc',2048*C',by positivity,?_⟩
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hnR
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [hcal, tendsto_atTop.1 hlog 0, tendsto_atTop.1 hloglog 0] with n hn hln hll ε δ hεa hδa
  obtain ⟨hn,hd,hε,hε₁,hδ,hδ₁,_,hdΛ,hRelLo,hRelHi,hσ,hσ₁,hscale,hConvLo,hConvHi⟩ := hn hεa hδa
  let d : ℕ := ⌊(n : ℝ) ^ (2/3 : ℝ)⌋₊
  let σ := C * (2 * Real.sqrt (d : ℝ) / n) * Real.sqrt (Real.log (1/δ)) / ε
  let v : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩
  let fₛ : VectorSignRecord d → E d := vectorSignRecordValue
  let f_c : VectorCubeRecord d → E d := Subtype.val
  have hfₛ : Measurable fₛ := measurable_of_finite _
  have hf_c : Measurable f_c := measurable_subtypeVal
  have hsB : ∀ x : VectorSignRecord d, ‖fₛ x‖ ≤ Real.sqrt d :=
    fun x => (vectorSignRecordValue_norm x).le
  have hcB : ∀ x : VectorCubeRecord d, ‖f_c x‖ ≤ Real.sqrt d := vectorCubeRecord_norm_le
  let Mₛ := gaussianMechanism (boundedVectorMean fₛ n) (boundedVectorMean_measurable fₛ hfₛ n) v
  let M_c := gaussianMechanism (boundedVectorMean f_c n) (boundedVectorMean_measurable f_c hf_c n) v
  have hPs : IsApproxDP Mₛ ε δ := boundedVectorMean_gaussian_privacy_of_scale fₛ hfₛ hsB hε hε₁ hδ hσ hscale
  have hPc : IsApproxDP M_c ε δ := boundedVectorMean_gaussian_privacy_of_scale f_c hf_c hcB hε hε₁ hδ hσ hscale
  let Pₛ : ProbabilityMeasure (VectorSignRecord d) := ⟨vectorScoreRowLaw (fun _ => 0), inferInstance⟩
  have hPsMean : (∫ x, fₛ x ∂(Pₛ : Measure (VectorSignRecord d))) = 0 :=
    vectorScoreRowLaw_mean _ (by simp)
  let z : VectorCubeRecord d := ⟨0, by simp⟩
  let P_c : ProbabilityMeasure (VectorCubeRecord d) := ⟨Measure.dirac z, inferInstance⟩
  have hPcMean : (∫ x, f_c x ∂(P_c : Measure (VectorCubeRecord d))) = 0 := by
    change (∫ x, f_c x ∂Measure.dirac z) = _
    rw [integral_dirac]
  have hsign := hgaussian fₛ hfₛ hsB (vectorSignRecordValue_abs_coord_le d) Pₛ hPsMean hn hσ.le hσ₁
  have hcube := hgaussian f_c hf_c hcB (fun x => x.property) P_c hPcMean hn hσ.le hσ₁
  have hloG : ENNReal.ofReal (c' * Real.log n) ≤ ENNReal.ofReal (a * (d : ℝ) * σ^2) := by
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (a*c)*Real.log n := mul_le_mul_of_nonneg_right (min_le_right _ _) hln
      _ ≤ a*((d : ℝ)*σ^2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hConvLo ha.le
      _ = _ := by ring
  have hhiG : ENNReal.ofReal (2 * ((d : ℝ)/n+d*σ^2)) ≤ ENNReal.ofReal (2048*C'*Real.log n) := by
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left hConvHi (by norm_num : (0:ℝ)≤2)
    nlinarith [mul_nonneg hC'.le hln]
  let t := min 1 (1 / (n : ℝ) + (d : ℝ) * vectorMeanPrivacyLog d ε δ /
    vectorMeanPrivacyScale n ε δ ^ 2)
  have hlo : ENNReal.ofReal (c' * Real.log (Real.log n)) ≤ ENNReal.ofReal ((d : ℝ)*t/B) := by
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (c/B) * Real.log (Real.log n) := mul_le_mul_of_nonneg_right (min_le_left _ _) hll
      _ = (c*Real.log (Real.log n))/B := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hRelLo (by norm_num [B])
  have hhi : ENNReal.ofReal (2048*(d : ℝ)*t) ≤ ENNReal.ofReal (2048*C'*Real.log (Real.log n)) := by
    apply ENNReal.ofReal_le_ofReal
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left hRelHi (by norm_num)
  have hmin := vectorMinimaxRisk_logRate_of_dimension_le d n hd hn hε.le hε₁ hδ.le hδ₁.le hdΛ
  dsimp only
  refine ⟨⟨hlo.trans hmin.1.1,hmin.1.2.trans hhi⟩,⟨hlo.trans hmin.2.1.1,hmin.2.1.2.trans hhi⟩,
    hPs,hPc,hPs.postprocess _ _ _,hPc.postprocess _ _ _,?_,?_⟩
  · simp only [vectorMeanWorstRisk_eq]
    exact ⟨hloG.trans hsign.1,hsign.2.1,hsign.2.2.trans hhiG⟩
  · simp only [vectorMeanWorstRisk_eq]
    exact ⟨hloG.trans hcube.1,hcube.2.1,hcube.2.2.trans hhiG⟩

end FormalDP

namespace FormalDP

open Filter
open scoped ENNReal


private theorem vectorEqualScale_cube_endpoints {d n : ℕ} {κ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hdn : (d : ℝ) ≤ n)
    (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hdΛ : (d : ℝ) ≤ (n : ℝ)*κ) (hΛd : (n : ℝ)*κ ≤ 4*d) :
    let εₚ := Real.log (1+κ)
    let Λ := (n : ℝ)*κ
    vectorMeanPrivacyScale n εₚ 0 = Λ ∧ vectorMeanPrivacyScale n 0 κ = Λ ∧
    (ENNReal.ofReal ((1/524288 : ℝ)*d) ≤ vectorCubeMinimaxRisk d n εₚ 0 ∧
      vectorCubeMinimaxRisk d n εₚ 0 ≤ ENNReal.ofReal (2048*d)) ∧
    (ENNReal.ofReal (1/2048 : ℝ) ≤ vectorCubeMinimaxRisk d n 0 κ ∧
      vectorCubeMinimaxRisk d n 0 κ ≤ ENNReal.ofReal 256) := by
  dsimp only
  let Λ := (n : ℝ)*κ
  let εₚ := Real.log (1+κ)
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd.ne')
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΛ₀ : 0 < Λ := mul_pos hn₀ hκ
  change (d : ℝ) ≤ Λ at hdΛ
  change Λ ≤ 4*d at hΛd
  have hexp : Real.exp εₚ = 1+κ := Real.exp_log (by positivity)
  have hε₀ : 0 < εₚ := Real.one_lt_exp_iff.mp (by rw [hexp]; linarith)
  have hε₁ : εₚ ≤ 1 := Real.exp_le_exp.mp (by rw [hexp]; linarith [Real.add_one_le_exp (1 : ℝ)])
  have hpΛ : vectorMeanPrivacyScale n εₚ 0 = Λ := by
    simp [vectorMeanPrivacyScale, hexp, Λ]
  have haΛ : vectorMeanPrivacyScale n 0 κ = Λ := by
    simp [vectorMeanPrivacyScale, Λ]
  have hflo : (1/4 : ℝ) ≤ (d : ℝ)/Λ := (le_div_iff₀ hΛ₀).mpr (by linarith only [hΛd])
  have hfhi : (d : ℝ)/Λ ≤ 1 := (div_le_one₀ hΛ₀).mpr hdΛ
  have hqlo : (1/16 : ℝ) ≤ ((d : ℝ)/Λ)^2 := by
    exact (show (1/16 : ℝ) = (1/4 : ℝ)^2 by norm_num).le.trans
      ((sq_le_sq₀ (by norm_num) (by positivity)).2 hflo)
  have hqhi : ((d : ℝ)/Λ)^2 ≤ 1 := by
    exact ((sq_le_sq₀ (by positivity) zero_le_one).2 hfhi).trans_eq (by norm_num)
  refine ⟨hpΛ,haΛ,?_,?_⟩
  · have hp := (vectorMinimaxRisk_pure_rate d n hd hn hε₀ hε₁).2.1
    rw [hpΛ, ← div_pow] at hp
    have hlo : (1/16 : ℝ) ≤ min 1 (1/(n : ℝ) + ((d : ℝ)/Λ)^2) :=
      le_min (by norm_num) (hqlo.trans (le_add_of_nonneg_left (by positivity)))
    constructor
    · apply le_trans _ hp.1
      apply ENNReal.ofReal_le_ofReal
      have hm := mul_le_mul_of_nonneg_left hlo hd₀.le
      linarith only [hm]
    · apply hp.2.trans
      apply ENNReal.ofReal_le_ofReal
      simpa using mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (1/(n : ℝ)+((d : ℝ)/Λ)^2))
        (show 0 ≤ (2048 : ℝ) * d by positivity)
  · have ha := (vectorMinimaxRisk_additive_rate d n hd hn (ε := 0) (δ := κ)
      le_rfl hκ hκ₁.le (by simpa using hκ.le)).2.1
    rw [haΛ, min_eq_right hfhi] at ha
    have he : (d : ℝ)*min 1 (1/(n : ℝ)+1/Λ*((d : ℝ)/Λ)) =
        min (d : ℝ) ((d : ℝ)/n+((d : ℝ)/Λ)^2) := by
      rw [mul_min_of_nonneg _ _ hd₀.le,mul_one,mul_add]
      congr 1
      ring
    have hbLo : (1/16 : ℝ) ≤ (d : ℝ)*min 1 (1/(n : ℝ)+1/Λ*((d : ℝ)/Λ)) := by
      rw [he]
      exact le_min ((by norm_num : (1/16 : ℝ) ≤ 1).trans hd₁)
        (hqlo.trans (le_add_of_nonneg_left (by positivity)))
    have hbHi : (d : ℝ)*min 1 (1/(n : ℝ)+1/Λ*((d : ℝ)/Λ)) ≤ 2 := by
      rw [he]
      refine (min_le_right _ _).trans ?_
      have hsample := (div_le_one₀ hn₀).mpr hdn
      linarith
    constructor
    · exact (ENNReal.ofReal_le_ofReal (by linarith only [hbLo])).trans ha.1
    · exact ha.2.trans (ENNReal.ofReal_le_ofReal (by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hbHi (show (0 : ℝ) ≤ 128 by norm_num)).trans_eq
          (by norm_num)))

/-- Holding the effective privacy scale fixed along this sequence,
pure, mixed and additive-only DP give respective
bounded-cube minimax risks of orders d, log log N and one. -/
theorem vectorCubeMinimaxRisk_equalOverallScale :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
        Real.exp ε - 1 = (n : ℝ)^(-(1/3) : ℝ) →
        δ = (n : ℝ)^(-(1/3) : ℝ) / Real.log n →
        let d : ℕ := ⌊(n : ℝ)^(2/3 : ℝ)⌋₊
        let κ := Real.exp ε - 1 + δ
        let εₚ := Real.log (1+κ)
        let L := Real.log (Real.log (n : ℝ))
        0 < κ ∧ κ < 1 ∧
        vectorMeanPrivacyScale n εₚ 0 = vectorMeanPrivacyScale n ε δ ∧
        vectorMeanPrivacyScale n 0 κ = vectorMeanPrivacyScale n ε δ ∧
        (ENNReal.ofReal (c*d) ≤ vectorCubeMinimaxRisk d n εₚ 0 ∧
          vectorCubeMinimaxRisk d n εₚ 0 ≤ ENNReal.ofReal (C*d)) ∧
        (ENNReal.ofReal (c*L) ≤ vectorCubeMinimaxRisk d n ε δ ∧
          vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (C*L)) ∧
        (ENNReal.ofReal c ≤ vectorCubeMinimaxRisk d n 0 κ ∧
          vectorCubeMinimaxRisk d n 0 κ ≤ ENNReal.ofReal C) := by
  obtain ⟨b,hb,B,hB,hcal⟩ := vectorRelativeGaussianSeparation_calibration (C := 1) zero_lt_one
  let c := min (b/384000000000000) (1/524288 : ℝ)
  let C := max (2048*B) (2048 : ℝ)
  have hc : 0 < c := lt_min (div_pos hb (by norm_num)) (by norm_num)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 2048).trans_le (le_max_right _ _)
  refine ⟨c,hc,C,hC,?_⟩
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have hP := (tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp hN
  have hP' := (tendsto_rpow_atTop (show (0 : ℝ) < 2/3 by norm_num)).comp hN
  filter_upwards [hcal, hL.eventually (eventually_ge_atTop (2 : ℝ)),
    hP.eventually (eventually_ge_atTop (2 : ℝ)),
    hP'.eventually (eventually_ge_atTop (2 : ℝ))] with n h hnL hnP hnP' ε δ hεeq hδeq
  obtain ⟨hn,hd,hε,hε₁,hδ,hδ₁,_,hdΛ,hlo,hhi,_,_,_,_,_⟩ := h hεeq hδeq
  dsimp only
  let x : ℝ := n
  let l := Real.log x
  let d : ℕ := ⌊x^(2/3 : ℝ)⌋₊
  let a := Real.exp ε-1
  let κ := a+δ
  let Λ := x*κ
  let εₚ := Real.log (1+κ)
  let L := Real.log l
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hx₁ : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn.ne')
  change 2 ≤ l at hnL
  change 2 ≤ x^(1/3 : ℝ) at hnP
  change 2 ≤ x^(2/3 : ℝ) at hnP'
  have hT₀ : 0 < x^(2/3 : ℝ) := Real.rpow_pos_of_pos hx _
  have hPlo : x^(2/3 : ℝ)/2 ≤ (d : ℝ) := by
    have hf := Nat.lt_floor_add_one (x^(2/3 : ℝ))
    change x^(2/3 : ℝ) < (d : ℝ) + 1 at hf
    linarith only [hf,hnP']
  have hPhi : (d : ℝ) ≤ x^(2/3 : ℝ) := Nat.floor_le hT₀.le
  have hdx : (d : ℝ) ≤ x := hPhi.trans
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx₁ (show (2/3 : ℝ) ≤ 1 by norm_num))
  have ha₀ : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have ha₁ : a ≤ 1/2 := by
    change a = x^(-(1/3) : ℝ) at hεeq
    rw [hεeq,Real.rpow_neg hx.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hnP
  have hδa : δ = a/l := by
    change a = x^(-(1/3) : ℝ) at hεeq
    rw [hεeq,hδeq]
  have hκ₀ : 0 < κ := add_pos ha₀ hδ
  have hκ₁ : κ < 1 := by
    have hδ' : δ ≤ 1/4 := by
      rw [hδa]
      apply (div_le_iff₀ (by linarith : 0 < l)).mpr
      linarith only [ha₁,hnL]
    unfold κ
    linarith only [ha₁,hδ']
  have hΛd : Λ ≤ 4*d := by
    have hA : x*a = x^(2/3 : ℝ) := by
      change a = x^(-(1/3) : ℝ) at hεeq
      nth_rw 1 [← Real.rpow_one x]
      rw [hεeq,← Real.rpow_add hx]
      norm_num
    have hδ' : δ ≤ a := by
      rw [hδa]
      exact div_le_self ha₀.le (by linarith)
    calc
      Λ = x*a+x*δ := by unfold Λ κ; ring
      _ ≤ 2*x^(2/3 : ℝ) := by
        linarith only [hA,mul_le_mul_of_nonneg_left hδ' hx.le]
      _ ≤ 4*d := by linarith only [hPlo]
  obtain ⟨hpΛ,haΛ,hpure,hadd⟩ :=
    vectorEqualScale_cube_endpoints hd hn hdx hκ₀ hκ₁ hdΛ hΛd
  have hm := (vectorMinimaxRisk_logRate_of_dimension_le d n hd hn hε.le hε₁ hδ.le hδ₁.le hdΛ).2.1
  have hL₀ : 0 ≤ L := Real.log_nonneg (by linarith)
  refine ⟨hκ₀,hκ₁,hpΛ,haΛ,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg d))).trans hpure.1
  · exact hpure.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg d)))
  · apply le_trans _ hm.1
    apply ENNReal.ofReal_le_ofReal
    calc
      c*L ≤ (b/384000000000000)*L :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hL₀
      _ = (b*L)/384000000000000 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hlo (by norm_num)
  · apply hm.2.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (2048*B)*L := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left hhi (by norm_num)
      _ ≤ C*L := mul_le_mul_of_nonneg_right (le_max_left _ _) hL₀
  · exact (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by norm_num))).trans hadd.1
  · exact hadd.2.trans (ENNReal.ofReal_le_ofReal
      ((by norm_num : (256 : ℝ) ≤ 2048).trans (le_max_right _ _)))

end FormalDP
