import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceRisk
import FormalDP.Privacy.ApproximateDPLaplace
import FormalDP.Privacy.ProfileNoise
import FormalDP.Statistics.Decision.Risk

/-!
# The pure-DP Laplace endpoint

This file records the actual normalized Laplace mechanism at `δ = 0`.  The
finite-budget scale is `dpGamma ε 0`; its scalar law is therefore the
location-scale Laplace law with scale `dpGamma ε 0 / ε`.  We keep the scalar
law and its one-dimensional Euclidean representation together so that weak
limits, fourth moments, and privacy all refer to the same mechanism.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-! ## Scalar normalized law and its parameter limit -/

/-- The scalar law of the actual pure-DP normalized Laplace noise. -/
def dpPureLaplaceNormalizedLaw (ε : ℝ) (_hε : 0 < ε) : ProbabilityMeasure ℝ :=
  ⟨laplaceLocationLaw 0 (dpGamma ε 0 / ε),
    laplaceLocationLaw_probability 0 (dpGamma ε 0 / ε)⟩

@[simp] theorem dpPureLaplaceNormalizedLaw_coe (ε : ℝ) (hε : 0 < ε) :
    (dpPureLaplaceNormalizedLaw ε hε : Measure ℝ) =
      laplaceLocationLaw 0 (dpGamma ε 0 / ε) := rfl

private theorem dpPureLaplace_normalized_scale_pos (ε : ℝ) (hε : 0 < ε) :
    0 < dpGamma ε 0 / ε := by
  exact div_pos (dpGamma_pos_of_epsilon_pos hε (by norm_num)) hε

private theorem laplaceLocationPDF_integral_eq_one
    (b : ℝ) (hb : 0 < b) :
    (∫ x, laplaceLocationPDF 0 b x) = 1 := by
  have hprob : laplaceLocationLaw 0 b Set.univ = (1 : ℝ≥0∞) := by
    simp
  rw [← laplaceLocationPDF_law 0 hb] at hprob
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (laplaceLocationPDF_integrable 0 hb)
      (Filter.Eventually.of_forall (fun x => laplaceLocationPDF_nonneg 0 x hb))] at hprob
  simpa using hprob

private theorem dpPureLaplace_epsilon_div_gamma_tendsto_one
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ε n / dpGamma (ε n) 0) atTop (𝓝 1) := by
  have hshare : Tendsto
      (fun n => (Real.exp (ε n) - 1) / dpGamma (ε n) 0) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.Eventually.of_forall hεpos] with n hn
    rw [dpGamma, add_zero]
    have hexp : 1 < Real.exp (ε n) := by
      simpa using Real.exp_lt_exp.mpr hn
    have hpos : 0 < Real.exp (ε n) - 1 := by linarith
    exact (div_self hpos.ne').symm
  exact dpEpsilonRatio_tendsto ε (fun _ => 0) hε0 hshare

private theorem dpPureLaplace_normalized_scale_tendsto_one
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => dpGamma (ε n) 0 / ε n) atTop (𝓝 1) := by
  have hratio := dpPureLaplace_epsilon_div_gamma_tendsto_one ε hεpos hε0
  have hinv := hratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  convert hinv using 1
  · funext n
    have hγ : 0 < dpGamma (ε n) 0 := dpGamma_pos_of_epsilon_pos (hεpos n) (by norm_num)
    field_simp
  · norm_num

private theorem dpPureLaplaceNormalizedLaw_tendsto
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => dpPureLaplaceNormalizedLaw (ε n) (hεpos n)) atTop
      (𝓝 (laplaceRateProbabilityMeasure 1 (by norm_num))) := by
  let bs : ℕ → ℝ := fun n => dpGamma (ε n) 0 / ε n
  let b₀ : ℝ := (1 : ℝ)
  have hbs : Tendsto bs atTop (𝓝 b₀) := by
    simpa [bs, b₀] using dpPureLaplace_normalized_scale_tendsto_one ε hεpos hε0
  have hbs_pos : ∀ n, 0 < bs n := by
    intro n
    exact dpPureLaplace_normalized_scale_pos (ε n) (hεpos n)
  have hbs₀ : 0 < b₀ := by norm_num
  let pdfs : ℕ → ℝ → ℝ := fun n => laplaceLocationPDF 0 (bs n)
  let pdf₀ : ℝ → ℝ := fun x => laplaceLocationPDF 0 b₀ x
  have hpdf_int (n : ℕ) : Integrable (pdfs n) (volume : Measure ℝ) := by
    dsimp [pdfs]
    exact laplaceLocationPDF_integrable 0 (hbs_pos n)
  have hpdf₀_int : Integrable pdf₀ (volume : Measure ℝ) := by
    dsimp [pdf₀]
    exact laplaceLocationPDF_integrable 0 hbs₀
  have hpdf_nonneg (n : ℕ) :
      ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ pdfs n x := by
    filter_upwards [] with x
    exact laplaceLocationPDF_nonneg 0 x (hbs_pos n)
  have hpdf₀_nonneg : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ pdf₀ x := by
    filter_upwards [] with x
    exact laplaceLocationPDF_nonneg 0 x hbs₀
  have hpdf_mass (n : ℕ) : ∫ x, pdfs n x ∂(volume : Measure ℝ) = 1 := by
    dsimp [pdfs]
    exact laplaceLocationPDF_integral_eq_one (bs n) (hbs_pos n)
  have hpdf₀_mass : ∫ x, pdf₀ x ∂(volume : Measure ℝ) = 1 := by
    dsimp [pdf₀]
    exact laplaceLocationPDF_integral_eq_one b₀ hbs₀
  have hpdf_tendsto : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n => pdfs n x) atTop (𝓝 (pdf₀ x)) := by
    filter_upwards [] with x
    have harg : Tendsto (fun n => -|x| / bs n) atTop
        (𝓝 (-|x| / b₀)) := by
      exact (tendsto_const_nhds.neg.div hbs (ne_of_gt hbs₀))
    have hnum : Tendsto (fun n => Real.exp (-|x| / bs n)) atTop
        (𝓝 (Real.exp (-|x| / b₀))) :=
      Real.continuous_exp.continuousAt.tendsto.comp harg
    have hden : Tendsto (fun n => 2 * bs n) atTop (𝓝 (2 * b₀)) := by
      simpa only [one_mul] using (tendsto_const_nhds.mul hbs)
    have hquot := hnum.div hden (by positivity : (2 * b₀ : ℝ) ≠ 0)
    convert hquot using 1
    · funext n
      dsimp [pdfs]
      rw [laplaceLocationPDF_eq_exp 0 x (hbs_pos n)]
      simp only [sub_zero]
    · dsimp [pdf₀]
      rw [laplaceLocationPDF_eq_exp 0 x hbs₀]
      simp only [sub_zero]
  let P : ℕ → ProbabilityMeasure ℝ := fun n =>
    dpPureLaplaceNormalizedLaw (ε n) (hεpos n)
  let P₀ : ProbabilityMeasure ℝ := laplaceRateProbabilityMeasure 1 (by norm_num)
  have hP (n : ℕ) : (P n : Measure ℝ) =
      (volume : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (pdfs n x)) := by
    dsimp [P, pdfs, dpPureLaplaceNormalizedLaw]
    exact (laplaceLocationPDF_law 0 (hbs_pos n)).symm
  have hP₀ : (P₀ : Measure ℝ) =
      (volume : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (pdf₀ x)) := by
    dsimp [P₀, pdf₀, laplaceRateProbabilityMeasure, b₀]
    simpa using (laplaceLocationPDF_law 0 hbs₀).symm
  have hweak := probabilityMeasure_tendsto_of_density_ae
    (volume : Measure ℝ) pdfs pdf₀ hpdf_int hpdf₀_int hpdf_nonneg hpdf₀_nonneg
    hpdf_mass hpdf₀_mass hpdf_tendsto P P₀ hP hP₀
  simpa [P, P₀] using hweak

/-! ## Euclidean representation -/

private theorem euclideanCoordinateEquiv_one_eq_scalarE1 (x : ℝ) :
    euclideanCoordinateEquiv 1 (fun _ => x) = scalarE1 x := by
  unfold scalarE1
  apply PiLp.ext
  intro i
  fin_cases i
  simp [euclideanCoordinateEquiv]

/-- The actual pure-DP normalized Laplace noise in `E 1`. -/
def dpPureLaplaceNormalizedNoise (ε : ℝ) (hε : 0 < ε) :
    FiniteDimensionalCenteredNoise 1 :=
  (laplaceRateProfileNoise ε hε).scaledNoise (dpGamma ε 0)

@[simp] theorem dpPureLaplaceNormalizedNoise_law_eq
    (ε : ℝ) (hε : 0 < ε) :
    (dpPureLaplaceNormalizedNoise ε hε).law =
      ((dpPureLaplaceNormalizedLaw ε hε).map
        scalarE1_measurable.aemeasurable : Measure (E 1)) := by
  rw [dpPureLaplaceNormalizedNoise, FiniteDimensionalCenteredNoise.scaledNoise_law,
    FiniteDimensionalCenteredNoise.scaledLaw, laplaceRateProfileNoise]
  change Measure.map (fun z : E 1 => dpGamma ε 0 • z)
      (Measure.map (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x))
        (laplaceLocationLaw 0 ε⁻¹)) = _
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map ((fun z : E 1 => dpGamma ε 0 • z) ∘
      (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x)))
      (laplaceLocationLaw 0 ε⁻¹) =
    Measure.map scalarE1
      (laplaceLocationLaw 0 (dpGamma ε 0 / ε))
  rw [laplaceLocationLaw, laplaceLocationLaw]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map scalarE1_measurable (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [euclideanCoordinateEquiv_one_eq_scalarE1]
  simp [scalarE1, smul_smul]
  field_simp [hε.ne']

theorem dpPureLaplaceNormalizedNoise_tendsto
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto
      (fun n => centeredNoiseProbabilityMeasure
        (dpPureLaplaceNormalizedNoise (ε n) (hεpos n))) atTop
      (𝓝 (centeredNoiseProbabilityMeasure
        (laplaceRateProfileNoise 1 (by norm_num)))) := by
  let P : ℕ → ProbabilityMeasure ℝ := fun n =>
    dpPureLaplaceNormalizedLaw (ε n) (hεpos n)
  let P₀ : ProbabilityMeasure ℝ := laplaceRateProbabilityMeasure 1 (by norm_num)
  let N₀ : FiniteDimensionalCenteredNoise 1 :=
    laplaceRateProfileNoise 1 (by norm_num)
  have hP := dpPureLaplaceNormalizedLaw_tendsto ε hεpos hε0
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    P P₀ hP (by unfold scalarE1; fun_prop : Continuous scalarE1)
  have htarget : centeredNoiseProbabilityMeasure N₀ =
      P₀.map scalarE1_measurable.aemeasurable := by
    apply Subtype.ext
    simpa [N₀, P₀] using
      (laplaceRateProfileNoise_law_eq_scalarE1 1 (by norm_num))
  rw [htarget]
  apply hmap.congr'
  filter_upwards [] with n
  apply Subtype.ext
  exact (dpPureLaplaceNormalizedNoise_law_eq (ε n) (hεpos n)).symm

/-! ## Fourth moments -/

private theorem scalarE1_norm (x : ℝ) : ‖scalarE1 x‖ = |x| := by
  unfold scalarE1
  rw [norm_smul]
  have hunit : ‖EuclideanSpace.basisFun (Fin 1) ℝ 0‖ = 1 := by
    exact (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
  rw [hunit, Real.norm_eq_abs, mul_one]

theorem dpPureLaplaceNormalizedNoise_lintegral_norm_four_eq
    (ε : ℝ) (hε : 0 < ε) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂
      (dpPureLaplaceNormalizedNoise ε hε).law) =
      ENNReal.ofReal (24 * (dpGamma ε 0 / ε) ^ 4) := by
  rw [dpPureLaplaceNormalizedNoise_law_eq]
  change (∫⁻ z : E 1, ENNReal.ofReal (‖z‖ ^ 4) ∂
      Measure.map scalarE1
        (dpPureLaplaceNormalizedLaw ε hε : Measure ℝ)) = _
  rw [MeasureTheory.lintegral_map (by fun_prop) scalarE1_measurable]
  calc
    (∫⁻ x : ℝ, ENNReal.ofReal (‖scalarE1 x‖ ^ 4) ∂
        (dpPureLaplaceNormalizedLaw ε hε : Measure ℝ)) =
        ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂
          (dpPureLaplaceNormalizedLaw ε hε : Measure ℝ) := by
      apply lintegral_congr_ae
      filter_upwards [] with x
      rw [scalarE1_norm]
      congr 1
      calc
        |x| ^ 4 = |x ^ 4| := (abs_pow x 4).symm
        _ = x ^ 4 := abs_of_nonneg (by positivity)
    _ = ENNReal.ofReal (24 * (dpGamma ε 0 / ε) ^ 4) := by
      change (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂
        laplaceLocationLaw 0 (dpGamma ε 0 / ε)) = _
      simpa using laplaceLocationLaw_lintegral_centered_fourth 0
        (dpGamma ε 0 / ε)

theorem dpPureLaplaceNormalizedNoise_lintegral_norm_four_uniformly_bounded
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
      (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂
        (dpPureLaplaceNormalizedNoise (ε n) (hεpos n)).law) ≤ C := by
  have hb := dpPureLaplace_normalized_scale_tendsto_one ε hεpos hε0
  have hev : ∀ᶠ n in atTop, dpGamma (ε n) 0 / ε n ≤ 2 := by
    filter_upwards [hb.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))]
      with n hn
    exact hn
  let f : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (24 * (dpGamma (ε n) 0 / ε n) ^ 4)
  let C₀ : ℝ≥0∞ := ENNReal.ofReal (24 * (2 : ℝ) ^ 4)
  have hf_top : ∀ n, f n ≠ ∞ := by
    intro n
    exact ENNReal.ofReal_ne_top
  have hf_event : ∀ᶠ n in atTop, f n ≤ C₀ := by
    filter_upwards [hev] with n hn
    dsimp [f, C₀]
    apply ENNReal.ofReal_le_ofReal
    have hnonneg : 0 ≤ dpGamma (ε n) 0 / ε n :=
      (dpPureLaplace_normalized_scale_pos (ε n) (hεpos n)).le
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hnonneg hn 4) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf_event
  let C : ℝ≥0∞ := C₀ + (Finset.range N).sum f
  have hC : C ≠ ∞ := by
    dsimp [C]
    exact ENNReal.add_ne_top.mpr ⟨(by
      dsimp [C₀]
      exact ENNReal.ofReal_ne_top),
      ENNReal.sum_ne_top.2 (fun n hn => hf_top n)⟩
  refine ⟨C, hC, ?_⟩
  intro n
  rw [dpPureLaplaceNormalizedNoise_lintegral_norm_four_eq]
  by_cases hnN : n < N
  · have hs : f n ≤ (Finset.range N).sum f :=
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.2 hnN)
    exact hs.trans (le_add_of_nonneg_left (by positivity))
  · have hnN' : N ≤ n := le_of_not_gt hnN
    have hfn : f n ≤ C₀ := hN n hnN'
    exact hfn.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => bot_le)))

/-! ## Privacy and the actual mechanism -/

theorem dpPureLaplaceNormalizedNoise_mechanism_eq_postprocess
    {ε : ℝ} (hε : 0 < ε)
    (q : Dataset X n → ℝ) (hq : Measurable q) :
    (dpPureLaplaceNormalizedNoise ε hε).mechanism
      (fun S => scalarE1 (q S)) (scalarE1_measurable.comp hq) =
    (laplaceRelease (fun S => q S / dpGamma ε 0) (by fun_prop)
      ε⁻¹).postprocess
        (fun x => scalarE1 (dpGamma ε 0 * x))
        (scalarE1_measurable.comp (by fun_prop)) := by
  have hext (M L : Mechanism X (E 1) n) (h : M.kernel = L.kernel) : M = L := by
    cases M
    cases L
    cases h
    rfl
  apply hext
  apply Kernel.ext
  intro S
  rw [FiniteDimensionalCenteredNoise.mechanism_apply, Mechanism.postprocess_apply,
    laplaceRelease_apply, FiniteDimensionalCenteredNoise.noiseKernel_apply,
    FiniteDimensionalCenteredNoise.translatedLaw,
    dpPureLaplaceNormalizedNoise_law_eq]
  simp only [ProbabilityMeasure.toMeasure_map, dpPureLaplaceNormalizedLaw_coe]
  rw [Measure.map_map (by fun_prop) scalarE1_measurable]
  rw [laplaceLocationLaw, laplaceLocationLaw]
  have hleft : Measurable ((fun z : E 1 => scalarE1 (q S) + z) ∘ scalarE1) := by
    exact (measurable_const.add measurable_id).comp scalarE1_measurable
  have hright : Measurable (fun x : ℝ => scalarE1 (dpGamma ε 0 * x)) := by
    exact scalarE1_measurable.comp (by fun_prop)
  rw [Measure.map_map hleft (by fun_prop),
    Measure.map_map hright (by fun_prop)]
  congr 1
  funext x
  dsimp [Function.comp]
  have hγ0 : dpGamma ε 0 ≠ 0 :=
    (dpGamma_pos_of_epsilon_pos hε (by norm_num)).ne'
  have he : dpGamma ε 0 * (q S / dpGamma ε 0 + ε⁻¹ * x) =
      q S + dpGamma ε 0 / ε * x := by
    field_simp
  rw [he]
  simp only [zero_add]
  unfold scalarE1
  rw [← add_smul]

theorem dpPureLaplaceNormalizedNoise_isApproxDP_of_sensitivity
    {ε : ℝ} (hε : 0 < ε)
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (hsens : ∀ S T : Dataset X n, Adjacent S T →
      |q S - q T| ≤ dpGamma ε 0) :
    IsApproxDP ((dpPureLaplaceNormalizedNoise ε hε).mechanism
      (fun S => scalarE1 (q S)) (scalarE1_measurable.comp hq)) ε 0 := by
  rw [dpPureLaplaceNormalizedNoise_mechanism_eq_postprocess hε q hq]
  apply IsApproxDP.postprocess
  apply isApproxDP_laplaceRelease_unit _ _ hε
  intro S T hST
  rw [← sub_div, abs_div,
    abs_of_pos (dpGamma_pos_of_epsilon_pos hε (by norm_num))]
  exact (div_le_iff₀ (dpGamma_pos_of_epsilon_pos hε (by norm_num))).mpr
    (by simpa [mul_comm] using hsens S T hST)

end FormalDP
