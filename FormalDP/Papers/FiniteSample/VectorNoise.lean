import FormalDP.Papers.FiniteSample.VectorUpper
import FormalDP.Privacy.GDP.RelativeCalibration
import FormalDP.Statistics.Scores.Moments.GaussianCovariance
import FormalDP.Probability.RadialLaplace

/-! Additive releases for the bounded-vector mean rates. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n d : ℕ}

private def vectorMeanNoiseChannel (ν : Measure (E d)) : Kernel (E d) (E d) :=
  ((Kernel.deterministic id measurable_id) ×ₖ Kernel.const (E d) ν).map
    (fun z : E d × E d => z.1 + z.2)

private instance vectorMeanNoiseChannel_markov (ν : Measure (E d)) [IsProbabilityMeasure ν] :
    IsMarkovKernel (vectorMeanNoiseChannel ν) := by
  unfold vectorMeanNoiseChannel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

private theorem vectorMeanNoiseChannel_apply (ν : Measure (E d)) [IsProbabilityMeasure ν]
    (x : E d) :
    vectorMeanNoiseChannel ν x = ν.map (fun y => x + y) := by
  unfold vectorMeanNoiseChannel
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem vectorMean_gaussian_reads_mean (f : X → E d) (hf : Measurable f) (v : ℝ≥0) :
    IsVectorEmpiricalMeanRelease f
      (gaussianMechanism (boundedVectorMean f n) (boundedVectorMean_measurable f hf n) v) := by
  let ν := coordinateGaussian (0 : E d) v
  refine ⟨vectorMeanNoiseChannel ν, inferInstance, fun S => ?_⟩
  rw [gaussianMechanism_apply, vectorMeanNoiseChannel_apply]
  exact coordinateGaussian_eq_add_noise _ _

private theorem vectorMean_addNoise_risk (M : Mechanism X (E d) n) (ν : Measure (E d))
    [IsProbabilityMeasure ν] {V : ℝ} (hV : 0 ≤ V)
    (hν : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂ν) ≤ ENNReal.ofReal V)
    (f : X → E d) (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n) (P : Measure X) [IsProbabilityMeasure P]
    (hM : ∀ S, M.kernel S = ν.map (fun z => boundedVectorMean f n S + z)) :
    mechanismRisk M (iidLaw P n) (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂P‖ ^ 2)) ≤
      ENNReal.ofReal (2 * (B ^ 2 / n + V)) := by
  let m := ∫ x, f x ∂P
  let L := fun (z : E d) => ENNReal.ofReal (‖z - m‖ ^ 2)
  let Q := fun (z : E d) => ENNReal.ofReal (‖z‖ ^ 2)
  have hL : Measurable L := by fun_prop
  have hQ : Measurable Q := by fun_prop
  have hb : Measurable (fun S => L (boundedVectorMean f n S)) :=
    hL.comp (boundedVectorMean_measurable f hf n)
  have hp (S : Dataset X n) (z : E d) :
      L (boundedVectorMean f n S + z) ≤ 2 * (L (boundedVectorMean f n S) + Q z) := by
    dsimp [L, Q]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    have htwo (x : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    rw [htwo]
    apply ENNReal.ofReal_le_ofReal
    rw [add_sub_right_comm]
    have hnorm := norm_add_le (boundedVectorMean f n S - m) z
    have hsq := mul_self_le_mul_self (norm_nonneg _) hnorm
    nlinarith [sq_nonneg (‖boundedVectorMean f n S - m‖ - ‖z‖)]
  have hcond (S : Dataset X n) :
      (∫⁻ z, L z ∂M.kernel S) ≤ 2 * (L (boundedVectorMean f n S) + ENNReal.ofReal V) := by
    rw [hM S, lintegral_map hL (by fun_prop)]
    calc
      _ ≤ ∫⁻ z, 2 * (L (boundedVectorMean f n S) + Q z) ∂ν := lintegral_mono (hp S)
      _ = 2 * (L (boundedVectorMean f n S) + ∫⁻ z, Q z ∂ν) := by
        rw [lintegral_const_mul _ (measurable_const.add hQ),
          lintegral_add_left (measurable_const (a := L (boundedVectorMean f n S))) Q]
        simp
      _ ≤ _ := by gcongr
  change (∫⁻ S, ∫⁻ z, L z ∂M.kernel S ∂iidLaw P n) ≤ _
  calc
    _ ≤ ∫⁻ S, 2 * (L (boundedVectorMean f n S) + ENNReal.ofReal V) ∂iidLaw P n :=
      lintegral_mono hcond
    _ = 2 * ((∫⁻ S, L (boundedVectorMean f n S) ∂iidLaw P n) + ENNReal.ofReal V) := by
      rw [lintegral_const_mul _ (hb.add measurable_const), lintegral_add_left hb (fun _ => ENNReal.ofReal V)]
      simp
    _ ≤ 2 * (ENNReal.ofReal (B ^ 2 / n) + ENNReal.ofReal V) :=
      mul_le_mul_right (add_le_add_left (boundedVectorMean_sampling f hf hB hfB P hn) _) _
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) hV, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num

private theorem coordinateGaussian_norm_sq_integral (d : ℕ) (v : ℝ≥0) :
    (∫ z : E d, ‖z‖ ^ 2 ∂coordinateGaussian 0 v) = d * (v : ℝ) := by
  let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 v)
  change (∫ z : E d, ‖z‖ ^ 2 ∂μ.map (euclideanCoordinateEquiv d)) = _
  rw [integral_map (euclideanCoordinateEquiv d).measurable.aemeasurable (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  change (∫ z : Fin d → ℝ, ∑ i, z i ^ 2 ∂μ) = _
  have hpres (i : Fin d) := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 v) i
  have hi (i : Fin d) : Integrable (fun z : Fin d → ℝ => z i ^ 2) μ :=
    ((memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_measurePreserving (hpres i)).integrable_sq
  have hcoord (i : Fin d) : (∫ z : Fin d → ℝ, z i ^ 2 ∂μ) = (v : ℝ) := by
    rw [← gaussianReal_zero_second_moment, ← (hpres i).map_eq,
      integral_map (hpres i).measurable.aemeasurable (by fun_prop)]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [hcoord]

/-- The Gaussian empirical mean combines the actual sampling and Gaussian second moments. -/
theorem boundedVectorMean_gaussian_risk (f : X → E d) (hf : Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n) (v : ℝ≥0)
    (P : Measure X) [IsProbabilityMeasure P] :
    mechanismRisk (gaussianMechanism (boundedVectorMean f n)
        (boundedVectorMean_measurable f hf n) v) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂P‖ ^ 2)) ≤
        ENNReal.ofReal (2 * (B ^ 2 / n + d * (v : ℝ))) := by
  refine vectorMean_addNoise_risk _ (coordinateGaussian 0 v) (by positivity) ?_
    f hf hB hfB hn P (fun S => (gaussianMechanism_apply _ _ _ _).trans (coordinateGaussian_eq_add_noise _ _))
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((coordinateGaussian_memLp (0 : E d) v 2 (by norm_num)).integrable_norm_pow')
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), coordinateGaussian_norm_sq_integral]

private theorem exists_vectorRelativeGaussianRelease_reads_mean (f : X → E d) (hf : Measurable f) {B ε δ : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    ∃ M : Mechanism X (E d) n, IsApproxDP M ε δ ∧ IsVectorEmpiricalMeanRelease f M ∧
      ∀ P : ProbabilityMeasure X,
        mechanismRisk M (iidLaw (P : Measure X) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤
          ENNReal.ofReal (2 * (B ^ 2 / n) +
            512 * B ^ 2 * (d : ℝ) * relativeGaussianLog ε δ / ((n : ℝ) * (Real.exp ε - 1)) ^ 2) := by
  let Δ := 2 * B / n
  let J := relativeGaussianLog ε δ
  let w := Real.exp ε - 1
  let v : ℝ≥0 := ⟨(Δ / (w / (8 * Real.sqrt J))) ^ 2, sq_nonneg _⟩
  refine ⟨gaussianMechanism (boundedVectorMean f n) (boundedVectorMean_measurable f hf n) v,
    isApproxDP_gaussianMechanism_relative _ _ Δ (by positivity) hε hε1 hδ
      (fun _ _ h => boundedVectorMean_sensitivity f hfB h.symm),
    vectorMean_gaussian_reads_mean f hf v, fun P => ?_⟩
  refine (boundedVectorMean_gaussian_risk f hf hB hfB hn v (P : Measure X)).trans_eq ?_
  congr 1
  have hJ : 0 < J := by
    dsimp [J, relativeGaussianLog]
    linarith [le_max_left (0 : ℝ) (Real.log ((Real.exp ε - 1) / δ))]
  have hw : 0 < w := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change 2 * (B ^ 2 / n + d * ((Δ / (w / (8 * Real.sqrt J))) ^ 2)) =
    2 * (B ^ 2 / n) + 512 * B ^ 2 * d * J / ((n : ℝ) * w) ^ 2
  simp only [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hJ.le]
  dsimp [Δ]
  field_simp
  ring

/-- The relative-scale Gaussian mechanism for bounded vector records. -/
theorem exists_vectorRelativeGaussianRelease (f : X → E d) (hf : Measurable f) {B ε δ : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    ∃ M : Mechanism X (E d) n, IsApproxDP M ε δ ∧
      ∀ P : ProbabilityMeasure X,
        mechanismRisk M (iidLaw (P : Measure X) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤
          ENNReal.ofReal (2 * (B ^ 2 / n) +
            512 * B ^ 2 * (d : ℝ) * relativeGaussianLog ε δ / ((n : ℝ) * (Real.exp ε - 1)) ^ 2) := by
  obtain ⟨M, hM, _, hR⟩ := exists_vectorRelativeGaussianRelease_reads_mean f hf hB hfB hn hε hε1 hδ
  exact ⟨M, hM, hR⟩

private theorem exists_vectorAdditiveGaussianRelease_reads_mean (f : X → E d) (hf : Measurable f) {B δ : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ M : Mechanism X (E d) n, IsApproxDP M 0 δ ∧ IsVectorEmpiricalMeanRelease f M ∧
      ∀ P : ProbabilityMeasure X,
        mechanismRisk M (iidLaw (P : Measure X) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤
          ENNReal.ofReal (2 * (B ^ 2 / n) + 32 * B ^ 2 * (d : ℝ) / ((n : ℝ) * δ) ^ 2) := by
  let Δ := 2 * B / n
  let v : ℝ≥0 := ⟨(Δ / (δ / 2)) ^ 2, sq_nonneg _⟩
  refine ⟨gaussianMechanism (boundedVectorMean f n) (boundedVectorMean_measurable f hf n) v,
    isApproxDP_gaussianMechanism_additive _ _ Δ (by positivity) hδ hδ1
      (fun _ _ h => boundedVectorMean_sensitivity f hfB h.symm),
    vectorMean_gaussian_reads_mean f hf v, fun P => ?_⟩
  refine (boundedVectorMean_gaussian_risk f hf hB hfB hn v (P : Measure X)).trans_eq ?_
  congr 1
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change 2 * (B ^ 2 / n + d * ((Δ / (δ / 2)) ^ 2)) =
    2 * (B ^ 2 / n) + 32 * B ^ 2 * d / ((n : ℝ) * δ) ^ 2
  dsimp [Δ]
  field_simp
  ring

/-- The additive-only Gaussian mechanism for bounded vector records. -/
theorem exists_vectorAdditiveGaussianRelease (f : X → E d) (hf : Measurable f) {B δ : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ M : Mechanism X (E d) n, IsApproxDP M 0 δ ∧
      ∀ P : ProbabilityMeasure X,
        mechanismRisk M (iidLaw (P : Measure X) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤
          ENNReal.ofReal (2 * (B ^ 2 / n) + 32 * B ^ 2 * (d : ℝ) / ((n : ℝ) * δ) ^ 2) := by
  obtain ⟨M, hM, _, hR⟩ := exists_vectorAdditiveGaussianRelease_reads_mean f hf hB hfB hn hδ hδ1
  exact ⟨M, hM, hR⟩


private def vectorRadialLaplaceRelease (f : X → E d) (hf : Measurable f)
    (hd : 0 < d) {b : ℝ} (hb : 0 < b) : Mechanism X (E d) n := by
  letI := radialLaplaceLaw_probability hd hb
  let q := fun t : Dataset X n × E d => boundedVectorMean f n t.1 + t.2
  have hq : Measurable q := ((boundedVectorMean_measurable f hf n).comp measurable_fst).add measurable_snd
  exact ⟨averagedKernel (Kernel.deterministic q hq) (radialLaplaceLaw d b), inferInstance⟩

private theorem vectorRadialLaplaceRelease_apply (f : X → E d) (hf : Measurable f)
    (hd : 0 < d) {b : ℝ} (hb : 0 < b) (S : Dataset X n) :
    (vectorRadialLaplaceRelease f hf hd hb).kernel S =
      radialLaplaceLocationLaw b (boundedVectorMean f n S) := by
  letI := radialLaplaceLaw_probability hd hb
  let q := fun t : Dataset X n × E d => boundedVectorMean f n t.1 + t.2
  have hq : Measurable q := ((boundedVectorMean_measurable f hf n).comp measurable_fst).add measurable_snd
  change averagedKernel (Kernel.deterministic q hq) (radialLaplaceLaw d b) S = _
  rw [averagedKernel_apply]
  have hK : (Kernel.deterministic q hq).comap (fun z => (S, z)) (by fun_prop) =
      Kernel.deterministic (fun z => boundedVectorMean f n S + z) (by fun_prop) := by
    ext z A hA
    simp only [Kernel.comap_apply, Kernel.deterministic_apply, q]
  rw [hK, Measure.deterministic_comp_eq_map]
  rfl

private theorem vectorRadialLaplaceRelease_isApproxDP (f : X → E d) (hf : Measurable f)
    (hd : 0 < d) {B b ε : ℝ} (hb : 0 < b) (hfB : ∀ x, ‖f x‖ ≤ B)
    (hbε : ε * b = 2 * B / n) :
    IsApproxDP (vectorRadialLaplaceRelease (n := n) f hf hd hb) ε 0 := by
  intro S T hST A hA
  let q := boundedVectorMean f n
  have hqST : ‖q S - q T‖ ≤ 2 * B / n := boundedVectorMean_sensitivity f hfB hST
  have hdens (c : E d) :
      Measurable (fun y => ENNReal.ofReal (radialLaplacePDF d b (y - c))) :=
    ((radialLaplacePDF_continuous d b).measurable.comp (measurable_id.sub measurable_const)).ennreal_ofReal
  rw [vectorRadialLaplaceRelease_apply, vectorRadialLaplaceRelease_apply,
    radialLaplaceLocationLaw_density, radialLaplaceLocationLaw_density,
    withDensity_apply _ hA, withDensity_apply _ hA]
  simp only [approxDPFactor, approxDPDefect, ENNReal.ofReal_zero, add_zero]
  rw [← lintegral_const_mul _ (hdens (q T))]
  apply lintegral_mono
  intro y
  have htri : ‖y - q T‖ ≤ ‖y - q S‖ + 2 * B / n := by
    rw [← sub_add_sub_cancel y (q S) (q T)]
    exact (norm_add_le _ _).trans (add_le_add_right hqST _)
  have harg : -‖y - q S‖ / b ≤ ε + -‖y - q T‖ / b := by
    apply (div_le_iff₀ hb).mpr
    rw [add_mul, div_mul_cancel₀ _ hb.ne', hbε]
    linarith
  change ENNReal.ofReal (radialLaplacePDF d b (y - q S)) ≤
    ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (radialLaplacePDF d b (y - q T))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  unfold radialLaplacePDF radialLaplaceWeight
  rw [← mul_div_assoc, ← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg)
    (radialLaplaceWeight_integral_pos hd hb).le

private theorem exists_vectorRadialLaplaceRelease_reads_mean (f : X → E d) (hf : Measurable f)
    {B ε : ℝ} (hB : 0 < B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n) (hd : 0 < d)
    (hε : 0 < ε) :
    ∃ M : Mechanism X (E d) n, IsApproxDP M ε 0 ∧ IsVectorEmpiricalMeanRelease f M ∧
      ∀ P : ProbabilityMeasure X,
        mechanismRisk M (iidLaw (P : Measure X) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤
          ENNReal.ofReal (2 * (B ^ 2 / n) + 8 * B ^ 2 * (d : ℝ) * ((d : ℝ) + 1) /
            ((n : ℝ) * ε) ^ 2) := by
  let b := (2 * B / n) / ε
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb : 0 < b := by dsimp [b]; positivity
  have hbε : ε * b = 2 * B / n := by
    dsimp [b]
    rw [mul_div_left_comm, div_self hε.ne', mul_one]
  letI := radialLaplaceLaw_probability hd hb
  refine ⟨vectorRadialLaplaceRelease f hf hd hb,
    vectorRadialLaplaceRelease_isApproxDP f hf hd hb hfB hbε, ?_, fun P => ?_⟩
  · refine ⟨vectorMeanNoiseChannel (radialLaplaceLaw d b), inferInstance, fun S => ?_⟩
    rw [vectorRadialLaplaceRelease_apply, vectorMeanNoiseChannel_apply]
    rfl
  have hbound := vectorMean_addNoise_risk (vectorRadialLaplaceRelease f hf hd hb)
    (radialLaplaceLaw d b) (V := b ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) (by positivity)
    (radialLaplaceLaw_lintegral_norm_sq hd hb).le f hf hB.le hfB hn (P : Measure X)
    (vectorRadialLaplaceRelease_apply f hf hd hb)
  refine hbound.trans_eq ?_
  congr 1
  dsimp [b]
  field_simp
  ring

/-- The pure-private radial Laplace mechanism gives a squared dimension cost. -/
theorem exists_vectorRadialLaplaceRelease (f : X → E d) (hf : Measurable f)
    {B ε : ℝ} (hB : 0 < B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n) (hd : 0 < d)
    (hε : 0 < ε) :
    ∃ M : Mechanism X (E d) n, IsApproxDP M ε 0 ∧
      ∀ P : ProbabilityMeasure X,
        mechanismRisk M (iidLaw (P : Measure X) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤
          ENNReal.ofReal (2 * (B ^ 2 / n) + 8 * B ^ 2 * (d : ℝ) * ((d : ℝ) + 1) /
            ((n : ℝ) * ε) ^ 2) := by
  obtain ⟨M, hM, _, hR⟩ := exists_vectorRadialLaplaceRelease_reads_mean f hf hB hfB hn hd hε
  exact ⟨M, hM, hR⟩

private theorem sq_scaled_div_le {x a L k : ℝ} (hx : 0 ≤ x)
    (ha : 0 < a) (hL : 0 < L) (hLa : L ≤ k * a) :
    x / a ^ 2 ≤ k ^ 2 * x / L ^ 2 := by
  have hp : L ^ 2 ≤ (k * a) ^ 2 := pow_le_pow_left₀ hL.le hLa 2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ ≤ x * (k * a) ^ 2 := mul_le_mul_of_nonneg_left hp hx
    _ = _ := by ring

private theorem vectorMeanRisk_le_cap {r : ℝ≥0∞} {B C a : ℝ} (hC : 1 ≤ C)
    (hzero : r ≤ ENNReal.ofReal (B ^ 2)) (hnoise : r ≤ ENNReal.ofReal (C * B ^ 2 * a)) :
    r ≤ ENNReal.ofReal (C * B ^ 2 * min 1 a) := by
  rw [mul_min_of_nonneg _ _ (by positivity), ENNReal.ofReal_min]
  refine le_min ?_ hnoise
  refine hzero.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg B)]

private theorem vector_expm1_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp ε - 1 ≤ 2 * ε := by
  have h : Real.exp ((1 - ε) • (0 : ℝ) + ε • (1 : ℝ)) ≤
      (1 - ε) • Real.exp 0 + ε • Real.exp 1 :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hε1) hε (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  nlinarith [mul_nonneg hε (sub_nonneg.mpr Real.exp_one_lt_three.le)]

private theorem scaledSamplingRisk_le (B : ℝ) (n : ℕ) {C : ℝ} (hC : 2 ≤ C) :
    2 * (B ^ 2 / n) ≤ C * B ^ 2 * (1 / (n : ℝ)) := calc
  _ ≤ C * (B ^ 2 / n) := mul_le_mul_of_nonneg_right hC (by positivity)
  _ = _ := by ring

/-- The capped logarithmic upper bound using only the empirical mean of the
records as input to the release. -/
theorem vectorEmpiricalMeanMinimaxRisk_le_logRate (f : X → E d) (hf : Measurable f) {B ε δ : ℝ}
    (hB : 0 < B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n) (hd : 0 < d)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hL : 0 < vectorMeanPrivacyScale n ε δ) :
    vectorEmpiricalMeanMinimaxRisk f n ε δ ≤ ENNReal.ofReal (2048 * B ^ 2 *
      min 1 (1 / (n : ℝ) + (d : ℝ) * vectorMeanPrivacyLog d ε δ /
        vectorMeanPrivacyScale n ε δ ^ 2)) := by
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let w := Real.exp ε - 1
  let a := (n : ℝ) * w
  let t := (n : ℝ) * δ
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd.ne')
  have hw : 0 ≤ w := sub_nonneg.mpr (Real.one_le_exp hε)
  have hL' : L = a + t := by
    simp only [L, a, t, w, vectorMeanPrivacyScale, mul_add]
  apply vectorMeanRisk_le_cap (by norm_num) (vectorEmpiricalMeanMinimaxRisk_le_radius f hB.le hfB hε hδ)
  change vectorEmpiricalMeanMinimaxRisk f n ε δ ≤ ENNReal.ofReal
    (2048 * B ^ 2 * (1 / (n : ℝ) + d * J / L ^ 2))
  have hsampling := scaledSamplingRisk_le B n (by norm_num : (2 : ℝ) ≤ 2048)
  have hpure (hε' : 0 < ε) (hδw : δ ≤ w) (hJ : J = d) :
      vectorEmpiricalMeanMinimaxRisk f n ε δ ≤
        ENNReal.ofReal (2048 * B ^ 2 * (1 / (n : ℝ) + d * J / L ^ 2)) := by
    obtain ⟨M, hM, hfM, hR⟩ := exists_vectorRadialLaplaceRelease_reads_mean f hf hB hfB hn hd hε'
    refine (vectorEmpiricalMeanMinimaxRisk_le_release f M (isApproxDP_mono M hM le_rfl hδ) hfM _ hR).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hLe : L ≤ 4 * ((n : ℝ) * ε) := by
      rw [hL']
      have hdw := mul_le_mul_of_nonneg_left hδw hn'.le
      have hwe := mul_le_mul_of_nonneg_left (vector_expm1_le hε hε1) hn'.le
      dsimp [a, t, w] at *
      nlinarith
    have hterm := sq_scaled_div_le (x := 8 * B ^ 2 * (d : ℝ) * ((d : ℝ) + 1))
      (by positivity) (by positivity) (show 0 < L from hL) hLe
    have haux : 4 ^ 2 * (8 * B ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) ≤ 2048 * B ^ 2 * d * J := by
      rw [hJ]
      nlinarith [mul_nonneg (show 0 ≤ B ^ 2 * (d : ℝ) by positivity) (sub_nonneg.mpr hd')]
    have hcost : 8 * B ^ 2 * (d : ℝ) * (d + 1) / ((n : ℝ) * ε) ^ 2 ≤
        2048 * B ^ 2 * (d * J / L ^ 2) := calc
      _ ≤ _ := hterm
      _ ≤ (2048 * B ^ 2 * d * J) / L ^ 2 := div_le_div_of_nonneg_right haux (sq_nonneg L)
      _ = _ := by ring
    nlinarith only [hsampling, hcost]
  by_cases hδ0 : δ = 0
  · have hε' : 0 < ε := by
      by_contra! hε'
      have he : ε = 0 := hε'.antisymm hε
      simp [he, hδ0, vectorMeanPrivacyScale] at hL
    exact hpure hε' (hδ0 ▸ hw) (by simp [J, vectorMeanPrivacyLog, hδ0])
  have hδ' : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
  by_cases hδw : δ ≤ w
  · have hε' : 0 < ε := Real.one_lt_exp_iff.mp (by dsimp [w] at hδw; linarith)
    by_cases hJd : relativeGaussianLog ε δ ≤ d
    · have hJ : J = relativeGaussianLog ε δ := by
        simp [J, vectorMeanPrivacyLog, hδ0, min_eq_right hJd]
      obtain ⟨M, hM, hfM, hR⟩ := exists_vectorRelativeGaussianRelease_reads_mean f hf hB.le hfB hn hε' hε1 hδ'
      refine (vectorEmpiricalMeanMinimaxRisk_le_release f M hM hfM _ hR).trans (ENNReal.ofReal_le_ofReal ?_)
      have ha : 0 < a := mul_pos hn' (hδ'.trans_le hδw)
      have hLa : L ≤ 2 * a := by
        rw [hL']
        have hta : t ≤ a := mul_le_mul_of_nonneg_left hδw hn'.le
        linarith
      rw [hJ]
      have hJnonneg : 0 ≤ relativeGaussianLog ε δ := by
        unfold relativeGaussianLog
        linarith [le_max_left (0 : ℝ) (Real.log (w / δ))]
      have hterm := sq_scaled_div_le (x := 512 * B ^ 2 * (d : ℝ) * relativeGaussianLog ε δ)
        (mul_nonneg (by positivity) hJnonneg) ha (show 0 < L from hL) hLa
      have hcost : 512 * B ^ 2 * (d : ℝ) * relativeGaussianLog ε δ / a ^ 2 ≤
          2048 * B ^ 2 * (d * relativeGaussianLog ε δ / L ^ 2) := by
        calc
          _ ≤ _ := hterm
          _ = _ := by ring
      change 2 * (B ^ 2 / n) + 512 * B ^ 2 * (d : ℝ) * relativeGaussianLog ε δ / a ^ 2 ≤ _
      nlinarith only [hsampling, hcost]
    · exact hpure hε' hδw (by simp [J, vectorMeanPrivacyLog, hδ0, min_eq_left (le_of_not_ge hJd)])
  · have hwd : w ≤ δ := le_of_not_ge hδw
    have hlog : relativeGaussianLog ε δ = 1 := by
      have hquot := (div_le_one hδ').mpr hwd
      rcases eq_or_lt_of_le hw with hw0 | hw'
      · simp [relativeGaussianLog, ← show w = Real.exp ε - 1 from rfl, ← hw0]
      · have hlog := Real.log_nonpos (div_nonneg hw hδ) hquot
        simp [relativeGaussianLog, ← show w = Real.exp ε - 1 from rfl, max_eq_left hlog]
    have hJ : J = 1 := by simp [J, vectorMeanPrivacyLog, hδ0, hlog, min_eq_right hd']
    obtain ⟨M, hM, hfM, hR⟩ := exists_vectorAdditiveGaussianRelease_reads_mean f hf hB.le hfB hn hδ' hδ1
    refine (vectorEmpiricalMeanMinimaxRisk_le_release f M (isApproxDP_mono M hM hε le_rfl) hfM _ hR).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have ht : 0 < t := mul_pos hn' hδ'
    have hLt : L ≤ 2 * t := by
      rw [hL']
      have hat : a ≤ t := mul_le_mul_of_nonneg_left hwd hn'.le
      linarith
    have hterm := sq_scaled_div_le (x := 32 * B ^ 2 * (d : ℝ)) (by positivity)
      ht (show 0 < L from hL) hLt
    have hcost : 32 * B ^ 2 * (d : ℝ) / t ^ 2 ≤ 2048 * B ^ 2 * (d / L ^ 2) := calc
      _ ≤ _ := hterm
      _ ≤ (2048 * B ^ 2 * d) / L ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg L)
        nlinarith [show 0 ≤ B ^ 2 * (d : ℝ) by positivity]
      _ = _ := by ring
    rw [hJ, mul_one]
    change 2 * (B ^ 2 / n) + 32 * B ^ 2 * (d : ℝ) / t ^ 2 ≤ _
    nlinarith only [hsampling, hcost]

/-- The upper half of the relative-logarithmic, pure-DP and high-dimensional
logarithmic bounds, for every bounded Euclidean record domain. -/
theorem vectorMeanMinimaxRisk_le_logRate (f : X → E d) (hf : Measurable f) {B ε δ : ℝ}
    (hB : 0 < B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n) (hd : 0 < d)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hL : 0 < vectorMeanPrivacyScale n ε δ) :
    vectorMeanMinimaxRisk f n ε δ ≤ ENNReal.ofReal (2048 * B ^ 2 *
      min 1 (1 / (n : ℝ) + (d : ℝ) * vectorMeanPrivacyLog d ε δ /
        vectorMeanPrivacyScale n ε δ ^ 2)) := by
  exact (vectorMeanMinimaxRisk_le_empiricalMean f n ε δ).trans
    (vectorEmpiricalMeanMinimaxRisk_le_logRate f hf hB hfB hn hd hε hε1 hδ hδ1 hL)

/-- The upper half of the additive-dominated rate, using a Gaussian release
when dimension is at most the effective budget and a subsample otherwise. -/
theorem vectorMeanMinimaxRisk_le_additiveRate (f : X → E d) (hf : Measurable f) {B ε δ : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδw : Real.exp ε - 1 ≤ δ) :
    vectorMeanMinimaxRisk f n ε δ ≤ ENNReal.ofReal (128 * B ^ 2 *
      min 1 (1 / (n : ℝ) + 1 / vectorMeanPrivacyScale n ε δ *
        min 1 ((d : ℝ) / vectorMeanPrivacyScale n ε δ))) := by
  let L := vectorMeanPrivacyScale n ε δ
  let t := (n : ℝ) * δ
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : 0 < t := mul_pos hn' hδ
  have hw : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hL : 0 < L := mul_pos hn' (by linarith)
  have hLt : L ≤ 2 * t := by
    dsimp [L, vectorMeanPrivacyScale, t]
    nlinarith [mul_le_mul_of_nonneg_left hδw hn'.le]
  change _ ≤ ENNReal.ofReal (128 * B ^ 2 * min 1 (1 / (n : ℝ) + 1 / L * min 1 (d / L)))
  apply vectorMeanRisk_le_cap (by norm_num)
    (vectorMeanMinimaxRisk_le_radius f hB hfB hε hδ.le)
  by_cases hd : (d : ℝ) ≤ L
  · have hdL := (div_le_one hL).mpr hd
    rw [min_eq_right hdL, show 1 / L * ((d : ℝ) / L) = d / L ^ 2 by ring]
    obtain ⟨M, hM, hR⟩ := exists_vectorAdditiveGaussianRelease f hf hB hfB hn hδ hδ1
    refine (vectorMeanMinimaxRisk_le_release f M (isApproxDP_mono M hM hε le_rfl) _ hR).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hsmall := sq_scaled_div_le (x := 32 * B ^ 2 * (d : ℝ)) (by positivity) ht hL hLt
    have hsampling := scaledSamplingRisk_le B n (by norm_num : (2 : ℝ) ≤ 128)
    have hcost : 32 * B ^ 2 * (d : ℝ) / t ^ 2 ≤ 128 * B ^ 2 * (d / L ^ 2) := calc
      _ ≤ _ := hsmall
      _ = _ := by ring
    change 2 * (B ^ 2 / n) + 32 * B ^ 2 * (d : ℝ) / t ^ 2 ≤ _
    nlinarith only [hsampling, hcost]
  · have hLd := (one_le_div hL).mpr (le_of_not_ge hd)
    rw [min_eq_left hLd, mul_one]
    obtain ⟨M, hM, hR⟩ := exists_vectorSubsampleRelease hn f hf hB hfB hδ hδ1
    refine (vectorMeanMinimaxRisk_le_release f M (isApproxDP_mono M hM hε le_rfl) _ hR).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hi : t⁻¹ ≤ 2 / L := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht hL, one_mul]
      exact hLt
    calc
      2 * B ^ 2 * min 1 t⁻¹ ≤ 2 * B ^ 2 * t⁻¹ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ 2 * B ^ 2 * (2 / L) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 4 * B ^ 2 * (1 / L) := by ring
      _ ≤ 128 * B ^ 2 * (1 / L) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg B]
      _ ≤ 128 * B ^ 2 * (1 / (n : ℝ) + 1 / L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_add_of_nonneg_left (by positivity)

/-- The relative-logarithmic and pure-DP upper bounds on the full sign cube,
bounded cube and Euclidean ball. -/
theorem vectorMinimaxRisk_logRate_upper (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hL : 0 < vectorMeanPrivacyScale n ε δ) :
    let a := min 1 (1 / (n : ℝ) + (d : ℝ) * vectorMeanPrivacyLog d ε δ /
      vectorMeanPrivacyScale n ε δ ^ 2)
    vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a) ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a) ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * a) := by
  have hs : Measurable (vectorSignRecordValue (d := d)) := measurable_of_finite _
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨?_, ?_, ?_⟩
  · have h := vectorMeanMinimaxRisk_le_logRate vectorSignRecordValue hs
      (Real.sqrt_pos.2 hd') (fun x => (vectorSignRecordValue_norm x).le) hn hd hε hε1 hδ hδ1 hL
    rwa [Real.sq_sqrt hd'.le] at h
  · have h := vectorMeanMinimaxRisk_le_logRate (fun x : VectorCubeRecord d => x.val)
      measurable_subtype_coe (Real.sqrt_pos.2 hd') vectorCubeRecord_norm_le hn hd hε hε1 hδ hδ1 hL
    rwa [Real.sq_sqrt hd'.le] at h
  · simpa only [vectorBallMinimaxRisk, one_pow, mul_one] using
      vectorMeanMinimaxRisk_le_logRate (fun x : VectorBallRecord d => x.val)
        measurable_subtype_coe zero_lt_one (fun x => x.property) hn hd hε hε1 hδ hδ1 hL

/-- The empirical-mean-only upper bounds on all three record domains. -/
theorem vectorEmpiricalMeanMinimaxRisk_logRate_upper (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hL : 0 < vectorMeanPrivacyScale n ε δ) :
    let a := min 1 (1 / (n : ℝ) + (d : ℝ) * vectorMeanPrivacyLog d ε δ /
      vectorMeanPrivacyScale n ε δ ^ 2)
    vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ ≤ ENNReal.ofReal (2048 * d * a) ∧
      vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ ≤ ENNReal.ofReal (2048 * d * a) ∧
      vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ ≤ ENNReal.ofReal (2048 * a) := by
  have hs : Measurable (vectorSignRecordValue (d := d)) := measurable_of_finite _
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨?_, ?_, ?_⟩
  · have h := vectorEmpiricalMeanMinimaxRisk_le_logRate vectorSignRecordValue hs
      (Real.sqrt_pos.2 hd') (fun x => (vectorSignRecordValue_norm x).le) hn hd hε hε1 hδ hδ1 hL
    rwa [Real.sq_sqrt hd'.le] at h
  · have h := vectorEmpiricalMeanMinimaxRisk_le_logRate (fun x : VectorCubeRecord d => x.val)
      measurable_subtype_coe (Real.sqrt_pos.2 hd') vectorCubeRecord_norm_le hn hd hε hε1 hδ hδ1 hL
    rwa [Real.sq_sqrt hd'.le] at h
  · simpa only [one_pow, mul_one] using
      vectorEmpiricalMeanMinimaxRisk_le_logRate (fun x : VectorBallRecord d => x.val)
        measurable_subtype_coe zero_lt_one (fun x => x.property) hn hd hε hε1 hδ hδ1 hL

/-- The additive-dominated upper bounds on all three full record domains. -/
theorem vectorMinimaxRisk_additiveRate_upper (d n : ℕ) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδw : Real.exp ε - 1 ≤ δ) :
    let L := vectorMeanPrivacyScale n ε δ
    let a := min 1 (1 / (n : ℝ) + 1 / L * min 1 ((d : ℝ) / L))
    vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (128 * d * a) ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (128 * d * a) ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (128 * a) := by
  have hs : Measurable (vectorSignRecordValue (d := d)) := measurable_of_finite _
  have hd : 0 ≤ (d : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := vectorMeanMinimaxRisk_le_additiveRate vectorSignRecordValue hs
      (Real.sqrt_nonneg d) (fun x => (vectorSignRecordValue_norm x).le) hn hε hδ hδ1 hδw
    rwa [Real.sq_sqrt hd] at h
  · have h := vectorMeanMinimaxRisk_le_additiveRate (fun x : VectorCubeRecord d => x.val)
      measurable_subtype_coe (Real.sqrt_nonneg d) vectorCubeRecord_norm_le hn hε hδ hδ1 hδw
    rwa [Real.sq_sqrt hd] at h
  · simpa only [vectorBallMinimaxRisk, one_pow, mul_one] using
      vectorMeanMinimaxRisk_le_additiveRate (fun x : VectorBallRecord d => x.val)
        measurable_subtype_coe zero_le_one (fun x => x.property) hn hε hδ hδ1 hδw


/-- A binary mixture with a coin independent of the input. -/
private def vectorMeanReleaseMixture {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (a b : ℝ≥0∞) (K L : Kernel A Y) : Kernel A Y where
  toFun x := a • K x + b • L x
  measurable' := by
    apply Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ((K.measurable_coe hs).const_mul a).add ((L.measurable_coe hs).const_mul b)

private theorem vectorMeanReleaseMixture_markov {A Y : Type*}
    [MeasurableSpace A] [MeasurableSpace Y] {a b : ℝ≥0∞}
    (hab : a + b = 1) (K L : Kernel A Y) [IsMarkovKernel K] [IsMarkovKernel L] :
    IsMarkovKernel (vectorMeanReleaseMixture a b K L) := by
  constructor
  intro x
  constructor
  change (a • K x + b • L x) Set.univ = 1
  simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one] using hab

private theorem vectorMeanReleaseHalfDefect (f : X → E d) (hf : Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n) :
    ∃ M : Mechanism X (E d) n, IsApproxDP M 0 (1 / 2) ∧ IsVectorEmpiricalMeanRelease f M ∧
      ∀ P : ProbabilityMeasure X,
        mechanismRisk M (iidLaw (P : Measure X) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤
          ENNReal.ofReal (2 * (B ^ 2 / n) + 128 * B ^ 2 * min 1 ((d : ℝ) / (n : ℝ) ^ 2)) := by
  let v := (d : ℝ) / (n : ℝ) ^ 2
  let c := 2 * (B ^ 2 / (n : ℝ)) + 128 * B ^ 2 * v
  have hS : 0 ≤ B ^ 2 / (n : ℝ) := by positivity
  by_cases hbetter : c ≤ B ^ 2
  · obtain ⟨M, hM, hfM, hR⟩ :=
      exists_vectorAdditiveGaussianRelease_reads_mean f hf hB hfB hn
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    refine ⟨M, hM, hfM, fun P => (hR P).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have he : 2 * (B ^ 2 / (n : ℝ)) + 32 * B ^ 2 * (d : ℝ) /
        ((n : ℝ) * (1 / 2)) ^ 2 = c := by
      unfold c v
      ring
    rw [he]
    change c ≤ 2 * (B ^ 2 / (n : ℝ)) + 128 * B ^ 2 * min 1 v
    by_cases hcap : v ≤ 1
    · simp only [min_eq_right hcap, c, le_rfl]
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hcap))]
      nlinarith only [hS, hbetter, sq_nonneg B]
  · let M := Mechanism.deterministic (fun _ : Dataset X n => (0 : E d)) measurable_const
    refine ⟨M, isApproxDP_constant 0 0 (1 / 2) (by norm_num) (by norm_num),
      ⟨Kernel.const _ (Measure.dirac 0), inferInstance, fun _ => rfl⟩, fun P => ?_⟩
    unfold M
    rw [mechanismRisk_deterministic _ measurable_const _ _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one, zero_sub, norm_neg]
    apply ENNReal.ofReal_le_ofReal
    have hm : ‖∫ x, f x ∂(P : Measure X)‖ ≤ B := by
      simpa using norm_integral_le_of_norm_le_const (μ := (P : Measure X)) (ae_of_all _ hfB)
    have h := (sq_le_sq₀ (norm_nonneg _) hB).2 hm
    change _ ≤ 2 * (B ^ 2 / (n : ℝ)) + 128 * B ^ 2 * min 1 v
    by_cases hcap : v ≤ 1
    · rw [min_eq_right hcap]
      exact h.trans (le_of_lt (lt_of_not_ge hbetter))
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hcap))]
      nlinarith only [hS, h, sq_nonneg B]

/-- At large additive budgets, use a half-budget private release (the better
of zero and calibrated Gaussian noise) with probability `2(1 − δ)`, and
otherwise output the exact empirical mean. The actual release is still in
the empirical-mean-only class at every database. -/
theorem exists_vectorEmpiricalMeanRelease_largeDefect (f : X → E d) (hf : Measurable f)
    {B δ : ℝ} (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n)
    (hδ : 1 / 2 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ M : Mechanism X (E d) n, IsApproxDP M 0 δ ∧ IsVectorEmpiricalMeanRelease f M ∧
      (∃ M₀ : Mechanism X (E d) n, IsApproxDP M₀ 0 (1 / 2) ∧
        IsVectorEmpiricalMeanRelease f M₀ ∧
        ∀ S : Dataset X n, M.kernel S = ENNReal.ofReal (2 * (1 - δ)) • M₀.kernel S +
          ENNReal.ofReal (2 * δ - 1) • Measure.dirac (boundedVectorMean f n S)) ∧
      ∀ P : ProbabilityMeasure X,
        mechanismRisk M (iidLaw (P : Measure X) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤
          ENNReal.ofReal (2 * (B ^ 2 / n) +
            256 * (1 - δ) * B ^ 2 * min 1 ((d : ℝ) / (n : ℝ) ^ 2)) := by
  let a : ℝ := 2 * (1 - δ)
  let b : ℝ := 2 * δ - 1
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hab : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha0 hb0, show a + b = 1 by dsimp [a, b]; ring]
    simp
  obtain ⟨M₀, hM₀, hfM₀, hR₀⟩ := vectorMeanReleaseHalfDefect f hf hB hfB hn
  let M₁ := Mechanism.deterministic (boundedVectorMean f n) (boundedVectorMean_measurable f hf n)
  let M : Mechanism X (E d) n :=
    ⟨vectorMeanReleaseMixture (ENNReal.ofReal a) (ENNReal.ofReal b) M₀.kernel M₁.kernel,
      vectorMeanReleaseMixture_markov hab _ _⟩
  have hkernel (S : Dataset X n) :
      M.kernel S = ENNReal.ofReal a • M₀.kernel S + ENNReal.ofReal b • M₁.kernel S := rfl
  have hprivacy : IsApproxDP M 0 δ := by
    intro S T hST A hA
    have h0 := hM₀ S T hST A hA
    simp only [approxDPFactor, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      approxDPDefect] at h0
    have h1 : M₁.kernel S A ≤ 1 := by
      calc
        _ ≤ M₁.kernel S Set.univ := measure_mono (Set.subset_univ _)
        _ = _ := measure_univ
    rw [hkernel S, hkernel T]
    simp only [approxDPFactor, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      approxDPDefect, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have he : ENNReal.ofReal a * ENNReal.ofReal (1 / 2) + ENNReal.ofReal b = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_add (by positivity) hb0]
      congr 1
      dsimp [a, b]
      ring
    calc
      _ ≤ ENNReal.ofReal a * (M₀.kernel T A + ENNReal.ofReal (1 / 2)) +
          ENNReal.ofReal b * 1 :=
        add_le_add (mul_le_mul_right h0 _) (mul_le_mul_right h1 _)
      _ = ENNReal.ofReal a * M₀.kernel T A + ENNReal.ofReal δ := by
        rw [mul_add, mul_one, add_assoc, he]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right bot_le
  have hmean : IsVectorEmpiricalMeanRelease f M := by
    obtain ⟨K, hK, hKapply⟩ := hfM₀
    letI : IsMarkovKernel K := hK
    let L : Kernel (E d) (E d) := Kernel.deterministic id measurable_id
    refine ⟨vectorMeanReleaseMixture (ENNReal.ofReal a) (ENNReal.ofReal b) K L,
      vectorMeanReleaseMixture_markov hab _ _, ?_⟩
    intro S
    rw [hkernel S, hKapply S]
    rfl
  refine ⟨M, hprivacy, hmean, ⟨M₀, hM₀, hfM₀, fun S => hkernel S⟩, fun P => ?_⟩
  let μ := iidLaw (P : Measure X) n
  let L := fun z : E d => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)
  have hL : Measurable L := by unfold L; fun_prop
  have hR₁ : mechanismRisk M₁ μ L ≤ ENNReal.ofReal (B ^ 2 / (n : ℝ)) := by
    unfold M₁
    rw [mechanismRisk_deterministic _ (boundedVectorMean_measurable f hf n) _ _ hL]
    exact boundedVectorMean_sampling f hf hB hfB (P : Measure X) hn
  have hM : mechanismRisk M μ L =
      ENNReal.ofReal a * mechanismRisk M₀ μ L + ENNReal.ofReal b * mechanismRisk M₁ μ L := by
    unfold mechanismRisk
    simp_rw [hkernel, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    have hμ₀ : Measurable (fun S => ∫⁻ z, L z ∂M₀.kernel S) :=
      hL.lintegral_kernel
    have hμ₁ : Measurable (fun S => ∫⁻ z, L z ∂M₁.kernel S) :=
      hL.lintegral_kernel
    rw [lintegral_add_left (hμ₀.const_mul _), lintegral_const_mul _ hμ₀,
      lintegral_const_mul _ hμ₁]
  rw [hM]
  have hS : 0 ≤ B ^ 2 / (n : ℝ) := by positivity
  have hV : 0 ≤ min 1 ((d : ℝ) / (n : ℝ) ^ 2) := le_min (by norm_num) (by positivity)
  calc
    _ ≤ ENNReal.ofReal a *
        ENNReal.ofReal (2 * (B ^ 2 / n) + 128 * B ^ 2 * min 1 ((d : ℝ) / (n : ℝ) ^ 2)) +
        ENNReal.ofReal b * ENNReal.ofReal (B ^ 2 / n) :=
      add_le_add (mul_le_mul_right (hR₀ P) _) (mul_le_mul_right hR₁ _)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul hb0,
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hb0 hS)]
      apply ENNReal.ofReal_le_ofReal
      have hc : 2 * a + b ≤ 2 := by dsimp [a, b]; linarith
      have he : a * 128 = 256 * (1 - δ) := by dsimp [a]; ring
      nlinarith only [mul_le_mul_of_nonneg_right hc hS,
        congrArg (fun x : ℝ => x * (B ^ 2 * min 1 ((d : ℝ) / (n : ℝ) ^ 2))) he]

private theorem vectorEmpiricalMeanMinimaxRisk_largeDefect_le (f : X → E d) (hf : Measurable f)
    {B ε δ : ℝ} (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 1 / 2 ≤ δ) (hδ1 : δ ≤ 1) :
    let q := max (1 / (n : ℝ)) ((1 - δ) * min 1 ((d : ℝ) / (n : ℝ) ^ 2))
    vectorEmpiricalMeanMinimaxRisk f n ε δ ≤ ENNReal.ofReal (258 * B ^ 2 * q) := by
  let q := max (1 / (n : ℝ)) ((1 - δ) * min 1 ((d : ℝ) / (n : ℝ) ^ 2))
  obtain ⟨M, hM, hMean, _, hR⟩ := exists_vectorEmpiricalMeanRelease_largeDefect f hf hB hfB hn hδ hδ1
  refine (vectorEmpiricalMeanMinimaxRisk_le_release f M (isApproxDP_mono M hM hε le_rfl)
    hMean _ hR).trans (ENNReal.ofReal_le_ofReal ?_)
  have hq₀ : 1 / (n : ℝ) ≤ q := le_max_left _ _
  have hq₁ : (1 - δ) * min 1 ((d : ℝ) / (n : ℝ) ^ 2) ≤ q := le_max_right _ _
  calc
    _ = 2 * (B ^ 2 * (1 / (n : ℝ))) +
        256 * (B ^ 2 * ((1 - δ) * min 1 ((d : ℝ) / (n : ℝ) ^ 2))) := by ring
    _ ≤ 2 * (B ^ 2 * q) + 256 * (B ^ 2 * q) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq₀ (sq_nonneg _)) (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq₁ (sq_nonneg _)) (by norm_num))
    _ = _ := by ring

/-- The three-domain upper bound for empirical-mean releases
when the additive budget is large. -/
theorem vectorEmpiricalMeanMinimaxRisk_largeDefect_upper (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 1 / 2 ≤ δ) (hδ1 : δ ≤ 1) :
    let q := max (1 / (n : ℝ)) ((1 - δ) * min 1 ((d : ℝ) / (n : ℝ) ^ 2))
    vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ ≤
      ENNReal.ofReal (258 * (d : ℝ) * q) ∧
    vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ ≤
      ENNReal.ofReal (258 * (d : ℝ) * q) ∧
    vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ ≤
      ENNReal.ofReal (258 * q) := by
  dsimp only
  have hd' : 0 ≤ (d : ℝ) := (Nat.cast_pos.mpr hd).le
  refine ⟨?_, ?_, ?_⟩
  · have h := vectorEmpiricalMeanMinimaxRisk_largeDefect_le (B := Real.sqrt (d : ℝ))
      (vectorSignRecordValue (d := d)) (measurable_of_finite _) (Real.sqrt_nonneg _)
      (fun x : VectorSignRecord d => (vectorSignRecordValue_norm x).le) hn hε hδ hδ1
    simpa only [Real.sq_sqrt hd'] using h
  · have h := vectorEmpiricalMeanMinimaxRisk_largeDefect_le (B := Real.sqrt (d : ℝ))
      (fun x : VectorCubeRecord d => x.val) measurable_subtype_coe
      (Real.sqrt_nonneg _) vectorCubeRecord_norm_le hn hε hδ hδ1
    simpa only [Real.sq_sqrt hd'] using h
  · have h := vectorEmpiricalMeanMinimaxRisk_largeDefect_le (B := 1)
      (fun x : VectorBallRecord d => x.val) measurable_subtype_coe
      zero_le_one (fun x => x.property) hn hε hδ hδ1
    simpa only [one_pow, mul_one] using h

end FormalDP
