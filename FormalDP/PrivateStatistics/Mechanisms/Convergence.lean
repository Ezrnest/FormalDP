import FormalDP.Statistics.Scores.Moments.SecondMoment
import FormalDP.Statistics.Scores.Moments.GaussianCovariance
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease
import FormalDP.Probability.LimitTheorems
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# PrivateStatistics / Mechanisms / Convergence

Second moments and weak convergence describe scaled Gaussian releases of empirical means.
-/

section

/-! Exact second moments of the actual centered Gaussian empirical release.
The cross term vanishes by the independent Gaussian's zero mean. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- Product-experiment second moments add when the right summand is centered. -/
theorem integral_prod_add_sq_of_centered_right {A D : Type*}
    [MeasurableSpace A] [MeasurableSpace D] (μ : Measure A) (ν : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : A → ℝ) (g : D → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν)
    (hg0 : ∫ y, g y ∂ν = 0) :
    (∫ z, (f z.1 + g z.2) ^ 2 ∂μ.prod ν) =
      (∫ x, f x ^ 2 ∂μ) + (∫ y, g y ^ 2 ∂ν) := by
  have hF := hf.comp_fst ν
  have hG := hg.comp_snd μ
  have hprod : Integrable (fun z : A × D => f z.1 * g z.2) (μ.prod ν) :=
    memLp_one_iff_integrable.mp (hF.mul (r := 1) hG)
  have hsum : Integrable (fun z : A × D => f z.1 ^ 2 + 2 * (f z.1 * g z.2)) (μ.prod ν) :=
    hF.integrable_sq.add (hprod.const_mul 2)
  have he : (fun z : A × D => (f z.1 + g z.2) ^ 2) =
      fun z => f z.1 ^ 2 + 2 * (f z.1 * g z.2) + g z.2 ^ 2 := by funext z; ring
  rw [he, integral_add hsum hG.integrable_sq,
    integral_add hF.integrable_sq (hprod.const_mul 2), integral_const_mul,
    integral_prod_mul, integral_fun_fst (fun x => f x ^ 2), integral_fun_snd (fun y => g y ^ 2)]
  simp [hg0]

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

/-- The centered released law has exactly the sample covariance/n plus Gaussian variance. -/
theorem centeredReleaseLaw_direction_second_moment (Φ : UnitDiameterStatistic X (E p)) {n : ℕ}
    (hn : 0 < n) (v : ℝ≥0) (a : E p) :
    (∫ z, ⟪z, a⟫ ^ 2 ∂centeredReleaseLaw Φ P n v) =
      (n : ℝ)⁻¹ * (∫ x, ⟪centeredStatistic Φ P x, a⟫ ^ 2 ∂P) + (v : ℝ) * ‖a‖ ^ 2 := by
  have hm := empiricalMean_measurable Φ n
  rw [centeredReleaseLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [inner_add_left]
  rw [integral_prod_add_sq_of_centered_right (iidLaw P n) (coordinateGaussian (0 : E p) v)
    (fun S => ⟪empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P, a⟫) (fun z => ⟪z, a⟫)
    ((empiricalNoise_memLp Φ n 2).inner_const a)
    ((coordinateGaussian_memLp 0 v 2 (by norm_num)).inner_const a)
    (coordinateGaussian_direction_centered v a),
    empiricalNoise_direction_second_moment Φ hn a, coordinateGaussian_direction_second_moment]

/-- Operator form of the exact released covariance. Singular empirical covariance
and zero Gaussian variance are both included. -/
theorem centeredReleaseLaw_secondMoment_eq (Φ : UnitDiameterStatistic X (E p)) {n : ℕ}
    (hn : 0 < n) (v : ℝ≥0) :
    secondMoment (fun z : E p => z) (centeredReleaseLaw_memLp (P := P) Φ n v 2 (by norm_num)) =
      (n : ℝ)⁻¹ • statisticCovarianceOperator Φ P + (v : ℝ) • ContinuousLinearMap.id ℝ (E p) := by
  apply selfAdjoint_eq_of_quadratic_eq (secondMoment_selfAdjoint _ _)
  · simp [statisticCovarianceOperator, fisherInformation_selfAdjoint]
  · intro a
    rw [secondMoment_quadratic, centeredReleaseLaw_direction_second_moment Φ hn v a]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_smul_right, statisticCovarianceOperator_quadratic, real_inner_self_eq_norm_sq]

/-- Matrix form of the actual output second moment, in the same coordinates as the
variational information and inverse-map loss. -/
theorem centeredReleaseLaw_secondMoment_matrix (Φ : UnitDiameterStatistic X (E p)) {n : ℕ}
    (hn : 0 < n) (v : ℝ≥0) :
    operatorMatrix p (secondMoment (fun z : E p => z)
      (centeredReleaseLaw_memLp (P := P) Φ n v 2 (by norm_num))) =
      (n : ℝ)⁻¹ • statisticCovarianceMatrix Φ P + (v : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [centeredReleaseLaw_secondMoment_eq Φ hn v, map_add, map_smul, map_smul]
  congr 1
  congr 1
  change LinearMap.toMatrix _ _ LinearMap.id = 1
  exact LinearMap.toMatrix_id _
/-- The declared release noise is genuinely centered; its second moment is covariance. -/
theorem centeredReleaseLaw_integral (Φ : UnitDiameterStatistic X (E p)) {n : ℕ}
    (hn : 0 < n) (v : ℝ≥0) : (∫ z : E p, z ∂centeredReleaseLaw Φ P n v) = 0 := by
  have hm := empiricalMean_measurable Φ n
  have hS := (empiricalNoise_memLp (P := P) Φ n 1).comp_fst (coordinateGaussian (0 : E p) v)
  have hG := (coordinateGaussian_memLp (0 : E p) v 1 (by norm_num)).comp_snd (iidLaw P n)
  rw [centeredReleaseLaw, integral_map (by fun_prop) (by fun_prop),
    integral_add (hS.integrable le_rfl) (hG.integrable le_rfl),
    integral_fun_fst (fun S => empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P),
    integral_fun_snd (fun z : E p => z), empiricalNoise_integral Φ hn,
    coordinateGaussian_zero_integral]
  simp
end FormalDP
end

end

section

/-! Uniform risk approximation from uniform mean-square approximation.
The comparison risks need only be uniformly bounded after normalization. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace FormalDP
variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

/-- A bounded linear loss factor controls squared integrals by its operator norm. -/
theorem integral_norm_linearMap_sq_le {m : ℕ} {ν : Measure Ω} (f : Ω → E p)
    (hf : MemLp f 2 ν) (R : E p →L[ℝ] E m) :
    (∫ x, ‖R (f x)‖ ^ 2 ∂ν) ≤ ‖R‖ ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [← integral_const_mul]
  apply integral_mono (hf.continuousLinearMap_comp R).norm.integrable_sq
    (hf.norm.integrable_sq.const_mul _)
  intro x
  calc
    _ ≤ (‖R‖ * ‖f x‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (R.le_opNorm _)
    _ = _ := mul_pow _ _ _

/-- Uniform negligible mean-square errors remain negligible after a fixed
linear loss factor, including the zero factor. -/
theorem uniform_meanSquare_linearMap {T : Type*} (A : Set T)
    (ν : ℕ → T → Measure Ω) (f : ℕ → T → Ω → E p)
    (hf : ∀ n t, MemLp (f n t) 2 (ν n t)) (R : E p →L[ℝ] E p)
    (s : ℕ → ℝ) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hrem : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A,
      (∫ x, ‖f n t x‖ ^ 2 ∂ν n t) / s n < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A,
      (∫ x, ‖R (f n t x)‖ ^ 2 ∂ν n t) / s n < ε := by
  intro ε hε
  have hden : 0 < ‖R‖ ^ 2 + 1 := by positivity
  filter_upwards [hs, hrem (ε / (‖R‖ ^ 2 + 1)) (div_pos hε hden)] with n hn hrn
  intro t ht
  have hb := div_le_div_of_nonneg_right (integral_norm_linearMap_sq_le (f n t) (hf n t) R) hn.le
  rw [mul_div_assoc] at hb
  have he : ‖R‖ ^ 2 * (ε / (‖R‖ ^ 2 + 1)) < ε := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  exact hb.trans_lt ((mul_le_mul_of_nonneg_left (hrn t ht).le (sq_nonneg _)).trans_lt he)

/-- A quantitative risk difference bound at an arbitrary positive scale. -/
theorem normalized_risk_sub_le {ν : Measure Ω} (f g : Ω → E p)
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {s D e : ℝ}
    (hs : 0 < s) (_hD : 0 ≤ D) (he : 0 ≤ e)
    (hlin : (∫ x, ‖g x‖ ^ 2 ∂ν) / s ≤ D)
    (hrem : (∫ x, ‖f x - g x‖ ^ 2 ∂ν) / s ≤ e ^ 2) :
    |(∫ x, ‖f x‖ ^ 2 ∂ν) / s - (∫ x, ‖g x‖ ^ 2 ∂ν) / s| ≤
      e * (2 * Real.sqrt D + e) := by
  let a := (∫ x, ‖f x‖ ^ 2 ∂ν) / s
  let b := (∫ x, ‖g x‖ ^ 2 ∂ν) / s
  have ha : 0 ≤ a := div_nonneg (integral_nonneg fun _ => sq_nonneg _) hs.le
  have hb : 0 ≤ b := div_nonneg (integral_nonneg fun _ => sq_nonneg _) hs.le
  have hdiff : |Real.sqrt a - Real.sqrt b| ≤ e := by
    have hh := sqrt_risk_sub_le f g hf hg
    have hscaled := div_le_div_of_nonneg_right hh (Real.sqrt_nonneg s)
    have hr := Real.sqrt_le_sqrt hrem
    rw [Real.sqrt_sq he] at hr
    apply le_trans _ hr
    simpa only [a, b, Real.sqrt_div (integral_nonneg (fun _ => sq_nonneg _)),
      ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg s)] using hscaled
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hsbD : Real.sqrt b ≤ Real.sqrt D := Real.sqrt_le_sqrt hlin
  have hd₁ := (abs_le.mp hdiff).1
  have hd₂ := (abs_le.mp hdiff).2
  have hsuma : Real.sqrt a + Real.sqrt b ≤ 2 * Real.sqrt D + e := by linarith
  have heq : |a - b| = |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)), ← abs_mul]
    congr 1
    nlinarith
  change |a - b| ≤ _
  rw [heq]
  exact mul_le_mul hdiff hsuma (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)) he

/-- Uniform normalized mean-square error yields uniform absolute risk error,
without requiring the comparison risk to converge to a constant. -/
theorem uniform_risk_of_meanSquare {T : Type*} (A : Set T)
    (ν : ℕ → T → Measure Ω) (f g : ℕ → T → Ω → E p)
    (hf : ∀ n t, MemLp (f n t) 2 (ν n t)) (hg : ∀ n t, MemLp (g n t) 2 (ν n t))
    (s : ℕ → ℝ) (hs : ∀ᶠ n in atTop, 0 < s n) {D : ℝ} (hD : 0 ≤ D)
    (hlin : ∀ᶠ n in atTop, ∀ t ∈ A, (∫ x, ‖g n t x‖ ^ 2 ∂ν n t) / s n ≤ D)
    (hrem : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A,
      (∫ x, ‖f n t x - g n t x‖ ^ 2 ∂ν n t) / s n < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A,
      |(∫ x, ‖f n t x‖ ^ 2 ∂ν n t) / s n -
        (∫ x, ‖g n t x‖ ^ 2 ∂ν n t) / s n| < ε := by
  intro ε hε
  let e := min 1 (ε / (2 * Real.sqrt D + 2))
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have hsmall : e * (2 * Real.sqrt D + e) < ε := by
    have he1 : e ≤ 1 := min_le_left _ _
    have heε : e * (2 * Real.sqrt D + 2) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt D + 2)).mp (min_le_right _ _)
    nlinarith
  filter_upwards [hs, hlin, hrem (e ^ 2) (sq_pos_of_pos he)] with n hn hln hrn
  intro t ht
  exact (normalized_risk_sub_le (f n t) (g n t) (hf n t) (hg n t)
    hn hD he.le (hln t ht) (hrn t ht).le).trans_lt hsmall
end FormalDP
end

end

section

/-! Weak convergence for the actual empirical Gaussian release. Independent
noise is retained as the mechanism's coordinate Gaussian, including zero variance. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- Normalized centered sampling term under the actual finite iid law. -/
def scaledEmpiricalLaw (Φ : UnitDiameterStatistic X (E p)) (P : Measure X) [IsProbabilityMeasure P]
    (n : ℕ) (c : ℝ) : ProbabilityMeasure (E p) :=
  ⟨(iidLaw P n).map (fun S => c • (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P)),
    (Measure.isProbabilityMeasure_map_iff (by
      have hm := empiricalMean_measurable Φ n
      exact (show Measurable (fun S => c • (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P)) by fun_prop).aemeasurable)).mpr inferInstance⟩

/-- Normalized actual centered release, as a probability measure. -/
def scaledReleaseLaw (Φ : UnitDiameterStatistic X (E p)) (P : Measure X) [IsProbabilityMeasure P]
    (n : ℕ) (v : ℝ≥0) (c : ℝ) : ProbabilityMeasure (E p) :=
  ⟨(centeredReleaseLaw Φ P n v).map (fun z => c • z),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-- Sum of an arbitrary probability law and independent actual coordinate Gaussian noise. -/
def addCoordinateGaussianLaw (ν : ProbabilityMeasure (E p)) (v : ℝ≥0) : ProbabilityMeasure (E p) :=
  ⟨((ν : Measure (E p)).prod (coordinateGaussian (0 : E p) v)).map (fun z => z.1 + z.2),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-- The sampling-law limit passes to the actual Gaussian release whenever the
normalized privacy variance converges. Both endpoint variances may be zero. -/
theorem scaledReleaseLaw_tendsto
    (Φ : UnitDiameterStatistic X (E p)) (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]
    (v : ℕ → ℝ≥0) (c : ℕ → ℝ) (ν : ProbabilityMeasure (E p)) (v₀ : ℝ≥0)
    (hs : Tendsto (fun n => scaledEmpiricalLaw Φ (P n) n (c n)) atTop (𝓝 ν))
    (hv : Tendsto (fun n => c n ^ 2 * (v n : ℝ)) atTop (𝓝 (v₀ : ℝ))) :
    Tendsto (fun n => scaledReleaseLaw Φ (P n) n (v n) (c n)) atTop
      (𝓝 (addCoordinateGaussianLaw ν v₀)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have hs' := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hs t
  have hg : Tendsto (fun n => Complex.exp (- (((c n ^ 2 * (v n : ℝ)) : ℝ) : ℂ) *
      (‖t‖ : ℂ)^2 / 2)) atTop
      (𝓝 (Complex.exp (- ((v₀ : ℝ) : ℂ) * (‖t‖ : ℂ)^2 / 2))) := by
    exact Complex.continuous_exp.tendsto _ |>.comp
      ((((Complex.continuous_ofReal.tendsto _).comp hv).neg.mul_const ((‖t‖ : ℂ)^2)).div_const 2)
  have he := hs'.mul hg
  convert he using 1
  · ext n
    exact charFun_scaled_centeredReleaseLaw (P n) Φ n (v n) (c n) t
  · congr 1
    change charFun (((ν : Measure (E p)).prod (coordinateGaussian (0 : E p) v₀)).map
      (fun z => z.1 + z.2)) t = _
    rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_coordinateGaussian_zero]
/-- The actual centered empirical mean is the scaled finite sum at positive n. -/
theorem empiricalMean_centered_eq (Φ : UnitDiameterStatistic X (E p)) (P : Measure X)
    {n : ℕ} (hn : 0 < n) (S : Dataset X n) :
    empiricalMean Φ n S - (∫ x, Φ.toFun x ∂P) =
      (n : ℝ)⁻¹ • ∑ i, centeredStatistic Φ P (S i) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [empiricalMean, centeredStatistic, Finset.sum_sub_distrib, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn0]

/-- Centering and finite-sample normalization directly connect the bounded
triangular CLT to the statistic used by the private release. -/
theorem scaledEmpiricalLaw_tendsto_gaussian
    (Φ : UnitDiameterStatistic X (E p)) (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]
    (c : ℕ → ℝ) {a : ℝ} (ha0 : 0 ≤ a)
    (hc : Tendsto (fun n : ℕ => c n / (n : ℝ)) atTop (𝓝 0))
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * (c n / (n : ℝ))^2) atTop (𝓝 a))
    (A : E p →L[ℝ] E p)
    (hv : ∀ t : E p, Tendsto (fun n => ∫ x, ⟪centeredStatistic Φ (P n) x, t⟫^2 ∂P n)
      atTop (𝓝 (‖A.adjoint t‖^2))) :
    Tendsto (fun n => scaledEmpiricalLaw Φ (P n) n (c n)) atTop
      (𝓝 (⟨(stdGaussian (E p)).map (fun z => Real.sqrt a • A z),
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩ : ProbabilityMeasure (E p))) := by
  have hm (n : ℕ) : Measurable (centeredStatistic Φ (P n)) := Φ.measurable_toFun.sub measurable_const
  have ht := vectorIIDSumLaw_tendsto_scaled_gaussian P (fun n => centeredStatistic Φ (P n)) hm
    zero_le_one (fun n => Eventually.of_forall (statistic_sub_mean_norm_le (P := P n) Φ))
    (fun _ => centeredStatistic_integral Φ) (fun n : ℕ => c n / (n : ℝ)) hc ha0 ha A hv
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply Subtype.ext
  change (iidLaw (P n) n).map (fun S => (c n / (n : ℝ)) • ∑ i, centeredStatistic Φ (P n) (S i)) =
    (iidLaw (P n) n).map (fun S => c n • (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P n))
  congr 1
  funext S
  rw [empiricalMean_centered_eq Φ (P n) hn S, smul_smul, div_eq_mul_inv]

/-- The actual normalized empirical Gaussian release has its combined Gaussian
limit directly from centered statistic moments and the resource scales. -/
theorem scaledReleaseLaw_tendsto_gaussian
    (Φ : UnitDiameterStatistic X (E p)) (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]
    (v : ℕ → ℝ≥0) (c : ℕ → ℝ) {a : ℝ} (ha0 : 0 ≤ a) (v₀ : ℝ≥0)
    (hc : Tendsto (fun n : ℕ => c n / (n : ℝ)) atTop (𝓝 0))
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * (c n / (n : ℝ))^2) atTop (𝓝 a))
    (A : E p →L[ℝ] E p)
    (hV : ∀ t : E p, Tendsto (fun n => ∫ x, ⟪centeredStatistic Φ (P n) x, t⟫^2 ∂P n)
      atTop (𝓝 (‖A.adjoint t‖^2)))
    (hv : Tendsto (fun n => c n ^ 2 * (v n : ℝ)) atTop (𝓝 (v₀ : ℝ))) :
    Tendsto (fun n => scaledReleaseLaw Φ (P n) n (v n) (c n)) atTop
      (𝓝 (addCoordinateGaussianLaw
        ⟨(stdGaussian (E p)).map (fun z => Real.sqrt a • A z),
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩ v₀)) :=
  scaledReleaseLaw_tendsto Φ P v c _ v₀
    (scaledEmpiricalLaw_tendsto_gaussian Φ P c ha0 hc ha A hV) hv
/-- The normalized release law is exactly the centered output of the actual
private Gaussian empirical-mean mechanism, at its implemented variance. -/
theorem scaledReleaseLaw_eq_gaussianEmpiricalMean_output
    (Φ : UnitDiameterStatistic X (E p)) (P : Measure X) [IsProbabilityMeasure P]
    (n : ℕ) (ρ c : ℝ) :
    (scaledReleaseLaw Φ P n (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2))) c :
      Measure (E p)) =
    (iidOutputLaw (gaussianEmpiricalMean Φ n ρ) P).map
      (fun y => c • (y - ∫ x, Φ.toFun x ∂P)) := by
  change (centeredReleaseLaw Φ P n _).map _ = _
  rw [centeredReleaseLaw_eq_centered_output, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
end FormalDP
end

end
