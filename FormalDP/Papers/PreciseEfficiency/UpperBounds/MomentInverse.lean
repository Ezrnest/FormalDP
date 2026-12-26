import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.EfficiencyConstant
import FormalDP.Analysis.MeanSquare
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease
import FormalDP.PrivateStatistics.Mechanisms.Convergence
import FormalDP.Papers.PreciseEfficiency.Geometry.MatrixInformation
import FormalDP.Statistics.MomentMaps
import FormalDP.Analysis.LocalInverse
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization
import FormalDP.Analysis.Asymptotics

/-!
# Papers / PreciseEfficiency / UpperBounds / MomentInverse

Mean-square linearization gives quadratic risk expansions for moment-inverse estimators.
-/

section

/-! The mean-square expansion under the actual Gaussian-release output law.
This removes abstract moment inputs; covariance limits and weighted risk remain separate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- Along any converging family of parameter centers and actual probability laws,
the fixed moment inverse has a vanishing normalized mean-square remainder under
the released output law. The normalization can be the manuscript's σ²: it need
only dominate 1/n plus the actual Gaussian variance and tend to zero. -/
theorem momentInverse_output_meanSquare {ι : Type*} {l : Filter ι}
    (Φ : UnitDiameterStatistic X (E p)) {g F : E p → E p} {a : E p}
    {B : E p →L[ℝ] E p} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hg : ContinuousAt g a) (hleft : ∀ᶠ θ in 𝓝 a, F (g θ) = θ)
    (hd : HasStrictFDerivAt F B (g a))
    (θ : ι → E p) (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (n : ι → ℕ) (v : ι → ℝ≥0) (s : ι → ℝ)
    (hθ : Tendsto θ l (𝓝 a)) (hn : ∀ᶠ i in l, 0 < n i)
    (hmean : ∀ i, ∫ x, Φ.toFun x ∂P i = g (θ i))
    (hs : Tendsto s l (𝓝 0))
    (hscale : ∀ᶠ i in l, (n i : ℝ)⁻¹ + v i ≤ s i) :
    Tendsto (fun i =>
      (∫ y, ‖F y - θ i - B (y - g (θ i))‖ ^ 2
        ∂iidOutputLaw (gaussianMechanism (empiricalMean Φ (n i))
          (empiricalMean_measurable Φ (n i)) (v i)) (P i)) / s i) l (𝓝 0) := by
  have hFc := hF.continuous
  obtain ⟨C₂, C₄, hC₂, hC₄, hb⟩ := centeredReleaseLaw_second_fourth_moments (X := X) (p := p)
  let ν := fun i => centeredReleaseLaw Φ (P i) (n i) (v i)
  have hspos : ∀ᶠ i in l, 0 < s i := by
    filter_upwards [hn, hscale] with i hni hsi
    have hp : 0 < (n i : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hni)
    exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg hp (NNReal.coe_nonneg _)) hsi
  have hb₂ : ∀ᶠ i in l, (∫ z, ‖z‖ ^ 2 ∂ν i) ≤ C₂ * s i := by
    filter_upwards [hn, hscale] with i hni hsi
    exact (hb (P i) inferInstance Φ (n i) hni (v i)).1.trans (mul_le_mul_of_nonneg_left hsi hC₂)
  have hb₄ : ∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂ν i) ≤ C₄ * (s i) ^ 2 := by
    filter_upwards [hn, hscale, hspos] with i hni hsi hsp
    apply (hb (P i) inferInstance Φ (n i) hni (v i)).2.trans
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (by positivity) hsp.le).mpr hsi) hC₄
  have ht := localInverse_meanSquare_of_moment_bounds hF hg hleft hd θ ν s hθ hspos hs
    (fun i => (centeredReleaseLaw_memLp (P := P i) Φ (n i) (v i) 2 (by norm_num)).integrable_norm_pow')
    (fun i => (centeredReleaseLaw_memLp (P := P i) Φ (n i) (v i) 4 (by norm_num)).integrable_norm_pow')
    hC₂ hb₂ hb₄
  have he (i : ι) :
      (∫ z, ‖F (g (θ i) + z) - θ i - B z‖ ^ 2 ∂ν i) =
      (∫ y, ‖F y - θ i - B (y - g (θ i))‖ ^ 2
        ∂iidOutputLaw (gaussianMechanism (empiricalMean Φ (n i))
          (empiricalMean_measurable Φ (n i)) (v i)) (P i)) := by
    dsimp [ν]
    rw [centeredReleaseLaw_eq_centered_output, integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    rw [hmean]
    have hy : g (θ i) + (y - g (θ i)) = y := by abel
    dsimp only
    rw [hy]
  simpa only [he] using ht
/-- The filter of all parameters in the n-th window as n tends to infinity. -/
def parameterWindowFilter {T : Type*} (W : ℕ → Set T) : Filter (ℕ × T) :=
  comap Prod.fst atTop ⊓ principal {q | q.2 ∈ W q.1}

/-- Filter convergence here retains the uniform quantifier over each whole window. -/
theorem eventually_parameterWindowFilter {T : Type*} (W : ℕ → Set T)
    (R : ℕ × T → Prop) :
    (∀ᶠ q in parameterWindowFilter W, R q) ↔ ∀ᶠ n : ℕ in atTop, ∀ t ∈ W n, R (n, t) := by
  simp only [parameterWindowFilter, eventually_inf_principal, eventually_comap, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact h.mono fun n hn t ht => hn (n, t) rfl ht
  · intro h
    apply h.mono
    intro n hn q hq ht
    rcases q with ⟨m, t⟩
    dsimp at hq ht ⊢
    subst m
    exact hn t ht

/-- The mean-square expansion is uniform over arbitrary shrinking parameter windows,
under the actual released laws. Empty windows cause no choice or nonemptiness obligation. -/
theorem momentInverse_output_meanSquare_uniform {T : Type*}
    (Φ : UnitDiameterStatistic X (E p)) {g F : E p → E p} {a : E p}
    {B : E p →L[ℝ] E p} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hg : ContinuousAt g a) (hleft : ∀ᶠ θ in 𝓝 a, F (g θ) = θ)
    (hd : HasStrictFDerivAt F B (g a))
    (θ : T → E p) (P : T → Measure X) [∀ t, IsProbabilityMeasure (P t)]
    (W : ℕ → Set T) (v : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hW : ∀ V ∈ 𝓝 a, ∀ᶠ n : ℕ in atTop, ∀ t ∈ W n, θ t ∈ V)
    (hmean : ∀ t, ∫ x, Φ.toFun x ∂P t = g (θ t))
    (hs : Tendsto s atTop (𝓝 0))
    (hscale : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ + v n ≤ s n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ W n,
      (∫ y, ‖F y - θ t - B (y - g (θ t))‖ ^ 2
        ∂iidOutputLaw (gaussianMechanism (empiricalMean Φ n)
          (empiricalMean_measurable Φ n) (v n)) (P t)) / s n < ε := by
  have hfst : Tendsto (Prod.fst : ℕ × T → ℕ) (parameterWindowFilter W) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hθ : Tendsto (fun q : ℕ × T => θ q.2) (parameterWindowFilter W) (𝓝 a) := by
    apply tendsto_def.mpr
    intro V hV
    exact (eventually_parameterWindowFilter W _).mpr (hW V hV)
  have ht := momentInverse_output_meanSquare Φ hF hg hleft hd
    (fun q : ℕ × T => θ q.2) (fun q : ℕ × T => P q.2) Prod.fst
    (fun q : ℕ × T => v q.1) (fun q : ℕ × T => s q.1)
    hθ (hfst.eventually (eventually_gt_atTop 0)) (fun q => hmean q.2)
    (hs.comp hfst) (hfst.eventually hscale)
  intro ε hε
  exact (eventually_parameterWindowFilter W _).mp
    (ht.eventually (eventually_lt_nhds hε))
end FormalDP
end

end

section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
/-- The actual covariance satisfies the manuscript's common-scale identity
σ²Σ = V/n + I/(2τ²), with T=τ². -/
theorem centeredReleaseLaw_covariance_normalization (Φ : UnitDiameterStatistic X (E p)) {n : ℕ}
    (hn : 0 < n) {T : ℝ} (hT : 0 < T) :
    operatorMatrix p (secondMoment (fun z : E p => z)
      (centeredReleaseLaw_memLp (P := P) Φ n (Real.toNNReal ((2 * T)⁻¹)) 2 (by norm_num))) =
      commonVarianceScale (n : ℝ) T •
        mixedCovariance (statisticCovarianceMatrix Φ P) (samplingShare (n : ℝ) T) := by
  rw [centeredReleaseLaw_secondMoment_matrix Φ hn,
    Real.coe_toNNReal _ (by positivity)]
  exact (mixedCovariance_normalization (statisticCovarianceMatrix Φ P)
    (by exact_mod_cast hn) hT).symm
end FormalDP
end

end

section

/-! Exact and limiting quadratic risks of the linearized actual Gaussian release.
A loss factor can be included in B; neither it nor the covariance need be invertible. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- The actual centered output has the exact normalized linear risk on the common scale. -/
theorem centeredReleaseLaw_linearRisk_normalization {P : Measure X} [IsProbabilityMeasure P]
    (Φ : UnitDiameterStatistic X (E p)) {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    (B : E p →L[ℝ] E p) :
    (∫ z, ‖B z‖ ^ 2 ∂centeredReleaseLaw Φ P n (Real.toNNReal ((2 * T)⁻¹))) /
      commonVarianceScale (n : ℝ) T =
      Matrix.trace (operatorMatrix p B *
        mixedCovariance (statisticCovarianceMatrix Φ P) (samplingShare (n : ℝ) T) *
          (operatorMatrix p B).conjTranspose) := by
  rw [secondMoment_linearMap_trace (fun z : E p => z)
    (centeredReleaseLaw_memLp (P := P) Φ n (Real.toNNReal ((2 * T)⁻¹)) 2 (by norm_num)),
    centeredReleaseLaw_covariance_normalization Φ hn hT,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hs : commonVarianceScale (n : ℝ) T ≠ 0 := by
    unfold commonVarianceScale
    positivity
  exact mul_div_cancel_left₀ _ hs

/-- Exact risk normalization for an arbitrary finite-dimensional linear target. -/
theorem centeredReleaseLaw_rectangular_linearRisk_normalization {r : ℕ} {P : Measure X} [IsProbabilityMeasure P]
    (Φ : UnitDiameterStatistic X (E p)) {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    (B : E p →L[ℝ] E r) :
    (∫ z, ‖B z‖ ^ 2 ∂centeredReleaseLaw Φ P n (Real.toNNReal ((2 * T)⁻¹))) /
      commonVarianceScale (n : ℝ) T =
      Matrix.trace (rectangularOperatorMatrix B *
        mixedCovariance (statisticCovarianceMatrix Φ P) (samplingShare (n : ℝ) T) *
          (rectangularOperatorMatrix B).transpose) := by
  rw [secondMoment_rectangular_linearMap_trace (fun z : E p => z)
    (centeredReleaseLaw_memLp (P := P) Φ n (Real.toNNReal ((2 * T)⁻¹)) 2 (by norm_num)),
    centeredReleaseLaw_covariance_normalization Φ hn hT,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hs : commonVarianceScale (n : ℝ) T ≠ 0 := by
    unfold commonVarianceScale
    positivity
  exact mul_div_cancel_left₀ _ hs

/-- Centering the actual released observation preserves the linear risk integral. -/
theorem output_linearRisk_eq_noise {P : Measure X} [IsProbabilityMeasure P]
    (Φ : UnitDiameterStatistic X (E p)) (n : ℕ) (v : ℝ≥0) (B : E p →L[ℝ] E p) :
    (∫ y, ‖B (y - ∫ x, Φ.toFun x ∂P)‖ ^ 2
      ∂iidOutputLaw (gaussianMechanism (empiricalMean Φ n) (empiricalMean_measurable Φ n) v) P) =
      ∫ z, ‖B z‖ ^ 2 ∂centeredReleaseLaw Φ P n v := by
  rw [centeredReleaseLaw_eq_centered_output, integral_map (by fun_prop) (by fun_prop)]

namespace DQMDensityModel
variable {μ : Measure X} {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The normalized linearized risk converges along any moving model parameter and
sampling share, including both regime endpoints and singular covariance or loss. -/
theorem output_linearRisk_tendsto {ι : Type*} {l : Filter ι}
    (Φ : UnitDiameterStatistic X (E p)) (B : E p →L[ℝ] E p)
    (θ : ι → U) (θ₀ : U) (n : ι → ℕ) (T : ι → ℝ) (β : ℝ)
    (hθ : Tendsto θ l (𝓝 θ₀)) (hn : ∀ᶠ i in l, 0 < n i)
    (hT : ∀ᶠ i in l, 0 < T i)
    (hβ : Tendsto (fun i => samplingShare (n i : ℝ) (T i)) l (𝓝 β)) :
    Tendsto (fun i =>
      (∫ y, ‖B (y - M.statisticMeanMap Φ (θ i).val)‖ ^ 2
        ∂iidOutputLaw (gaussianMechanism (empiricalMean Φ (n i))
          (empiricalMean_measurable Φ (n i)) (Real.toNNReal ((2 * T i)⁻¹)))
          (μ.withDensity (fun x => M.density (θ i).val x))) /
        commonVarianceScale (n i : ℝ) (T i)) l
      (𝓝 (Matrix.trace (operatorMatrix p B *
        mixedCovariance (statisticCovarianceMatrix Φ
          (μ.withDensity (fun x => M.density θ₀.val x))) β *
            (operatorMatrix p B).conjTranspose))) := by
  have hV := (M.statisticCovarianceMatrix_continuous Φ).continuousAt.tendsto.comp hθ
  have hMix := (hβ.smul hV).add ((((tendsto_const_nhds (x := (1 : ℝ))).sub hβ).div_const 2).smul
    (tendsto_const_nhds (x := (1 : Matrix (Fin p) (Fin p) ℝ))))
  have ht : Tendsto (fun i => Matrix.trace (operatorMatrix p B *
      mixedCovariance (statisticCovarianceMatrix Φ
        (μ.withDensity (fun x => M.density (θ i).val x))) (samplingShare (n i : ℝ) (T i)) *
          (operatorMatrix p B).conjTranspose)) l
      (𝓝 (Matrix.trace (operatorMatrix p B *
        mixedCovariance (statisticCovarianceMatrix Φ
          (μ.withDensity (fun x => M.density θ₀.val x))) β *
            (operatorMatrix p B).conjTranspose))) := by
    unfold Matrix.trace
    apply tendsto_finsetSum
    intro j _
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (((tendsto_const_nhds (x := operatorMatrix p B)).mul hMix).mul
        (tendsto_const_nhds (x := (operatorMatrix p B).conjTranspose))) j) j
  apply ht.congr'
  filter_upwards [hn, hT] with i hni hTi
  rw [statisticMeanMap, output_linearRisk_eq_noise Φ (n i)
    (Real.toNNReal ((2 * T i)⁻¹)) B, centeredReleaseLaw_linearRisk_normalization Φ hni hTi B]
end DQMDensityModel
end FormalDP
end

end

section

/-! Exact finite-sample risk of a linear inverse of the actual Gaussian release. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- Exact covariance risk, with no positive-definiteness requirement on the
sampling covariance. The inverse and the loss can be chosen independently. -/
theorem linearGaussian_quadraticRisk_eq {P : Measure X} [IsProbabilityMeasure P]
    (Φ : UnitDiameterStatistic X (E p)) (e : E p ≃L[ℝ] E p) {n : ℕ} (hn : 0 < n)
    (ρ : ℝ) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ : E p)
    (hmean : (∫ x, Φ.toFun x ∂P) = e θ) :
    quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess e.symm e.symm.continuous.measurable)
      (iidLaw P n) W θ = ENNReal.ofReal (Matrix.trace (operatorMatrix p W *
        (operatorMatrix p (e.symm : E p →L[ℝ] E p) *
          ((n : ℝ)⁻¹ • statisticCovarianceMatrix Φ P +
            (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2)) : ℝ) • 1) *
          (operatorMatrix p (e.symm : E p →L[ℝ] E p)).conjTranspose))) := by
  obtain ⟨R, rfl⟩ := positiveSemidefinite_exists_gram hW
  rw [gaussianEstimator_quadraticRisk_eq Φ n ρ
    (show LipschitzWith ‖(e.symm : E p →L[ℝ] E p)‖₊ e.symm from
      (e.symm : E p →L[ℝ] E p).lipschitz) e.symm.continuous.measurable R θ]
  have he (y : E p) : R (e.symm y - θ) = (R.comp (e.symm : E p →L[ℝ] E p)) (y - ∫ x, Φ.toFun x ∂P) := by
    simp [hmean]
  simp_rw [he]
  rw [gaussianEmpiricalMean, output_linearRisk_eq_noise,
    secondMoment_linearMap_trace (fun z : E p => z)
      (centeredReleaseLaw_memLp (P := P) Φ n _ 2 (by norm_num)),
    centeredReleaseLaw_secondMoment_matrix Φ hn,
    trace_lossFactor_covariance]

end FormalDP
end

end

section

/-! Fixed-statistic risk convergence under the actual Gaussian empirical output law.
Manuscript `lem:unified-fixed-stat`, quadratic risk part. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace FormalDP
namespace DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- A fixed local inverse has the exact limiting quadratic risk under the actual
release law, for any loss factor R and any converging sampling regime. -/
theorem momentInverse_output_risk_tendsto {ι : Type*} {l : Filter ι}
    (Φ : UnitDiameterStatistic X (E p)) {F : E p → E p} {K : ℝ≥0}
    (B R : E p →L[ℝ] E p) (θ₀ : U) (hF : LipschitzWith K F)
    (hleft : ∀ᶠ t in 𝓝 θ₀.val, F (M.statisticMeanMap Φ t) = t)
    (hd : HasStrictFDerivAt F B (M.statisticMeanMap Φ θ₀.val))
    (θ : ι → U) (n : ι → ℕ) (T : ι → ℝ) (β : ℝ)
    (hθ : Tendsto θ l (𝓝 θ₀)) (hn : ∀ᶠ i in l, 0 < n i)
    (hT : ∀ᶠ i in l, 0 < T i)
    (hs : Tendsto (fun i => commonVarianceScale (n i : ℝ) (T i)) l (𝓝 0))
    (hβ : Tendsto (fun i => samplingShare (n i : ℝ) (T i)) l (𝓝 β)) :
    Tendsto (fun i =>
      (∫ y, ‖R (F y - (θ i).val)‖ ^ 2
        ∂iidOutputLaw (gaussianMechanism (empiricalMean Φ (n i))
          (empiricalMean_measurable Φ (n i)) (Real.toNNReal ((2 * T i)⁻¹)))
          (μ.withDensity (fun x => M.density (θ i).val x))) /
        commonVarianceScale (n i : ℝ) (T i)) l
      (𝓝 (Matrix.trace (operatorMatrix p (R.comp B) *
        mixedCovariance (statisticCovarianceMatrix Φ
          (μ.withDensity (fun x => M.density θ₀.val x))) β *
            (operatorMatrix p (R.comp B)).conjTranspose))) := by
  let P := fun i => μ.withDensity (fun x => M.density (θ i).val x)
  let v := fun i => Real.toNNReal ((2 * T i)⁻¹)
  let s := fun i => commonVarianceScale (n i : ℝ) (T i)
  let Q := fun i => iidOutputLaw (gaussianMechanism (empiricalMean Φ (n i))
    (empiricalMean_measurable Φ (n i)) (v i)) (P i)
  let f := fun i y => F y - (θ i).val
  let g := fun i y => B (y - M.statisticMeanMap Φ (θ i).val)
  have hspos : ∀ᶠ i in l, 0 < s i := by
    filter_upwards [hn, hT] with i hni hTi
    dsimp [s, commonVarianceScale]
    positivity
  have hscale : ∀ᶠ i in l, (n i : ℝ)⁻¹ + v i ≤ s i := by
    filter_upwards [hT] with i hi
    dsimp [v, s, commonVarianceScale]
    rw [max_eq_left (by positivity : 0 ≤ (2 * T i)⁻¹)]
    apply add_le_add le_rfl
    exact (inv_le_inv₀ (by positivity : 0 < 2 * T i) hi).mpr (by linarith)
  have hrem := momentInverse_output_meanSquare Φ hF
    (M.statisticMeanMap_hasFDerivAt Φ θ₀).continuousAt hleft hd
    (fun i => (θ i).val) P n v s (continuous_subtypeVal.continuousAt.tendsto.comp hθ)
    hn (fun i => rfl) hs hscale
  have hy (i : ι) : MemLp (fun y : E p => y) 2 (Q i) :=
    gaussianOutput_memLp (P := P i) Φ (n i) (v i) 2 (by norm_num)
  have hf (i : ι) : MemLp (f i) 2 (Q i) :=
    (lipschitz_memLp_two hF _ (hy i)).sub (memLp_const _)
  have hg (i : ι) : MemLp (g i) 2 (Q i) :=
    ((hy i).sub (memLp_const _)).continuousLinearMap_comp B
  have hw := meanSquare_linearMap_tendsto_zero Q (fun i y => f i y - g i y)
    (fun i => (hf i).sub (hg i)) R s hspos hrem
  have hl := M.output_linearRisk_tendsto Φ (R.comp B) θ θ₀ n T β hθ hn hT hβ
  apply meanSquare_risk_tendsto Q (fun i y => R (f i y)) (fun i y => R (g i y))
    (fun i => (hf i).continuousLinearMap_comp R)
    (fun i => (hg i).continuousLinearMap_comp R) s hspos hl
  simpa only [map_sub] using hw
/-- Uniform quadratic risk convergence over arbitrary shrinking parameter windows.
The windows may be empty, and R may be singular or zero. -/
theorem momentInverse_output_risk_uniform
    (Φ : UnitDiameterStatistic X (E p)) {F : E p → E p} {K : ℝ≥0}
    (B R : E p →L[ℝ] E p) (θ₀ : U) (hF : LipschitzWith K F)
    (hleft : ∀ᶠ t in 𝓝 θ₀.val, F (M.statisticMeanMap Φ t) = t)
    (hd : HasStrictFDerivAt F B (M.statisticMeanMap Φ θ₀.val))
    (W : ℕ → Set U) (T : ℕ → ℝ) (β : ℝ)
    (hW : ∀ V ∈ 𝓝 θ₀, ∀ᶠ n : ℕ in atTop, ∀ t ∈ W n, t ∈ V)
    (hT : ∀ᶠ n in atTop, 0 < T n)
    (hs : Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ) (T n)) atTop (𝓝 0))
    (hβ : Tendsto (fun n : ℕ => samplingShare (n : ℝ) (T n)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ W n,
      |(∫ y, ‖R (F y - t.val)‖ ^ 2
        ∂iidOutputLaw (gaussianMechanism (empiricalMean Φ n)
          (empiricalMean_measurable Φ n) (Real.toNNReal ((2 * T n)⁻¹)))
          (μ.withDensity (fun x => M.density t.val x))) /
        commonVarianceScale (n : ℝ) (T n) -
        Matrix.trace (operatorMatrix p (R.comp B) *
          mixedCovariance (statisticCovarianceMatrix Φ
            (μ.withDensity (fun x => M.density θ₀.val x))) β *
              (operatorMatrix p (R.comp B)).conjTranspose)| < ε := by
  have hfst : Tendsto (Prod.fst : ℕ × U → ℕ) (parameterWindowFilter W) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hθ : Tendsto (Prod.snd : ℕ × U → U) (parameterWindowFilter W) (𝓝 θ₀) := by
    apply tendsto_def.mpr
    intro V hV
    exact (eventually_parameterWindowFilter W _).mpr (hW V hV)
  have ht := M.momentInverse_output_risk_tendsto Φ B R θ₀ hF hleft hd
    Prod.snd Prod.fst (fun q : ℕ × U => T q.1) β hθ
    (hfst.eventually (eventually_gt_atTop 0)) (hfst.eventually hT)
    (hs.comp hfst) (hβ.comp hfst)
  intro ε hε
  have he := ht.eventually (Metric.ball_mem_nhds _ hε)
  simpa only [Metric.mem_ball, Real.dist_eq] using
    (eventually_parameterWindowFilter W _).mp he
end DQMDensityModel
end FormalDP
end

end

section

/-! Exact finite-sample mean risk for a scaled bounded-statistic Gaussian release. -/
noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- Scaling the normalized release back to the original observation scale preserves
privacy. The exact squared Euclidean risk separates sampling and noise traces. -/
theorem scaledGaussianMean_risk {P : Measure X} [IsProbabilityMeasure P]
    (Φ : UnitDiameterStatistic X (E p)) (L : ℝ) {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess (fun y => L • y)
      (measurable_id.const_smul L)) (iidLaw P n) (ContinuousLinearMap.id ℝ (E p))
      (L • ∫ x, Φ.toFun x ∂P) = ENNReal.ofReal
      (L^2 * (Matrix.trace (statisticCovarianceMatrix Φ P) / n + (p : ℝ) / (2 * ((n : ℝ)^2 * ρ)))) := by
  let B : E p →L[ℝ] E p := L • ContinuousLinearMap.id ℝ (E p)
  have hid : gram (ContinuousLinearMap.id ℝ (E p)) = ContinuousLinearMap.id ℝ (E p) := by
    simp [gram]
  rw [← hid, gaussianEstimator_quadraticRisk_eq (P := P) Φ n ρ
    (show LipschitzWith ‖B‖₊ (fun y : E p => L • y) from B.lipschitz)
    (measurable_id.const_smul L) (ContinuousLinearMap.id ℝ (E p))]
  simp only [ContinuousLinearMap.id_apply, ← smul_sub]
  change ENNReal.ofReal (∫ y, ‖B (y - ∫ x, Φ.toFun x ∂P)‖^2 ∂iidOutputLaw (gaussianEmpiricalMean Φ n ρ) P) = _
  rw [gaussianEmpiricalMean, output_linearRisk_eq_noise,
    secondMoment_linearMap_trace (fun z : E p => z)
      (centeredReleaseLaw_memLp (P := P) Φ n _ 2 (by norm_num)),
    centeredReleaseLaw_secondMoment_matrix Φ hn]
  have hB : operatorMatrix p B = L • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    change operatorMatrix p (L • ContinuousLinearMap.id ℝ (E p)) = _
    rw [map_smul]
    congr 1
    exact LinearMap.toMatrix_id _
  rw [hB]
  have hv : (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2)) : ℝ) =
      1 / (2 * ((n : ℝ)^2 * ρ)) := by
    rw [Real.coe_toNNReal _ (by positivity), mul_pow, Real.sq_sqrt hρ.le]
  rw [hv]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  congr 1
  ring

end FormalDP
end

end

section

/-! A single globally measurable moment inverse and its actual private Gaussian releases.
This closes the estimator-construction dependency of `lem:unified-fixed-stat`;
second/fourth moments and uniform stochastic risk limits are separate obligations. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The manuscript readout: a C¹ local inverse after Euclidean projection onto
one closed ball centered at the actual mean, with image inside the model domain. -/
def IsProjectedMeanReadout (θ₀ : U) (Φ : UnitDiameterStatistic X (E p))
    (F : E p → E p) : Prop :=
  ∃ c : ClosedBallInverseChart (M.statisticMeanMap Φ) U,
    θ₀.val ∈ c.source ∧ c.center = M.statisticMeanMap Φ θ₀.val ∧ F = c.readout

/-- A differentiable local mean inverse retaining the manuscript's literal
closed-ball projection construction, including its admissible compact image. -/
def IsStatisticMeanInverse (θ₀ : U) (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) : Prop :=
  ∃ (K : ℝ≥0) (B : E p →L[ℝ] E p), LipschitzWith K F ∧
    (∀ᶠ θ in 𝓝 θ₀.val, F (M.statisticMeanMap Φ θ) = θ) ∧
    HasStrictFDerivAt F B (M.statisticMeanMap Φ θ₀.val) ∧
    M.IsProjectedMeanReadout θ₀ Φ F

/-- A fixed statistic with nonsingular mean derivative gives one globally Lipschitz
local inverse and a private estimator for every positive budget and every sample size.
The inverse derivative's matrix is identified with the same statistic's score matrix. -/
theorem exists_private_momentInverse
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) (Φ : UnitDiameterStatistic X (E p))
    (hA : (statisticScoreMatrix (M.score θ₀) Φ).det ≠ 0) :
    ∃ (F : E p → E p) (K : ℝ≥0) (B : E p →L[ℝ] E p),
      M.IsProjectedMeanReadout θ₀ Φ F ∧
      LipschitzWith K F ∧ Measurable F ∧
      (∀ᶠ θ in 𝓝 θ₀.val, F (M.statisticMeanMap Φ θ) = θ) ∧
      HasStrictFDerivAt F B (M.statisticMeanMap Φ θ₀.val) ∧
      operatorMatrix p B = (statisticScoreMatrix (M.score θ₀) Φ)⁻¹ ∧
      ∀ (n : ℕ) (ρ : ℝ) (_hρ : 0 < ρ),
        ∃ hF : Measurable F,
          IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hF) ρ := by
  have hc := (M.statisticMeanMap_contDiffOn hC1 Φ θ₀.val θ₀.property).contDiffAt
    (M.open_domain.mem_nhds θ₀.property)
  obtain ⟨c, hθc, hcenter⟩ := exists_closedBallInverseChart M.open_domain θ₀.property hc
    (scoreOperator (M.score θ₀) Φ.toFun (Φ.memLp _ 2))
    (M.statisticMeanMap_hasFDerivAt Φ θ₀) hA
  obtain ⟨e, he⟩ := exists_equiv_of_operatorMatrix_det_ne_zero
    (scoreOperator (M.score θ₀) Φ.toFun (Φ.memLp _ 2)) hA
  have hd := c.readout_hasStrictFDerivAt hθc e (by
    rw [he]
    exact M.statisticMeanMap_hasFDerivAt Φ θ₀)
  have hF := c.readout_properties.1
  have hleft : ∀ᶠ θ in 𝓝 θ₀.val, c.readout (M.statisticMeanMap Φ θ) = θ := by
    filter_upwards [c.open_source.mem_nhds hθc] with θ hθ
    exact c.readout_properties.2.2.2 θ (subset_closure hθ)
  refine ⟨c.readout, c.lipschitzConstant, e.symm, ⟨c, hθc, hcenter, rfl⟩,
    hF, hF.continuous.measurable, hleft, hd, ?_, ?_⟩
  · rw [operatorMatrix_equiv_symm, he]
    rfl
  · intro n ρ hρ
    exact ⟨hF.continuous.measurable,
      gaussianEmpiricalMean_postprocess_isZCDP Φ n ρ hρ c.readout hF.continuous.measurable⟩
/-- The near-optimal statistic and one globally Lipschitz inverse are chosen before
sample size and privacy budget. Its derivative covariance attains the variational
constant up to ε. This statement does not assert a stochastic risk limit. -/
theorem exists_nearOptimal_private_momentInverse
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (K : ℝ≥0)
      (B : E p →L[ℝ] E p),
      M.IsProjectedMeanReadout θ₀ Φ F ∧
      LipschitzWith K F ∧ Measurable F ∧
      (∀ᶠ θ in 𝓝 θ₀.val, F (M.statisticMeanMap Φ θ) = θ) ∧
      HasStrictFDerivAt F B (M.statisticMeanMap Φ θ₀.val) ∧
      Matrix.trace (W * (operatorMatrix p B *
        mixedCovariance (statisticCovarianceMatrix Φ
          (μ.withDensity (fun x => M.density θ₀.val x))) β *
        (operatorMatrix p B).conjTranspose)) <
          (unifiedEfficiencyConstant (M.score θ₀) W hβ).toReal + ε ∧
      ∀ (n : ℕ) (ρ : ℝ) (_hρ : 0 < ρ),
        ∃ hF : Measurable F,
          IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hF) ρ := by
  obtain ⟨Φ, _, _, hA, _, hloss⟩ := M.exists_nearOptimal_statistic_of_C1 hC1 θ₀ hW hβ hI hε
  obtain ⟨F, K, B, hproj, hF, hm, hleft, hd, hB, hp⟩ := M.exists_private_momentInverse hC1 θ₀ Φ hA
  exact ⟨Φ, F, K, B, hproj, hF, hm, hleft, hd, by simpa only [hB] using hloss, hp⟩
end FormalDP.DQMDensityModel
end

end

section

/-! Fixed-statistic local upper bound for actual private estimator kernels.
The variance is the manuscript's τ²=n²ρ and the loss is any PSD operator. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Exact uniform risk convergence for the actual postprocessed Gaussian mechanism,
with the original PSD quadratic loss and the calibrated privacy-budget sequence. -/
theorem momentInverse_quadraticRisk_uniform
    (Φ : UnitDiameterStatistic X (E p)) {F : E p → E p} {K : ℝ≥0}
    (B : E p →L[ℝ] E p) (θ₀ : U) (hF : LipschitzWith K F) (hFm : Measurable F)
    (hleft : ∀ᶠ t in 𝓝 θ₀.val, F (M.statisticMeanMap Φ t) = t)
    (hd : HasStrictFDerivAt F B (M.statisticMeanMap Φ θ₀.val))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (A : ℕ → Set U) (ρ : ℕ → ℝ) (β : ℝ)
    (hA : ∀ V ∈ 𝓝 θ₀, ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n, t ∈ V)
    (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hβ : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n,
      |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hFm)
        (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val).toReal /
        commonVarianceScale (n : ℝ) (((n : ℝ) * Real.sqrt (ρ n)) ^ 2) -
        Matrix.trace (operatorMatrix p W * (operatorMatrix p B *
          mixedCovariance (statisticCovarianceMatrix Φ
            (μ.withDensity (fun x => M.density θ₀.val x))) β *
              (operatorMatrix p B).conjTranspose))| < ε := by
  obtain ⟨R, rfl⟩ := positiveSemidefinite_exists_gram hW
  have hT : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ) * Real.sqrt (ρ n)) ^ 2 := by
    filter_upwards [hρ, eventually_gt_atTop 0] with n hn hn0
    positivity
  have ht := M.momentInverse_output_risk_uniform Φ B R θ₀ hF hleft hd A
    (fun n => ((n : ℝ) * Real.sqrt (ρ n)) ^ 2) β hA hT hs hβ
  have he (n : ℕ) (t : U) :
      (quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hFm)
        (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) (gram R) t.val).toReal =
      ∫ y, ‖R (F y - t.val)‖ ^ 2 ∂iidOutputLaw (gaussianEmpiricalMean Φ n (ρ n))
        (μ.withDensity (fun x => M.density t.val x)) := by
    rw [gaussianEstimator_quadraticRisk_eq Φ n (ρ n) hF hFm R t.val,
      ENNReal.toReal_ofReal (integral_nonneg (fun y => sq_nonneg _))]
  intro ε hε
  filter_upwards [ht ε hε] with n hn
  intro t ht
  rw [he n t]
  simpa only [gaussianEmpiricalMean, one_div, trace_lossFactor_covariance] using hn t ht
end FormalDP.DQMDensityModel
end

end

section

/-! One near-optimal statistic and private estimator, chosen before the budget and
shrinking windows. This is the uniform risk input to slow diagonal attainment. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- For every accuracy, one actual private moment inverse has uniformly near-optimal
risk on every shrinking window and every budget sequence in the specified regime.
The same estimator is private for every positive budget, including initial samples. -/
theorem exists_nearOptimal_private_uniformRisk
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (hFm : Measurable F),
      M.IsStatisticMeanInverse θ₀ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
        IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hFm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (t : U),
        quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hFm)
          (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val ≠ ⊤) ∧
      ∀ (A : ℕ → Set U) (ρ : ℕ → ℝ),
        (∀ V ∈ 𝓝 θ₀, ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n, t ∈ V) →
        (∀ᶠ n in atTop, 0 < ρ n) →
        Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ)
          (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => samplingShare (n : ℝ)
          (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β) →
        ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n,
          (quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hFm)
            (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val).toReal /
            commonVarianceScale (n : ℝ) (((n : ℝ) * Real.sqrt (ρ n)) ^ 2) <
              (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ).toReal + ε := by
  obtain ⟨Φ, F, K, B, hproj, hF, hFm, hleft, hd, hnear, hp⟩ :=
    M.exists_nearOptimal_private_momentInverse hC1 θ₀
      ((operatorMatrix_posSemidef_iff W).mpr hW) hβ hI (half_pos hε)
  refine ⟨Φ, F, hFm, ⟨K, B, hF, hleft, hd, hproj⟩, ?_, ?_, ?_⟩
  · intro n ρ hρ
    obtain ⟨hm, hpriv⟩ := hp n ρ hρ
    exact hpriv
  · intro n ρ t
    exact gaussianEstimator_quadraticRisk_ne_top Φ n ρ hF hFm W hW t.val
  · intro A ρ hA hρ hs hshare
    have hu := M.momentInverse_quadraticRisk_uniform Φ B θ₀ hF hFm hleft hd W hW
      A ρ β hA hρ hs hshare (ε / 2) (half_pos hε)
    filter_upwards [hu] with n hn
    intro t ht
    have he := (abs_lt.mp (hn t ht)).2
    linarith
/-- One sequence of actual moment-inverse kernels has vanishing upper-risk slack.
Selection is deterministic and independent of the data and the true parameter. -/
theorem exists_private_diagonal_uniformRisk
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (A : ℕ → Set U) (ρ : ℕ → ℝ)
    (hA : ∀ V ∈ 𝓝 θ₀, ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n, t ∈ V)
    (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β)) :
    ∃ K : (n : ℕ) → EstimatorKernel X n p,
      (∀ n, 0 < ρ n → IsZCDP (K n) (ρ n)) ∧
      (∀ n, ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (hm : Measurable F),
        M.IsStatisticMeanInverse θ₀ Φ F ∧
        K n = (gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm) ∧
      (∀ (n : ℕ) (t : U), quadraticRisk (K n)
        (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val ≠ ⊤) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n,
        (quadraticRisk (K n) (iidLaw (μ.withDensity (fun x => M.density t.val x)) n)
          W t.val).toReal /
          commonVarianceScale (n : ℝ) (((n : ℝ) * Real.sqrt (ρ n)) ^ 2) <
            (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ).toReal + ε := by
  classical
  have hex (k : ℕ) := M.exists_nearOptimal_private_uniformRisk hC1 θ₀ W hW hβ hI
    (by positivity : 0 < (1 : ℝ) / (k + 1))
  choose Φ F hm hInv hp hf hu using hex
  let C := (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ).toReal
  let Q := fun k n => ∀ t ∈ A n,
    (quadraticRisk ((gaussianEmpiricalMean (Φ k) n (ρ n)).postprocess (F k) (hm k))
      (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val).toReal /
        commonVarianceScale (n : ℝ) (((n : ℝ) * Real.sqrt (ρ n)) ^ 2) < C + 1 / (k + 1)
  obtain ⟨k, hk, hgood⟩ := exists_eventual_diagonal Q (fun j => hu j A ρ hA hρ hs hshare)
  refine ⟨fun n => (gaussianEmpiricalMean (Φ (k n)) n (ρ n)).postprocess (F (k n)) (hm (k n)),
    ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact hp (k n) n (ρ n) hn
  · intro n
    exact ⟨Φ (k n), F (k n), hm (k n), hInv (k n), rfl⟩
  · intro n t
    exact hf (k n) n (ρ n) t
  · intro ε hε
    have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
    filter_upwards [hgood, he.eventually (eventually_lt_nhds hε)] with n hn hεn
    intro t ht
    exact (hn t ht).trans (add_lt_add_right hεn C)
end FormalDP.DQMDensityModel
end

end

section
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- A prescribed statistic sequence admits a slow private moment-inverse
sequence with the same limiting risk. Only the statistic index is slowed;
every selected statistic and its actual Gaussian release remain explicit. -/
theorem exists_prescribedStatistic_diagonal_uniformRisk
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (Φ : ℕ → UnitDiameterStatistic X (E p))
    (hdet : ∀ j, (statisticScoreMatrix (M.score θ₀) (Φ j)).det ≠ 0)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (β C : ℝ)
    (hC : Tendsto (fun j => Matrix.trace (operatorMatrix p W *
      ((statisticScoreMatrix (M.score θ₀) (Φ j))⁻¹ *
        mixedCovariance (statisticCovarianceMatrix (Φ j)
          (μ.withDensity (fun x => M.density θ₀.val x))) β *
        ((statisticScoreMatrix (M.score θ₀) (Φ j))⁻¹).conjTranspose))) atTop (𝓝 C))
    (A : ℕ → Set U) (ρ : ℕ → ℝ)
    (hA : ∀ V ∈ 𝓝 θ₀, ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n, t ∈ V)
    (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ)
      (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
      (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 β)) :
    ∃ (j : ℕ → ℕ) (F : ℕ → E p → E p) (hm : ∀ k, Measurable (F k)),
      Tendsto j atTop atTop ∧
      (∀ k, M.IsStatisticMeanInverse θ₀ (Φ k) (F k)) ∧
      (∀ n, 0 < ρ n → IsZCDP
        ((gaussianEmpiricalMean (Φ (j n)) n (ρ n)).postprocess (F (j n)) (hm (j n))) (ρ n)) ∧
      (∀ n (t : U), quadraticRisk
        ((gaussianEmpiricalMean (Φ (j n)) n (ρ n)).postprocess (F (j n)) (hm (j n)))
        (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val ≠ ⊤) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n,
        |(quadraticRisk
          ((gaussianEmpiricalMean (Φ (j n)) n (ρ n)).postprocess (F (j n)) (hm (j n)))
          (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val).toReal /
          commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)-C| < ε := by
  classical
  choose F L B hproj hF hm hleft hd hB hp using
    fun k => M.exists_private_momentInverse hC1 θ₀ (Φ k) (hdet k)
  let c := fun k => Matrix.trace (operatorMatrix p W *
    ((statisticScoreMatrix (M.score θ₀) (Φ k))⁻¹ *
      mixedCovariance (statisticCovarianceMatrix (Φ k)
        (μ.withDensity (fun x => M.density θ₀.val x))) β *
      ((statisticScoreMatrix (M.score θ₀) (Φ k))⁻¹).conjTranspose))
  let risk := fun k n (t : U) => (quadraticRisk
    ((gaussianEmpiricalMean (Φ k) n (ρ n)).postprocess (F k) (hm k))
    (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val).toReal /
    commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)
  let Q := fun k n => ∀ t ∈ A n, |risk k n t-c k| < 1/(k+1 : ℝ)
  have hQ k : ∀ᶠ n in atTop, Q k n := by
    have hh := M.momentInverse_quadraticRisk_uniform (Φ k) (B k) θ₀ (hF k) (hm k)
      (hleft k) (hd k) W hW A ρ β hA hρ hs hshare (1/(k+1 : ℝ)) (by positivity)
    simpa only [hB k] using hh
  obtain ⟨j, hj, hgood⟩ := exists_eventual_diagonal Q hQ
  refine ⟨j, F, hm, hj, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨L k, B k, hF k, hleft k, hd k, hproj k⟩
  · intro n hn
    exact (hp (j n) n (ρ n) hn).choose_spec
  · intro n t
    exact gaussianEstimator_quadraticRisk_ne_top (Φ (j n)) n (ρ n) (hF (j n)) (hm (j n)) W hW t.val
  · intro ε hε
    have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hj
    have hc : Tendsto (fun n => |c (j n)-C|) atTop (𝓝 0) := by
      simpa only [c, Function.comp_def, sub_self, abs_zero] using ((hC.comp hj).sub_const C).abs
    filter_upwards [hgood, he.eventually (gt_mem_nhds (half_pos hε)),
      hc.eventually (gt_mem_nhds (half_pos hε))] with n hn hεn hcn
    intro t ht
    dsimp only [Function.comp_def] at hεn
    have hq := hn t ht
    have htri := abs_sub_le (risk (j n) n t) (c (j n)) C
    change |risk (j n) n t-C| < ε
    linarith

/-- Positive statistic information converts an extended inverse-loss limit to
the exact inverse-map covariance trace required by prescribed-statistic attainment. -/
theorem statisticSequence_inverseRisk_tendsto (θ₀ : U)
    (Φ : ℕ → UnitDiameterStatistic X (E p))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    {β C : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hC0 : 0 ≤ C)
    (hH : ∀ j, (unifiedStatisticInformation (M.score θ₀) (Φ j) hβ).PosDef)
    (hlim : Tendsto (fun j => extendedInverseLoss (operatorMatrix p W)
      (unifiedStatisticInformation (M.score θ₀) (Φ j) hβ)) atTop (𝓝 (ENNReal.ofReal C))) :
    Tendsto (fun j => Matrix.trace (operatorMatrix p W *
      ((statisticScoreMatrix (M.score θ₀) (Φ j))⁻¹ *
        mixedCovariance (statisticCovarianceMatrix (Φ j)
          (μ.withDensity (fun x => M.density θ₀.val x))) β *
        ((statisticScoreMatrix (M.score θ₀) (Φ j))⁻¹).conjTranspose))) atTop (𝓝 C) := by
  have hw := (operatorMatrix_posSemidef_iff W).mpr hW
  have hh := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim
  rw [ENNReal.toReal_ofReal hC0] at hh
  apply hh.congr'
  filter_upwards [] with j
  simp only [Function.comp_apply]
  have hi := unifiedMatrixInformation_posDef_inversion
    (statisticScoreMatrix (M.score θ₀) (Φ j)) (statisticCovarianceMatrix_posSemidef _)
    hβ (hH j)
  rw [extendedInverseLoss_eq_finite hw (hH j),
    ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hw (hH j))]
  rw [hi.2.2]
  rfl

/-- A prescribed statistic with positive information and exact inverse loss has
one actual mean-inverse mechanism attaining that loss on every shrinking window. -/
theorem exists_fixedStatistic_exact_uniformRisk
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) (Φ : UnitDiameterStatistic X (E p))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    {β C : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hH : (unifiedStatisticInformation (M.score θ₀) Φ hβ).PosDef)
    (hL : extendedInverseLoss (operatorMatrix p W) (unifiedStatisticInformation (M.score θ₀) Φ hβ) =
      ENNReal.ofReal C) :
    ∃ (F : E p → E p) (hm : Measurable F),
      M.IsStatisticMeanInverse θ₀ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (t : U), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val ≠ ⊤) ∧
      ∀ (A : ℕ → Set U) (ρ : ℕ → ℝ),
        (∀ V ∈ 𝓝 θ₀, ∀ᶠ n in atTop, ∀ t ∈ A n, t ∈ V) →
        (∀ᶠ n in atTop, 0 < ρ n) →
        Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => samplingShare (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 β) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A n,
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val).toReal /
            commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)-C| < ε := by
  have hi := unifiedMatrixInformation_posDef_inversion (statisticScoreMatrix (M.score θ₀) Φ)
    (statisticCovarianceMatrix_posSemidef Φ) hβ hH
  obtain ⟨F, L, B, hproj, hF, hm, hleft, hd, hB, hp⟩ := M.exists_private_momentInverse hC1 θ₀ Φ hi.1
  have hw := (operatorMatrix_posSemidef_iff W).mpr hW
  have hl := congrArg ENNReal.toReal hL
  rw [extendedInverseLoss_eq_finite hw hH,
    ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hw hH), ENNReal.toReal_ofReal hC] at hl
  have htrace : Matrix.trace (operatorMatrix p W * (operatorMatrix p B *
      mixedCovariance (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density θ₀.val x))) β *
      (operatorMatrix p B).conjTranspose)) = C := by
    rw [hB, hi.2.2]
    exact hl
  refine ⟨F, hm, ⟨L, B, hF, hleft, hd, hproj⟩, ?_, ?_, ?_⟩
  · intro n ρ hρ
    exact (hp n ρ hρ).choose_spec
  · intro n ρ t
    exact gaussianEstimator_quadraticRisk_ne_top Φ n ρ hF hm W hW t.val
  · intro A ρ hA hρ hs hshare ε hε
    have hh := M.momentInverse_quadraticRisk_uniform Φ B θ₀ hF hm hleft hd W hW A ρ β hA hρ hs hshare ε hε
    simpa only [htrace] using hh

end FormalDP.DQMDensityModel
end

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (E p)} (M : DQMDensityModel μ U)
theorem exists_fixedStatistic_allShares_uniformRisk
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) (Φ : UnitDiameterStatistic X (E p))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (C : ℝ → ℝ) (hC : ∀ β ∈ Set.Icc (0 : ℝ) 1, 0 ≤ C β)
    (hH : ∀ (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1), (unifiedStatisticInformation (M.score θ₀) Φ hβ).PosDef)
    (hL : ∀ (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1), extendedInverseLoss (operatorMatrix p W) (unifiedStatisticInformation (M.score θ₀) Φ hβ) =
      ENNReal.ofReal (C β)) :
    ∃ (F : E p → E p) (hm : Measurable F),
      M.IsStatisticMeanInverse θ₀ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (t : U), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val ≠ ⊤) ∧
      ∀ (β : ℝ) (_ : β ∈ Set.Icc (0 : ℝ) 1) (A : ℕ → Set U) (ρ : ℕ → ℝ),
        (∀ V ∈ 𝓝 θ₀, ∀ᶠ n in atTop, ∀ t ∈ A n, t ∈ V) →
        (∀ᶠ n in atTop, 0 < ρ n) →
        Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => samplingShare (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 β) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A n,
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val).toReal /
            commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)-C β| < ε := by
  have hb0 : (0 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hi0 := unifiedMatrixInformation_posDef_inversion (statisticScoreMatrix (M.score θ₀) Φ)
    (statisticCovarianceMatrix_posSemidef Φ) hb0 (hH 0 hb0)
  obtain ⟨F, L, B, hproj, hF, hm, hleft, hd, hB, hp⟩ := M.exists_private_momentInverse hC1 θ₀ Φ hi0.1
  refine ⟨F, hm, ⟨L, B, hF, hleft, hd, hproj⟩, ?_, ?_, ?_⟩
  · intro n ρ hρ
    exact (hp n ρ hρ).choose_spec
  · intro n ρ t
    exact gaussianEstimator_quadraticRisk_ne_top Φ n ρ hF hm W hW t.val
  · intro β hβ A ρ hA hρ hs hshare ε hε
    have hi := unifiedMatrixInformation_posDef_inversion (statisticScoreMatrix (M.score θ₀) Φ)
      (statisticCovarianceMatrix_posSemidef Φ) hβ (hH β hβ)
    have hw := (operatorMatrix_posSemidef_iff W).mpr hW
    have hl := congrArg ENNReal.toReal (hL β hβ)
    rw [extendedInverseLoss_eq_finite hw (hH β hβ),
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hw (hH β hβ)), ENNReal.toReal_ofReal (hC β hβ)] at hl
    have htrace : Matrix.trace (operatorMatrix p W * (operatorMatrix p B *
        mixedCovariance (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density θ₀.val x))) β *
        (operatorMatrix p B).conjTranspose)) = C β := by
      rw [hB, hi.2.2]
      exact hl
    have hh := M.momentInverse_quadraticRisk_uniform Φ B θ₀ hF hm hleft hd W hW A ρ β hA hρ hs hshare ε hε
    simpa only [htrace] using hh
end FormalDP.DQMDensityModel
