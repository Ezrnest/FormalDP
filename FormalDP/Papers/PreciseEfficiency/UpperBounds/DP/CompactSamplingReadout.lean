import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactSamplingRelease
import FormalDP.Statistics.Models.Categorical.Influence

/-!
# Model-derived efficient readouts for compact sampling

The full-coordinate probability derivative and efficient readout in
`eq:compact-finite-sampling-estimator`. The readout acts on the original
zero-sum half-L¹ count space. Its continuity, derivative identity, and
multinomial covariance are derived from the model.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix RealInnerProductSpace Topology
namespace FormalDP
variable {d p m : ℕ}

/-- Restore the baseline row of a probability derivative. -/
def dpCompactProbabilityDerivative (B : E p →L[ℝ] E d) :
    Matrix (Option (Fin d)) (Fin p) ℝ :=
  categoricalBaselineMatrix d * rectangularOperatorMatrix B

theorem dpCompactProbabilityDerivative_mulVec (B : E p →L[ℝ] E d) (h : E p) :
    dpCompactProbabilityDerivative B *ᵥ WithLp.ofLp h =
      (countStateCenteredEmbedding (B h)).val := by
  rw [dpCompactProbabilityDerivative, ← Matrix.mulVec_mulVec,
    rectangularOperatorMatrix_mulVec, countStateCenteredEmbedding_val]

theorem dpCompactProbabilityDerivative_injective (B : E p →L[ℝ] E d)
    (hB : Function.Injective B) : Function.Injective (dpCompactProbabilityDerivative B).mulVec := by
  intro x y hxy
  have he : (countStateCenteredEmbedding (B (WithLp.toLp 2 x))).val =
      (countStateCenteredEmbedding (B (WithLp.toLp 2 y))).val := by
    simpa only [CountChannelVector, ← dpCompactProbabilityDerivative_mulVec, WithLp.ofLp_toLp] using hxy
  have hb : B (WithLp.toLp 2 x) = B (WithLp.toLp 2 y) := by
    ext i
    exact congrFun he (some i)
  exact congrArg WithLp.ofLp (hB hb)

theorem dpCompactProbabilityDerivative_sum (B : E p →L[ℝ] E d) (j : Fin p) :
    ∑ a, dpCompactProbabilityDerivative B a j = 0 := by
  have he := dpCompactProbabilityDerivative_mulVec B (EuclideanSpace.basisFun (Fin p) ℝ j)
  have hs := (countStateCenteredEmbedding (B (EuclideanSpace.basisFun (Fin p) ℝ j))).property
  rw [← he] at hs
  simpa [EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct] using hs

/-- The full-cell Fisher matrix in the manuscript. -/
def dpCompactEfficientInformation (q : CategoricalParameter d) (B : E p →L[ℝ] E d) :
    Matrix (Fin p) (Fin p) ℝ :=
  finiteProbabilityInformation (categoricalWeight q.val) (dpCompactProbabilityDerivative B)

theorem dpCompactEfficientInformation_posDef (q : CategoricalParameter d)
    (B : E p →L[ℝ] E d) (hB : Function.Injective B) :
    (dpCompactEfficientInformation q B).PosDef :=
  finiteProbabilityInformation_posDef _ _ (categoricalWeight_pos q)
    (dpCompactProbabilityDerivative_injective B hB)

/-- The actual linear map used by the pilot-dependent Laplace release. -/
def dpCompactEfficientReadout (q : CategoricalParameter d)
    (B : E p →L[ℝ] E d) (J : E p →L[ℝ] E m) :
    CountChannelCentered (Option (Fin d)) →L[ℝ] E m :=
  CountChannelCentered.readout (finiteProbabilityReadout (categoricalWeight q.val)
    (dpCompactProbabilityDerivative B) (rectangularOperatorMatrix J))

/-- Exact calibration to the target derivative, with no externally supplied
inverse-information or readout identity. -/
theorem dpCompactEfficientReadout_derivative (q : CategoricalParameter d)
    (B : E p →L[ℝ] E d) (J : E p →L[ℝ] E m) (hB : Function.Injective B) (h : E p) :
    dpCompactEfficientReadout q B J (countStateCenteredEmbedding (B h)) = J h := by
  apply WithLp.ofLp_injective 2
  simp only [dpCompactEfficientReadout, CountChannelCentered.readout_apply, WithLp.ofLp_toLp]
  rw [← dpCompactProbabilityDerivative_mulVec, Matrix.mulVec_mulVec,
    finiteProbabilityReadout_derivative _ _ _ (dpCompactEfficientInformation_posDef q B hB),
    rectangularOperatorMatrix_mulVec]

/-- The covariance uses the actual categorical sampling covariance. -/
theorem dpCompactEfficientReadout_covariance (q : CategoricalParameter d)
    (B : E p →L[ℝ] E d) (J : E p →L[ℝ] E m) (hB : Function.Injective B) :
    let L := (dpCompactEfficientReadout q B J).comp countStateCenteredLinearEmbedding
    rectangularOperatorMatrix L * categoricalCovariance q.val *
        (rectangularOperatorMatrix L).transpose =
      rectangularOperatorMatrix J * (dpCompactEfficientInformation q B)⁻¹ *
        (rectangularOperatorMatrix J).transpose := by
  dsimp only
  let T := finiteProbabilityReadout (categoricalWeight q.val)
    (dpCompactProbabilityDerivative B) (rectangularOperatorMatrix J)
  have hc : categoricalBaselineMatrix d * categoricalCovariance q.val *
      (categoricalBaselineMatrix d).transpose =
      Matrix.diagonal (categoricalWeight q.val) -
        Matrix.vecMulVec (categoricalWeight q.val) (categoricalWeight q.val) := by
    simpa [categoricalWeight] using
      categoricalBaselineMatrix_covariance (categoricalWeight q.val) (categoricalWeight_sum q.val)
  change rectangularOperatorMatrix ((CountChannelCentered.readout T).comp _) * _ *
    (rectangularOperatorMatrix ((CountChannelCentered.readout T).comp _)).transpose = _
  rw [countStateCenteredReadout_matrix, Matrix.transpose_mul]
  calc
    _ = T * (categoricalBaselineMatrix d * categoricalCovariance q.val *
        (categoricalBaselineMatrix d).transpose) * T.transpose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hc]
      exact finiteProbabilityReadout_covariance _ _ _ (fun a => (categoricalWeight_pos q a).ne')
        (dpCompactProbabilityDerivative_sum B) (dpCompactEfficientInformation_posDef q B hB)

/-- Continuous model derivatives determine a continuous count-space readout. -/
theorem dpCompactEfficientReadout_continuous {S : Type*} [TopologicalSpace S]
    (q : S → CategoricalParameter d) (B : S → E p →L[ℝ] E d) (J : S → E p →L[ℝ] E m)
    (hq : Continuous q) (hB : Continuous B) (hJ : Continuous J)
    (hfull : ∀ t, Function.Injective (B t)) :
    Continuous (fun t => dpCompactEfficientReadout (q t) (B t) (J t)) := by
  have hπ : Continuous (fun t => categoricalWeight (q t).val) := by
    apply continuous_pi
    intro a
    cases a <;> simp only [categoricalWeight, Option.elim_none, Option.elim_some] <;> fun_prop
  have hb : Continuous (fun t => dpCompactProbabilityDerivative (B t)) :=
    continuous_const.matrix_mul (rectangularOperatorMatrix_continuous.comp hB)
  exact CountChannelCentered.readout_continuous.comp
    (finiteProbabilityReadout_continuous _ _ _ hπ hb
      (rectangularOperatorMatrix_continuous.comp hJ) (fun t => categoricalWeight_pos (q t))
      (fun t => dpCompactEfficientInformation_posDef (q t) (B t) (hfull t)))

/-- The quantitative full-rank hypothesis used by the compact charts implies
injectivity of the probability derivative itself. -/
theorem dpCompactDerivative_injective_of_bound (B : E p →L[ℝ] E d) (M : ℝ)
    (hfull : ∀ h, ‖h‖ ≤ M * ‖countStateCenteredEmbedding (B h)‖) :
    Function.Injective B := by
  intro x y hxy
  have hb : B (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have he : countStateCenteredEmbedding (B (x - y)) = 0 := by
    rw [hb]
    exact map_zero countStateCenteredLinearEmbedding
  have hn : ‖x - y‖ ≤ 0 := by simpa only [he, norm_zero, mul_zero] using hfull (x - y)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

/-- The readout obtained from the derivatives of the actual probability map
and the actual target. Values outside the regularity neighborhood are unused. -/
def dpCompactModelReadout (q : E p → CategoricalParameter d) (ψ : E p → E m) (t : E p) :
    CountChannelCentered (Option (Fin d)) →L[ℝ] E m :=
  dpCompactEfficientReadout (q t) (fderiv ℝ (fun t => (q t).val) t) (fderiv ℝ ψ t)

/-- On an open chart, pointwise full rank suffices for readout continuity. -/
theorem dpCompactModelReadout_continuousOn {d p m : ℕ}
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {V : Set (E p)} (hV : IsOpen V)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) V) (hψ : ContDiffOn ℝ 1 ψ V)
    (hfull : ∀ t ∈ V, Function.Injective (fderiv ℝ (fun t => (q t).val) t)) :
    ContinuousOn (dpCompactModelReadout q ψ) V := by
  rw [continuousOn_iff_continuous_restrict]
  exact dpCompactEfficientReadout_continuous _ _ _
    (hq.continuousOn.restrict.subtype_mk (fun t => (q t).property))
    (hq.continuousOn_fderiv_of_isOpen hV le_rfl).restrict
    (hψ.continuousOn_fderiv_of_isOpen hV le_rfl).restrict (fun t => hfull t t.property)

/-- Neighborhood C¹ and the manuscript's quantitative rank condition supply
continuity on the pilot space. C², used later for bias, is not needed here. -/
theorem dpCompactModelReadout_continuous (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    {M : ℝ} (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖) :
    Continuous (fun t : K => dpCompactModelReadout q ψ t) := by
  have hqc : Continuous (fun t : K => q t) :=
    ((hq.continuousOn.mono hKU).restrict).subtype_mk (fun t => (q t).property)
  exact dpCompactEfficientReadout_continuous _ _ _ hqc
    ((hq.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU).restrict
    ((hψ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU).restrict
    (fun t => dpCompactDerivative_injective_of_bound _ M (hfull t t.property))

theorem dpCompactModelReadout_derivative (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {t : E p} {M : ℝ}
    (hfull : ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖) (h : E p) :
    dpCompactModelReadout q ψ t
        (countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)) = fderiv ℝ ψ t h :=
  dpCompactEfficientReadout_derivative _ _ _ (dpCompactDerivative_injective_of_bound _ M hfull) h

/-- Sampling covariance when the true parameter differs from the pilot.
The center selects the readout; the true parameter selects the covariance. -/
def dpCompactModelSamplingCovariance (q : E p → CategoricalParameter d) (ψ : E p → E m)
    (t θ : E p) : Matrix (Fin m) (Fin m) ℝ :=
  let L := (dpCompactModelReadout q ψ t).comp countStateCenteredLinearEmbedding
  rectangularOperatorMatrix L * categoricalCovariance (q θ).val *
    (rectangularOperatorMatrix L).transpose

theorem dpCompactModelSamplingCovariance_diagonal (q : E p → CategoricalParameter d)
    (ψ : E p → E m) {t : E p} {M : ℝ}
    (hfull : ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖) :
    dpCompactModelSamplingCovariance q ψ t t =
      rectangularOperatorMatrix (fderiv ℝ ψ t) *
        (dpCompactEfficientInformation (q t) (fderiv ℝ (fun t => (q t).val) t))⁻¹ *
          (rectangularOperatorMatrix (fderiv ℝ ψ t)).transpose :=
  dpCompactEfficientReadout_covariance _ _ _ (dpCompactDerivative_injective_of_bound _ M hfull)

section ModelRelease
variable (q : E p → CategoricalParameter d) (ψ : E p → E m)
  {U K : Set (E p)} (hU : IsOpen U) (hKU : K ⊆ U)
  (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
  {M : ℝ} (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
    ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)

include hU hKU hq hψ hfull

/-- Joint continuity covers a random moving center and the true data
parameter at once; the covariance is not frozen at the pilot. -/
theorem dpCompactModelSamplingCovariance_continuous :
    Continuous (fun x : K × K => dpCompactModelSamplingCovariance q ψ x.1 x.2) := by
  have hT := dpCompactModelReadout_continuous q ψ hU hKU hq hψ hfull
  have hA : Continuous (fun t : K => rectangularOperatorMatrix
      ((dpCompactModelReadout q ψ t).comp countStateCenteredLinearEmbedding)) :=
    rectangularOperatorMatrix_continuous.comp (hT.clm_comp continuous_const)
  have hqc : Continuous (fun t : K => (q t).val) := (hq.continuousOn.mono hKU).restrict
  have hV : Continuous (fun t : K => categoricalCovariance (q t).val) := by
    apply continuous_matrix
    intro i j
    by_cases hij : i = j <;>
      simp only [categoricalCovariance, Matrix.sub_apply, Matrix.diagonal,
        Matrix.vecMulVec, Matrix.of_apply, hij, ite_true, ite_false] <;> fun_prop
  exact ((hA.comp continuous_fst).matrix_mul (hV.comp continuous_snd)).matrix_mul
    (hA.comp continuous_fst).matrix_transpose

/-- Uniform stability of the efficient covariance trace over a compact set.
This is the sampling term of the exact risk decomposition. -/
theorem dpCompactModelSamplingCovariance_uniform (hK : IsCompact K)
    (W : E m →L[ℝ] E m) {e : ℝ} (he : 0 < e) :
    ∃ r > 0, ∀ t ∈ K, ∀ θ ∈ K, dist t θ < r →
      |Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ t θ) -
        Matrix.trace (operatorMatrix m W *
          (rectangularOperatorMatrix (fderiv ℝ ψ θ) *
            (dpCompactEfficientInformation (q θ) (fderiv ℝ (fun t => (q t).val) θ))⁻¹ *
              (rectangularOperatorMatrix (fderiv ℝ ψ θ)).transpose))| ≤ e := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun x : K × K =>
      Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ x.1 x.2)) :=
    (continuous_const.matrix_mul
      (dpCompactModelSamplingCovariance_continuous q ψ hU hKU hq hψ hfull)).matrix_trace
  obtain ⟨r, hr, hclose⟩ := Metric.uniformContinuous_iff_le.mp
    (CompactSpace.uniformContinuous_of_continuous hc) e he
  refine ⟨r, hr, ?_⟩
  intro t ht θ hθ hdist
  have hh := hclose (a := (⟨t, ht⟩, ⟨θ, hθ⟩)) (b := (⟨θ, hθ⟩, ⟨θ, hθ⟩))
    (by simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), Subtype.dist_eq] using hdist.le)
  simpa only [Real.dist_eq, dpCompactModelSamplingCovariance_diagonal q ψ (hfull θ hθ)] using hh

/-- The actual Laplace noise disappears uniformly for the model-derived
readout under the original sampling-regime budget sequence. -/
theorem dpCompactModelReadout_noise_sampling_uniform (hK : IsCompact K)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (b : ℕ → ℕ) {a κ : ℝ} (ha : 0 < a)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    TendstoUniformlyOn (fun n (t : K) =>
      (((b n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
        Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)))⁻¹) ^ 2 *
        (linearProfileNoise (dpCompactModelReadout q ψ t) κ).weightedSecondMoment W)
      (fun _ => 0) atTop univ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact dpCompactInfluenceNoise_sampling_uniform _
    (dpCompactModelReadout_continuous q ψ hU hKU hq hψ hfull) univ isCompact_univ W hW
    b ha hb ε δ hκ hκ1 hε hδ hγ0 hτ hshare hlam

/-- Specialize the actual two-block estimator to the model-derived readout.
No measurable kernel, continuous readout, or inverse matrix is supplied. -/
def dpCompactModelSamplingEstimator {n₁ n₂ : ℕ}
    (pilot : Mechanism (Option (Fin d)) K n₁) (κ η : ℝ) :
    EstimatorKernel (Option (Fin d)) (n₁ + n₂) m :=
  dpCompactSamplingEstimator pilot (fun t : K => q t)
    (((hq.continuousOn.mono hKU).restrict).subtype_mk (fun t => (q t).property)).measurable
    (fun t : K => dpCompactModelReadout q ψ t)
    (dpCompactModelReadout_continuous q ψ hU hKU hq hψ hfull)
    κ η ((n₂ : ℝ) * η)⁻¹ (fun t : K => ψ t) ((hψ.continuousOn.mono hKU).restrict).measurable

/-- The model-derived estimator retains the same budget as the private pilot,
including zero calibration and empty initial blocks. -/
theorem dpCompactModelSamplingEstimator_isApproxDP {n₁ n₂ : ℕ}
    (pilot : Mechanism (Option (Fin d)) K n₁) {κ ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hpilot : IsApproxDP pilot ε δ) :
    IsApproxDP (dpCompactModelSamplingEstimator (n₂ := n₂) q ψ hU hKU hq hψ hfull pilot
      κ (dpCalibratedEta κ ε δ)) ε δ :=
  dpCompactSamplingEstimator_isApproxDP _ _ _ _ _ _ _ _ hκ hκ1 hε hδ hpilot

/-- Exact physical risk of the same estimator, with the actual data parameter
and the random pilot center kept distinct. -/
theorem dpCompactModelSamplingEstimator_risk {n₁ n₂ : ℕ}
    (pilot : Mechanism (Option (Fin d)) K n₁) (κ η : ℝ)
    (hscale : (n₂ : ℝ) * η ≠ 0) (θ : E p)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) :
    let L := fun t : K => (dpCompactModelReadout q ψ t).comp countStateCenteredLinearEmbedding
    mechanismRisk (dpCompactModelSamplingEstimator (n₂ := n₂) q ψ hU hKU hq hψ hfull pilot κ η)
        (iidLaw (categoricalLaw (q θ)) (n₁ + n₂)) (quadraticLoss W (ψ θ)) =
      ∫⁻ t : K, ENNReal.ofReal ((n₂ : ℝ)⁻¹ *
          Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix (L t) *
            categoricalCovariance (q θ).val * (rectangularOperatorMatrix (L t)).transpose)) +
        (((n₂ : ℝ) * η)⁻¹) ^ 2 *
          (linearProfileNoise (dpCompactModelReadout q ψ t) κ).weightedSecondMoment W +
        ⟪ψ θ - ψ t - L t ((q θ).val - (q t).val),
          W (ψ θ - ψ t - L t ((q θ).val - (q t).val))⟫)
        ∂iidOutputLaw pilot (categoricalLaw (q θ)) :=
  dpCompactSamplingEstimator_physical_risk _ _ _ _ _ κ η hscale _ _ _ W hW _

end ModelRelease
end FormalDP
