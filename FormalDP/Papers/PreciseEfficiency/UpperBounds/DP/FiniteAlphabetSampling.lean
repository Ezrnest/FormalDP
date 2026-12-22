import FormalDP.Statistics.Models.Categorical.Regularity
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.InfluenceModelRisk

/-!
# Actual finite-alphabet sampling release

The original T_* count release, its three-term finite-sample risk, and
fixed-window sampling bound under only central probability differentiability.
Source: `lem:finite-alphabet-sampling-attainment` and
`eq:finite-alphabet-risk-decomposition`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix
namespace FormalDP

private theorem categorical_identity_mass (q : CategoricalParameter d) :
    (fun a => (categoricalLaw q).real (id ⁻¹' {a})) = categoricalWeight q.val := by
  funext a
  simp [Measure.real, categoricalLaw_singleton, (categoricalWeight_pos q a).le]

private theorem categorical_identity_mass_ne_zero (q : CategoricalParameter d) (a : Option (Fin d)) :
    categoricalLaw q (id ⁻¹' {a}) ≠ 0 := by
  simp only [Set.preimage_id, categoricalLaw_singleton, ne_eq, ENNReal.ofReal_eq_zero]
  exact not_le.mpr (categoricalWeight_pos q a)

/-- The same original count release has the exact sampling, privacy-noise,
and squared-bias decomposition at every alternative categorical law. -/
theorem finiteAlphabet_sampling_normalizedRisk
    {p d m : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    {U : Set (E p)} (hU : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (J : Matrix (Fin m) (Fin p) ℝ) (θ : E p) (n : ℕ) {κ ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hscale : (n : ℝ) * dpCalibratedEta κ ε δ * Real.sqrt (dpSigmaSq n ε δ) ≠ 0)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (a : E m) :
    let s := (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score
    let T := finiteProbabilityReadout (categoricalWeight (q θ₀).val)
      (categoricalBaselineMatrix d * rectangularOperatorMatrix B) J
    let σ := Real.sqrt (dpSigmaSq n ε δ)
    let π := categoricalWeight (q θ).val
    let π₀ := categoricalWeight (q θ₀).val
    mechanismRisk (dpPartitionInfluenceNormalized s id measurable_id J n κ ε δ σ)
        (iidLaw (categoricalLaw (q θ)) n) (quadraticLoss W a) =
      ENNReal.ofReal (dpLambda n ε δ / (1 + dpLambda n ε δ) *
          Matrix.trace (operatorMatrix m W * (T *
            (Matrix.diagonal π - Matrix.vecMulVec π π) * T.transpose)) +
        (((n : ℝ) * dpCalibratedEta κ ε δ * σ)⁻¹) ^ 2 *
          (linearProfileNoise (CountChannelVector.readout T) κ).weightedSecondMoment W +
        ⟪a - σ⁻¹ • WithLp.toLp 2 (T *ᵥ (π - π₀)),
          W (a - σ⁻¹ • WithLp.toLp 2 (T *ᵥ (π - π₀)))⟫) := by
  let s := (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score
  have hr := dpPartitionInfluenceNormalized_budget_risk s id measurable_id J
    (categorical_identity_mass_ne_zero (q θ₀)) (categoricalLaw (q θ)) n
    hκ hκ1 hε hδ hscale W hW a
  dsimp only at hr ⊢
  change mechanismRisk _ _ _ = _ at hr
  have hπ₀ : (fun b => (Measure.count.withDensity fun x =>
      (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).density
        (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).center x).real (id ⁻¹' {b})) =
      categoricalWeight (q θ₀).val := categorical_identity_mass (q θ₀)
  have hπθ (b : Option (Fin d)) : (categoricalLaw (q θ)).real (id ⁻¹' {b}) =
      categoricalWeight (q θ).val b := congrFun (categorical_identity_mass (q θ)) b
  simpa only [s, hπ₀, hπθ, categorical_identity_mass, dpPartitionInfluenceNoise,
    categoricalCentralSubmodelDQM_partition_readout, Matrix.diagonal] using hr

/-- The specified T_* estimator attains the Fisher upper bound on every fixed
bounded local window. The actual DQM, covariance and bias are derived from the
center derivative; no neighborhood C¹ or externally supplied risk is used. -/
theorem finiteAlphabet_sampling_estimator_uniform_normalizedRisk
    {p d m : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀) (hB : Function.Injective B)
    {U : Set (E p)} (hU : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (ψ : E p → E m) (J : Matrix (Fin m) (Fin p) ℝ)
    (hψ : HasFDerivAt ψ J.toEuclideanLin.toContinuousLinearMap θ₀)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    {H : Set (E p)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    let s := (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score
    let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
    let V := Matrix.trace (operatorMatrix m W * J *
      (finiteProbabilityInformation (categoricalWeight (q θ₀).val)
        (categoricalBaselineMatrix d * rectangularOperatorMatrix B))⁻¹ * J.transpose)
    ∀ e > 0, ∀ᶠ n in atTop, ∀ h ∈ H,
      θ₀ + σ n • h ∈ U ∧
      ENNReal.ofReal ((σ n)⁻¹ ^ 2) *
        mechanismRisk (dpPartitionInfluenceEstimator s id measurable_id J n κ (ε n) (δ n)
          (σ n) (ψ θ₀))
          (iidLaw (categoricalLaw (q (θ₀ + σ n • h))) n)
          (quadraticLoss W (ψ (θ₀ + σ n • h))) ≤ ENNReal.ofReal (V + e) := by
  let M := categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq
  have hI : (finitePartitionInformationMatrix M.score id).PosDef := by
    rw [categoricalCentralSubmodelDQM_partition_information,
      ← categoricalCentralSubmodelDQM_fisher q hU θ₀ hθ₀ B hq]
    exact (operatorMatrix_posDef_iff _).mpr
      (categoricalCentralSubmodelDQM_fisher_posDef q hU θ₀ hθ₀ B hq hB)
  intro s σ V e he
  have hr := M.toCentralL1.dpPartitionInfluenceEstimator_uniform_normalizedRisk M.score rfl
    id measurable_id J (categorical_identity_mass_ne_zero (q θ₀)) hI ψ hψ W hW ε δ
    hκ hκ1 hε hδ hγ0 hτ hshare hlam hH e he
  filter_upwards [hr] with n hn
  intro h hh
  have hb := hn h hh
  obtain ⟨hmem, hb⟩ := hb
  rw [M.toCentralL1.modelProbability_coe_of_mem hmem] at hb
  refine ⟨hmem, ?_⟩
  erw [categoricalCentralSubmodelDQM_partition_information q hU θ₀ hθ₀ B hq] at hb
  have hlaw (t : U) : M.toCentralL1.modelLaw t = categoricalLaw (q t.val) := rfl
  have hc : M.toCentralL1.center = θ₀ := rfl
  simp only [hlaw, hc] at hb
  simp only [M, s, σ, V, Matrix.mul_assoc] at hb ⊢
  convert hb using 1
  congr 2
end FormalDP
