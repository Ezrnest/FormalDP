import FormalDP.Papers.PreciseEfficiency.LowerBounds.ApproximateDP
import FormalDP.Statistics.DensityModels.CentralL1
import FormalDP.Papers.PreciseEfficiency.Setup.DPScales

/-!
# Impossibility for bounded nγ under central approximate DP

The fixed-pair argument in DP Supplement S2.1 needs only central L¹
regularity and a nonzero target derivative. The same pair controls both
quadratic minimax risk and testing error, so the probability-consistency
claim is proved separately from the mean-square risk bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP

/-- The additive coordinatewise TV contraction in the strong-privacy proof,
with the original n-record sample size and τ = nγ. -/
theorem probabilityTV_iidOutputLaw_le_dpTau_mul
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    probabilityTV (iidOutputLaw M P) (iidOutputLaw M Q) ≤
      ENNReal.ofReal (dpTau n ε δ) * probabilityTV P Q := by
  have h := probabilityTV_mixedIID_telescope_le P Q M hM hε hδ
  simpa [mixedIIDLaw, iidOutputLaw, iidLaw, dpTau, dpGamma, ENNReal.ofReal_mul,
    Nat.cast_nonneg] using h

/-- A fixed alternative with a different target remains indistinguishable
from the center for every sample size and every original-budget DP estimator. -/
theorem CentralL1DensityModel.exists_fixed_pair_private_outputTV_le_half
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J M₀.center) (hJ : J ≠ 0)
    (V : Set (E p)) (hV : V ∈ 𝓝 M₀.center)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (C : ℝ) (hC : 0 < C) (hscale : ∀ n, dpTau n (ε n) (δ n) ≤ C) :
    ∃ θ : U, θ.val ∈ V ∧ ψ θ.val ≠ ψ M₀.center ∧
      ∀ n (M : EstimatorKernel X n d), IsApproxDP M (ε n) (δ n) →
        probabilityTV (iidOutputLaw M M₀.centerLaw) (iidOutputLaw M (M₀.modelLaw θ)) ≤
          (1 / 2 : ℝ≥0∞) := by
  obtain ⟨θ, hθ, hne, htv⟩ :=
    M₀.exists_nearby_target_separated_pair ψ J hψ hJ V hV
    (2 * C)⁻¹ (by positivity)
  refine ⟨θ, hθ, hne, ?_⟩
  intro n M hM
  have heq : C * (2 * C)⁻¹ = (1 / 2 : ℝ) := by
    field_simp
  calc
    probabilityTV (iidOutputLaw M M₀.centerLaw) (iidOutputLaw M (M₀.modelLaw θ)) ≤
        ENNReal.ofReal (dpTau n (ε n) (δ n)) *
          probabilityTV M₀.centerLaw (M₀.modelLaw θ) :=
      probabilityTV_iidOutputLaw_le_dpTau_mul _ _ M hM (hε n) (hδ n)
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * C)⁻¹ :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (hscale n))
        (by simpa only [probabilityTV_symm] using htv)
    _ = 1 / 2 := by
      rw [← ENNReal.ofReal_mul hC.le, heq,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num

/-- A positive lower bound uniform in sample size on every fixed neighborhood.
The original nonlinear target and positive-definite weighted loss are retained. -/
theorem CentralL1DensityModel.bounded_privacy_scale_minimax_lower
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J M₀.center) (hJ : J ≠ 0)
    (V : Set (E p)) (hV : V ∈ 𝓝 M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hscale : ∃ C : ℝ, ∀ n, dpTau n (ε n) (δ n) ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, ENNReal.ofReal c ≤
      approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val)
        n (ε n) (δ n) W {θ : U | θ.val ∈ V} := by
  obtain ⟨B, hB⟩ := hscale
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨θ, hθ, hne, htv⟩ :=
    M₀.exists_fixed_pair_private_outputTV_le_half ψ J hψ hJ V hV ε δ hε hδ C hC
    (fun n => (hB n).trans (le_max_left _ _))
  let a : U := ⟨M₀.center, M₀.center_mem⟩
  have hPSD : PositiveSemidefinite W := by
    refine ⟨hW.1, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (hW.2 x hx).le
  let q : ℝ := ⟪ψ M₀.center - ψ θ.val, W (ψ M₀.center - ψ θ.val)⟫
  have hq : 0 < q := hW.2 _ (sub_ne_zero.mpr hne.symm)
  refine ⟨q / 16, by positivity, ?_⟩
  intro n
  have hh := approxDPMinimaxRisk_ge_pair_of_probabilityTV_le
    M₀.modelLaw (fun θ : U => ψ θ.val) W hPSD n (ε n) (δ n) a θ
    {θ : U | θ.val ∈ V} (show a.val ∈ V from mem_of_mem_nhds hV) hθ (1 / 2)
    (fun K hK => htv n K hK)
  convert hh using 1
  change ENNReal.ofReal (q / 16) = ENNReal.ofReal (q / 8) * (1 - (1 / 2 : ℝ≥0∞))
  norm_num
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ q / 8)]
  congr 1
  ring

private theorem separated_error_probabilities_lower
    {d : ℕ} (P Q : Measure (E d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a b : E d) (r : ℝ) (hsep : 2 * r ≤ dist a b)
    (hTV : probabilityTV P Q ≤ (1 / 2 : ℝ≥0∞)) :
    (1 / 2 : ℝ≥0∞) ≤ P {z | r ≤ dist z a} + Q {z | r ≤ dist z b} := by
  let G := {z : E d | dist z a < r}
  have hG : MeasurableSet G := by
    exact measurableSet_lt (by fun_prop) measurable_const
  have hh := testingLowerBound_of_probabilityTV_le P Q (1 / 2) G hG hTV
  have hp : Gᶜ = {z | r ≤ dist z a} := by ext z; simp [G]
  have hq : G ⊆ {z | r ≤ dist z b} := by
    intro z hz
    have ht := dist_triangle a z b
    rw [dist_comm a z] at ht
    change dist z a < r at hz
    change r ≤ dist z b
    linarith
  rw [hp] at hh
  have hh' := hh.trans (add_le_add (measure_mono hq) le_rfl)
  norm_num at hh'
  simpa only [add_comm, one_div] using hh'

/-- No private estimator sequence can be consistent in probability at every
parameter of a fixed neighborhood when nγ is bounded. The displayed tail
condition is convergence in probability under the varying iid experiments. -/
theorem CentralL1DensityModel.not_consistent_on_neighborhood_of_bounded_privacy_scale
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J M₀.center) (hJ : J ≠ 0)
    (V : Set (E p)) (hV : V ∈ 𝓝 M₀.center)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hscale : ∃ C : ℝ, ∀ n, dpTau n (ε n) (δ n) ≤ C)
    (M : ∀ n, EstimatorKernel X n d) (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n)) :
    ¬ ∀ θ : U, θ.val ∈ V → ∀ r : ℝ, 0 < r →
      Tendsto (fun n => iidOutputLaw (M n) (M₀.modelLaw θ)
        {z | r ≤ dist z (ψ θ.val)}) atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨B, hB⟩ := hscale
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨θ, hθ, hne, htv⟩ :=
    M₀.exists_fixed_pair_private_outputTV_le_half ψ J hψ hJ V hV ε δ hε hδ C hC
    (fun n => (hB n).trans (le_max_left _ _))
  intro hcons
  let a : U := ⟨M₀.center, M₀.center_mem⟩
  let r := dist (ψ M₀.center) (ψ θ.val) / 2
  have hr : 0 < r := div_pos (dist_pos.mpr hne.symm) (by norm_num)
  have ha := hcons a (show a.val ∈ V from mem_of_mem_nhds hV) r hr
  have hb := hcons θ hθ r hr
  have hh : ∀ n, (1 / 2 : ℝ≥0∞) ≤
      iidOutputLaw (M n) (M₀.modelLaw a) {z | r ≤ dist z (ψ a.val)} +
      iidOutputLaw (M n) (M₀.modelLaw θ) {z | r ≤ dist z (ψ θ.val)} := by
    intro n
    exact separated_error_probabilities_lower _ _ (ψ M₀.center) (ψ θ.val) r (by dsimp [r]; linarith)
      (htv n (M n) (hM n))
  have hlim : Tendsto (fun n =>
      iidOutputLaw (M n) (M₀.modelLaw a) {z | r ≤ dist z (ψ a.val)} +
      iidOutputLaw (M n) (M₀.modelLaw θ) {z | r ≤ dist z (ψ θ.val)})
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [add_zero] using ha.add hb
  have hbad : (1 / 2 : ℝ≥0∞) ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hh)
  norm_num at hbad

/-- Manuscript `prop:bounded-privacy-scale-inconsistency`: the fixed-neighborhood
minimax liminf is strictly positive, and no original-budget DP sequence is
pointwise consistent in probability throughout that neighborhood. -/
theorem CentralL1DensityModel.bounded_privacy_scale_inconsistency
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J M₀.center) (hJ : J ≠ 0)
    (V : Set (E p)) (hV : V ∈ 𝓝 M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hscale : ∃ C : ℝ, ∀ n, dpTau n (ε n) (δ n) ≤ C) :
    (0 < liminf (fun n =>
      approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val)
        n (ε n) (δ n) W {θ : U | θ.val ∈ V}) atTop) ∧
    ∀ (M : ∀ n, EstimatorKernel X n d),
      (∀ n, IsApproxDP (M n) (ε n) (δ n)) →
      ¬ ∀ θ : U, θ.val ∈ V → ∀ r : ℝ, 0 < r →
        Tendsto (fun n => iidOutputLaw (M n) (M₀.modelLaw θ)
          {z | r ≤ dist z (ψ θ.val)}) atTop (𝓝 (0 : ℝ≥0∞)) := by
  constructor
  · obtain ⟨c, hc, hbound⟩ :=
      M₀.bounded_privacy_scale_minimax_lower ψ J hψ hJ V hV W hW ε δ hε hδ hscale
    exact (ENNReal.ofReal_pos.mpr hc).trans_le
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hbound))
  · exact fun M hM => M₀.not_consistent_on_neighborhood_of_bounded_privacy_scale
      ψ J hψ hJ V hV ε δ hε hδ hscale M hM

end FormalDP
