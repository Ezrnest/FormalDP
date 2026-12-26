import FormalDP.Privacy.ZCDP
import FormalDP.Statistics.Decision.Risk
import FormalDP.LinearAlgebra.Factorization
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease
import FormalDP.Probability.IID
import FormalDP.Privacy.Composition
import FormalDP.Privacy.ApproximateDPComposition
import Mathlib.Topology.Order.LiminfLimsup

/-!
# PrivateStatistics / Risk / Minimax

Clipping and reparametrization preserve bounds on private minimax risk.
-/

section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] {n p : ℕ}
/-- A private mechanism with a measurable estimator is representable by a private estimator
kernel with the same output laws and every nonnegative measurable risk. -/
theorem exists_private_estimatorKernel_representation (M : Mechanism X Z n) {ρ : ℝ}
    (h : IsZCDP M ρ) (a : Z → E p) (ha : Measurable a) :
    ∃ K : EstimatorKernel X n p, IsZCDP K ρ ∧
      (∀ S, K.kernel S = (M.kernel S).map a) ∧
      ∀ (P : Measure (Dataset X n)) (loss : E p → ℝ≥0∞), Measurable loss →
        mechanismRisk K P loss = mechanismRisk M P (loss ∘ a) := by
  exact ⟨M.postprocess a ha, h.postprocess M a ha, M.postprocess_apply a ha,
    fun P loss hloss => mechanismRisk_postprocess M a ha P loss hloss⟩
end FormalDP
end

end

section

/-! Weighted radial clipping for the sampling local lower bound. The loss weight
may be singular; clipping in an unrelated Euclidean norm is not assumed to
preserve the weighted loss. -/
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal
namespace FormalDP
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ℕ}

/-- Keep an in-radius point; otherwise scale its radius down to r. -/
def radialClipFactor (r a : ℝ) : ℝ := if a ≤ r then 1 else r / a

theorem radialClipFactor_nonneg {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    0 ≤ radialClipFactor r a := by
  unfold radialClipFactor
  split_ifs <;> positivity

theorem radialClipFactor_le_one {r a : ℝ} (hr : 0 ≤ r) (_ha : 0 ≤ a) :
    radialClipFactor r a ≤ 1 := by
  unfold radialClipFactor
  split_ifs with h
  · exact le_rfl
  · exact (div_le_one (by linarith : 0 < a)).mpr (le_of_not_ge h)

/-- Radial clipping always lands inside the radius, including r=0 and a=0. -/
theorem radialClipFactor_mul_le {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    radialClipFactor r a * a ≤ r := by
  unfold radialClipFactor
  split_ifs with h
  · simpa using h
  · rw [div_mul_cancel₀ _ (by intro hz; subst a; exact h hr)]

/-- Hilbert-space radial clipping does not increase distance to any point in
the target ball. This is the geometric step used after a PSD Gram factorization. -/
theorem radialClip_norm_sub_le (r : ℝ) (hr : 0 ≤ r) (x y : H) (hy : ‖y‖ ≤ r) :
    ‖radialClipFactor r ‖x‖ • x - y‖ ≤ ‖x - y‖ := by
  by_cases hx : ‖x‖ ≤ r
  · simp [radialClipFactor, hx]
  have hxp : 0 < ‖x‖ := by linarith [norm_nonneg x]
  have hc : 0 ≤ r / ‖x‖ := div_nonneg hr hxp.le
  have hc1 : r / ‖x‖ ≤ 1 := (div_le_one hxp).mpr (le_of_not_ge hx)
  have hn : ‖(r / ‖x‖) • x‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, div_mul_cancel₀ _ hxp.ne']
  have hi : ⟪x, y⟫ ≤ ‖x‖ * r :=
    (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x))
  have hm := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hc1)
  have he := congrArg (fun z : ℝ => z * r) (div_mul_cancel₀ r hxp.ne')
  rw [radialClipFactor, ite_eq_right hx]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_sub_sq_real, hn, real_inner_smul_left]
  nlinarith [sq_nonneg (‖x‖ - r)]

/-- The weighted seminorm associated with a PSD loss operator. -/
def weightedNorm (W : E p →L[ℝ] E p) (v : E p) : ℝ := Real.sqrt ⟪v, W v⟫

theorem weightedNorm_nonneg (W : E p →L[ℝ] E p) (v : E p) : 0 ≤ weightedNorm W v :=
  Real.sqrt_nonneg _

theorem weightedNorm_continuous (W : E p →L[ℝ] E p) : Continuous (weightedNorm W) := by
  unfold weightedNorm
  fun_prop

/-- A Gram factor realizes the weighted seminorm as an ordinary Hilbert norm. -/
theorem weightedNorm_gram (Q : E p →L[ℝ] E p) (v : E p) :
    weightedNorm (gram Q) v = ‖Q v‖ := by
  rw [weightedNorm, gram_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- A Euclidean local ball is contained in a controlled loss-weighted ball. -/
theorem weightedNorm_le_opNorm (W : E p →L[ℝ] E p) (v : E p) :
    weightedNorm W v ≤ Real.sqrt ‖W‖ * ‖v‖ := by
  have h : ⟪v, W v⟫ ≤ ‖W‖ * ‖v‖ ^ 2 := by
    have hi := (real_inner_le_norm v (W v)).trans
      (mul_le_mul_of_nonneg_left (W.le_opNorm v) (norm_nonneg v))
    nlinarith
  have hs := Real.sqrt_le_sqrt h
  simpa only [weightedNorm, Real.sqrt_mul (norm_nonneg W), Real.sqrt_sq (norm_nonneg v)] using hs

/-- **Weighted Cauchy–Schwarz** for the PSD seminorm: `|⟪x, W y⟫| ≤ ‖x‖_W ‖y‖_W`.
*New general fact*: this file previously carried only `weightedNorm_nonneg`,
`weightedNorm_continuous`, `weightedNorm_gram`, `weightedNorm_le_opNorm` and
`weightedNorm_le_rootNClipRadius`; the bilinear-form Cauchy–Schwarz was missing.
Proved through the Gram factor of `W`, so it holds for singular `W`.  Consumed by
`Papers.PreciseEfficiency.LowerBounds.DP.FixedPartitionRiskTransfer` (the
fixed-target bridge `fixedPartition_quadratic_difference`). -/
theorem weightedNorm_cauchySchwarz (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (x y : E p) : |⟪x, W y⟫| ≤ weightedNorm W x * weightedNorm W y := by
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
  simp only [weightedNorm_gram, gram_inner]
  exact abs_real_inner_le_norm (Q x) (Q y)

/-- **Weighted triangle inequality** for the PSD seminorm.  *New general fact*
(see `weightedNorm_cauchySchwarz`); consumed by
`Papers.PreciseEfficiency.LowerBounds.DP.FixedPartitionRiskTransfer`. -/
theorem weightedNorm_triangle (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (x y : E p) :
    weightedNorm W (x + y) ≤ weightedNorm W x + weightedNorm W y := by
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
  simp only [weightedNorm_gram, map_add]
  exact norm_add_le (Q x) (Q y)

/-- The PSD seminorm is even.  *New general fact* (see
`weightedNorm_cauchySchwarz`); consumed by
`Papers.PreciseEfficiency.LowerBounds.DP.FixedPartitionRiskTransfer`. -/
theorem weightedNorm_even (W : E p →L[ℝ] E p) (v : E p) :
    weightedNorm W (-v) = weightedNorm W v := by
  unfold weightedNorm
  rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- The clipping map is defined directly from W; no inverse of W is used. -/
def weightedRadialClip (W : E p →L[ℝ] E p) (θ₀ : E p) (r : ℝ) (z : E p) : E p :=
  θ₀ + radialClipFactor r (weightedNorm W (z - θ₀)) • (z - θ₀)

theorem weightedRadialClip_measurable (W : E p →L[ℝ] E p) (θ₀ : E p) (r : ℝ) :
    Measurable (weightedRadialClip W θ₀ r) := by
  have hq : Measurable (fun z : E p => weightedNorm W (z - θ₀)) :=
    (weightedNorm_continuous W).measurable.comp (measurable_id.sub measurable_const)
  unfold weightedRadialClip radialClipFactor
  exact measurable_const.add ((Measurable.ite (measurableSet_le hq measurable_const)
    measurable_const (measurable_const.div hq)).smul (measurable_id.sub measurable_const))

/-- Loss-weighted radius of the clipped output is at most r even for singular W. -/
theorem weightedRadialClip_radius (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (θ₀ : E p) (r : ℝ) (hr : 0 ≤ r) (z : E p) :
    weightedNorm W (weightedRadialClip W θ₀ r z - θ₀) ≤ r := by
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
  simp only [weightedRadialClip, add_sub_cancel_left, weightedNorm_gram, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (radialClipFactor_nonneg hr (norm_nonneg _))]
  exact radialClipFactor_mul_le hr (norm_nonneg _)

/-- Clipping preserves or decreases every local PSD quadratic loss. -/
theorem quadraticLoss_weightedRadialClip_le (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (θ₀ : E p) (r : ℝ) (hr : 0 ≤ r) (θ : E p) (hθ : weightedNorm W (θ - θ₀) ≤ r)
    (z : E p) : quadraticLoss W θ (weightedRadialClip W θ₀ r z) ≤ quadraticLoss W θ z := by
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
  have he : weightedRadialClip (gram Q) θ₀ r z - θ =
      radialClipFactor r (weightedNorm (gram Q) (z - θ₀)) • (z - θ₀) - (θ - θ₀) := by
    unfold weightedRadialClip
    abel
  simp only [weightedNorm_gram] at hθ
  apply ENNReal.ofReal_le_ofReal
  change ⟪_, gram Q _⟫ ≤ ⟪_, gram Q _⟫
  rw [gram_inner, gram_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    he, map_sub, map_smul, weightedNorm_gram]
  have h := radialClip_norm_sub_le r hr (Q (z - θ₀)) (Q (θ - θ₀)) hθ
  have hid : Q (z - θ₀) - Q (θ - θ₀) = Q (z - θ) := by rw [← map_sub]; congr 1; abel
  rw [hid] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h

/-- On the same local ball, the clipped quadratic loss is globally bounded by 4r². -/
theorem quadraticLoss_weightedRadialClip_bound (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (θ₀ : E p) (r : ℝ) (hr : 0 ≤ r) (θ : E p) (hθ : weightedNorm W (θ - θ₀) ≤ r)
    (z : E p) : quadraticLoss W θ (weightedRadialClip W θ₀ r z) ≤ ENNReal.ofReal (4 * r^2) := by
  have hc := weightedRadialClip_radius W hW θ₀ r hr z
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
  simp only [weightedNorm_gram] at hθ hc
  apply ENNReal.ofReal_le_ofReal
  change ⟪_, gram Q _⟫ ≤ _
  rw [gram_inner, real_inner_self_eq_norm_sq]
  have he : Q (weightedRadialClip (gram Q) θ₀ r z - θ) =
      Q (weightedRadialClip (gram Q) θ₀ r z - θ₀) - Q (θ - θ₀) := by rw [← map_sub]; congr 1; abel
  rw [he]
  have hn := norm_sub_le (Q (weightedRadialClip (gram Q) θ₀ r z - θ₀)) (Q (θ - θ₀))
  nlinarith [norm_nonneg (Q (weightedRadialClip (gram Q) θ₀ r z - θ₀) - Q (θ - θ₀))]

/-- Root-n clipping radius for a Euclidean local ball of radius R / sqrt n. -/
def rootNClipRadius (W : E p →L[ℝ] E p) (R : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ‖W‖ * R / Real.sqrt (n : ℝ)

theorem rootNClipRadius_nonneg (W : E p →L[ℝ] E p) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ rootNClipRadius W R n := by unfold rootNClipRadius; positivity

theorem weightedNorm_le_rootNClipRadius (W : E p →L[ℝ] E p) {R : ℝ} {n : ℕ}
    (θ₀ θ : E p) (hθ : ‖θ - θ₀‖ ≤ R / Real.sqrt (n : ℝ)) :
    weightedNorm W (θ - θ₀) ≤ rootNClipRadius W R n := by
  exact (weightedNorm_le_opNorm W _).trans (by
    simpa only [rootNClipRadius, mul_div_assoc] using
      mul_le_mul_of_nonneg_left hθ (Real.sqrt_nonneg ‖W‖))

/-- The normalized clipped loss has a bound independent of sample size and output. -/
theorem rootN_quadraticLoss_clip_bound (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (θ₀ : E p) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (θ : E p)
    (hθ : ‖θ - θ₀‖ ≤ R / Real.sqrt (n : ℝ)) (z : E p) :
    ENNReal.ofReal (n : ℝ) * quadraticLoss W θ
      (weightedRadialClip W θ₀ (rootNClipRadius W R n) z) ≤
      ENNReal.ofReal (4 * ‖W‖ * R^2) := by
  have hb := mul_le_mul_right (quadraticLoss_weightedRadialClip_bound W hW θ₀ _
    (rootNClipRadius_nonneg W hR n) θ (weightedNorm_le_rootNClipRadius W θ₀ θ hθ) z)
    (ENNReal.ofReal (n : ℝ))
  refine hb.trans ?_
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hn : n = 0
  · subst n; simp; positivity
  have he : (n : ℝ) * (4 * rootNClipRadius W R n ^ 2) = 4 * ‖W‖ * R ^ 2 := by
    unfold rootNClipRadius
    rw [div_pow, mul_pow, Real.sq_sqrt (norm_nonneg W), Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
  exact he.le

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- A genuine globally defined estimator kernel, with the same data domain. -/
def weightedClipMechanism (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p)
    (θ₀ : E p) (r : ℝ) : EstimatorKernel X n p :=
  K.postprocess (weightedRadialClip W θ₀ r) (weightedRadialClip_measurable W θ₀ r)

theorem weightedClipMechanism_private (K : EstimatorKernel X n p) {ρ : ℝ} (hK : IsZCDP K ρ)
    (W : E p →L[ℝ] E p) (θ₀ : E p) (r : ℝ) :
    IsZCDP (weightedClipMechanism K W θ₀ r) ρ :=
  hK.postprocess K _ (weightedRadialClip_measurable W θ₀ r)

/-- Risk reduction holds for any sampling law, with no finite-risk assumption. -/
theorem quadraticRisk_weightedClipMechanism_le (K : EstimatorKernel X n p)
    (P : Measure (Dataset X n)) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (θ₀ : E p) (r : ℝ) (hr : 0 ≤ r) (θ : E p) (hθ : weightedNorm W (θ - θ₀) ≤ r) :
    quadraticRisk (weightedClipMechanism K W θ₀ r) P W θ ≤ quadraticRisk K P W θ := by
  rw [weightedClipMechanism, quadraticRisk_postprocess]
  apply lintegral_mono
  intro S
  exact lintegral_mono (quadraticLoss_weightedRadialClip_le W hW θ₀ r hr θ hθ)

/-- Bounded composite loss is exactly the normalized quadratic risk of the
actual clipped mechanism, not a replacement decision problem. -/
theorem mechanismRisk_scaled_clip (K : EstimatorKernel X n p)
    (P : Measure (Dataset X n)) (W : E p →L[ℝ] E p) (θ₀ : E p) (r : ℝ) (θ : E p)
    (c : ℝ≥0∞) :
    mechanismRisk K P (fun z => c * quadraticLoss W θ (weightedRadialClip W θ₀ r z)) =
      c * quadraticRisk (weightedClipMechanism K W θ₀ r) P W θ := by
  rw [weightedClipMechanism, quadraticRisk_postprocess]
  exact mechanismRisk_const_mul K P (fun z => quadraticLoss W θ (weightedRadialClip W θ₀ r z))
    ((measurable_quadraticLoss W θ).comp (weightedRadialClip_measurable W θ₀ r)) c

end FormalDP
end

end

section

/-! The finite-sample infimum-supremum risk in `eq:private-minimax` and the unified
local theorem. No limit or sharp efficiency bound is claimed here. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X Θ : Type*} [MeasurableSpace X] {n p : ℕ}

/-- The estimator is chosen before the true parameter ranges over the local set. -/
def worstCaseQuadraticRisk (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) (T : Set Θ) : ℝ≥0∞ :=
  ⨆ θ : T, iidQuadraticRisk P target K W θ.val

/-- All globally private estimator kernels, with no dependence on the true parameter.
The restriction T applies only to risk, not to the privacy condition. -/
def privateMinimaxRisk (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) : ℝ≥0∞ :=
  ⨅ K : {K : EstimatorKernel X n p // IsZCDP K ρ},
    worstCaseQuadraticRisk P target K.val W T

/-- Only the observation laws on the risk set affect minimax risk; privacy remains global. -/
theorem privateMinimaxRisk_congr_law {P Q : Θ → Measure X} (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) (h : Set.EqOn P Q T) :
    privateMinimaxRisk P target n ρ W T = privateMinimaxRisk Q target n ρ W T := by
  unfold privateMinimaxRisk worstCaseQuadraticRisk
  apply iInf_congr
  intro K
  apply iSup_congr
  intro θ
  unfold iidQuadraticRisk
  rw [h θ.property]

theorem le_worstCaseQuadraticRisk (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) (T : Set Θ)
    (θ : Θ) (hθ : θ ∈ T) :
    iidQuadraticRisk P target K W θ ≤ worstCaseQuadraticRisk P target K W T :=
  le_iSup (fun θ : T => iidQuadraticRisk P target K W θ.val) ⟨θ, hθ⟩

theorem privateMinimaxRisk_le (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) {ρ : ℝ} (hK : IsZCDP K ρ)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    privateMinimaxRisk P target n ρ W T ≤ worstCaseQuadraticRisk P target K W T :=
  iInf_le (fun K : {K : EstimatorKernel X n p // IsZCDP K ρ} =>
    worstCaseQuadraticRisk P target K.val W T) ⟨K, hK⟩

/-- The lower-bound quantifier must cover every private kernel before taking an infimum. -/
theorem le_privateMinimaxRisk_iff (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) (c : ℝ≥0∞) :
    c ≤ privateMinimaxRisk P target n ρ W T ↔
      ∀ K : EstimatorKernel X n p, IsZCDP K ρ → c ≤ worstCaseQuadraticRisk P target K W T := by
  simp only [privateMinimaxRisk, le_iInf_iff, Subtype.forall]

theorem worstCaseQuadraticRisk_mono_set (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) {S T : Set Θ} (hST : S ⊆ T) :
    worstCaseQuadraticRisk P target K W S ≤ worstCaseQuadraticRisk P target K W T := by
  apply iSup_le
  intro θ
  exact le_worstCaseQuadraticRisk P target K W T θ.val (hST θ.property)

theorem privateMinimaxRisk_mono_set (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (W : E p →L[ℝ] E p) {S T : Set Θ} (hST : S ⊆ T) :
    privateMinimaxRisk P target n ρ W S ≤ privateMinimaxRisk P target n ρ W T := by
  apply iInf_mono
  intro K
  exact worstCaseQuadraticRisk_mono_set P target K.val W hST

/-- A larger budget enlarges the feasible mechanism class and cannot increase minimax risk. -/
theorem privateMinimaxRisk_antitone_budget (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) {ρ σ : ℝ} (hρσ : ρ ≤ σ) (W : E p →L[ℝ] E p) (T : Set Θ) :
    privateMinimaxRisk P target n σ W T ≤ privateMinimaxRisk P target n ρ W T := by
  apply le_iInf
  intro K
  exact privateMinimaxRisk_le P target K.val (isZCDP_mono K.val K.property hρσ) W T

/-- Constant estimators ensure the feasible set is nonempty at every nonnegative budget. -/
theorem isZCDP_constant_estimator (n : ℕ) (z : E p) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsZCDP (Mechanism.deterministic (fun _ : Dataset X n => z) measurable_const) ρ := by
  intro S T hST a
  rw [Mechanism.deterministic_apply, Mechanism.deterministic_apply, renyiDivergence_self]
  exact EReal.coe_nonneg.mpr (mul_nonneg (zero_le_one.trans a.property.le) hρ)

theorem privateMinimaxRisk_zero_weight (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (T : Set Θ) :
    privateMinimaxRisk P target n ρ 0 T = 0 := by
  apply le_antisymm _ bot_le
  calc
    _ ≤ worstCaseQuadraticRisk P target
        (Mechanism.deterministic (fun _ : Dataset X n => (0 : E p)) measurable_const) 0 T :=
      privateMinimaxRisk_le P target _ (isZCDP_constant_estimator n 0 ρ hρ) 0 T
    _ = 0 := by simp [worstCaseQuadraticRisk, iidQuadraticRisk, quadraticRisk_zero_weight]
/-- A strict bound on the infimum yields a strictly better feasible candidate;
this does not assert that an exact minimizer exists. -/
theorem privateMinimaxRisk_lt_iff (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) (c : ℝ≥0∞) :
    privateMinimaxRisk P target n ρ W T < c ↔
      ∃ K : EstimatorKernel X n p, IsZCDP K ρ ∧ worstCaseQuadraticRisk P target K W T < c := by
  simp only [privateMinimaxRisk, iInf_lt_iff, Subtype.exists, exists_prop]

theorem privateMinimaxRisk_empty (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (W : E p →L[ℝ] E p) :
    privateMinimaxRisk P target n ρ W ∅ = 0 := by
  apply le_antisymm _ bot_le
  calc
    _ ≤ worstCaseQuadraticRisk P target
        (Mechanism.deterministic (fun _ : Dataset X n => (0 : E p)) measurable_const) W ∅ :=
      privateMinimaxRisk_le P target _ (isZCDP_constant_estimator n 0 ρ hρ) W ∅
    _ = 0 := by simp [worstCaseQuadraticRisk]

theorem privateMinimaxRisk_mono_weight (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) {W V : E p →L[ℝ] E p} (hWV : LoewnerLE W V) (T : Set Θ) :
    privateMinimaxRisk P target n ρ W T ≤ privateMinimaxRisk P target n ρ V T := by
  apply iInf_mono
  intro K
  apply iSup_mono
  intro θ
  exact quadraticRisk_mono K.val _ hWV (target θ.val)
/-- Restricting the parameter representation to a domain containing the entire
risk window preserves the actual supremum. -/
theorem worstCaseQuadraticRisk_subtype (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) {U T : Set Θ} (hT : T ⊆ U) :
    worstCaseQuadraticRisk (fun t : U => P t.val) (fun t : U => target t.val)
      K W {t : U | t.val ∈ T} = worstCaseQuadraticRisk P target K W T := by
  apply le_antisymm
  · apply iSup_le
    intro t
    exact le_worstCaseQuadraticRisk P target K W T t.val.val t.property
  · apply iSup_le
    intro t
    exact le_worstCaseQuadraticRisk (fun t : U => P t.val) (fun t : U => target t.val)
      K W {t : U | t.val ∈ T} ⟨t.val, hT t.property⟩ t.property

/-- The private estimator class is unchanged by restricting only the risk parameters. -/
theorem privateMinimaxRisk_subtype (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (W : E p →L[ℝ] E p) {U T : Set Θ} (hT : T ⊆ U) :
    privateMinimaxRisk (fun t : U => P t.val) (fun t : U => target t.val)
      n ρ W {t : U | t.val ∈ T} = privateMinimaxRisk P target n ρ W T := by
  unfold privateMinimaxRisk
  congr 1
  funext K
  exact worstCaseQuadraticRisk_subtype P target K.val W hT
end FormalDP
end

end

section

/-! Exact record embeddings and measurable estimator transformations transport
lower bounds between actual experiments, retaining extended risks. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X Y Θ Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n p d : ℕ}

/-- Pointwise loss domination survives record embedding and output processing. -/
theorem quadraticRisk_mapRecords_postprocess_le
    (K : EstimatorKernel X n p) (Q : Measure Y) [IsProbabilityMeasure Q]
    (f : Y → X) (hf : Measurable f) (F : E p → E d) (hF : Measurable F)
    (W : E d →L[ℝ] E d) (V : E p →L[ℝ] E p) (θ : E d) (η : E p) (c : ℝ≥0∞)
    (hloss : ∀ z, c * quadraticLoss W θ (F z) ≤ quadraticLoss V η z) :
    c * quadraticRisk ((K.mapRecords f hf).postprocess F hF) (iidLaw Q n) W θ ≤
      quadraticRisk K (iidLaw (Q.map f) n) V η := by
  rw [quadraticRisk_postprocess, mechanismRisk_iidOutputLaw _ _ (fun z => quadraticLoss W θ (F z))
    ((measurable_quadraticLoss W θ).comp hF)]
  rw [quadraticRisk, mechanismRisk_iidOutputLaw K (Q.map f) (quadraticLoss V η)
    (measurable_quadraticLoss V η)]
  change c * (∫⁻ z, quadraticLoss W θ (F z) ∂((K.mapRecords f hf).kernel ∘ₘ iidLaw Q n)) ≤ _
  rw [K.mapRecords_iidLaw Q f hf, ← lintegral_const_mul c (show Measurable (fun z => quadraticLoss W θ (F z)) from
      (measurable_quadraticLoss W θ).comp hF)]
  exact lintegral_mono hloss

/-- A submodel lower bound transports to the whole parameter class. The chosen
mechanism never depends on the true parameter and all privacy budgets are unchanged. -/
theorem privateMinimaxRisk_embedding_le
    (P : Θ → Measure X) (Q : Ξ → Measure Y) [∀ ξ, IsProbabilityMeasure (Q ξ)]
    (target : Θ → E p) (localTarget : Ξ → E d)
    (e : Ξ → Θ) (f : Y → X) (hf : Measurable f)
    (hlaw : ∀ ξ, (Q ξ).map f = P (e ξ))
    (F : E p → E d) (hF : Measurable F)
    (W : E d →L[ℝ] E d) (V : E p →L[ℝ] E p)
    (S : Set Ξ) (T : Set Θ) (hset : ∀ ξ ∈ S, e ξ ∈ T)
    (c : ℝ≥0∞) (hloss : ∀ ξ ∈ S, ∀ z,
      c * quadraticLoss W (localTarget ξ) (F z) ≤ quadraticLoss V (target (e ξ)) z)
    (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    c * privateMinimaxRisk Q localTarget n ρ W S ≤ privateMinimaxRisk P target n ρ V T := by
  apply le_iInf
  intro K
  let N := (K.val.mapRecords f hf).postprocess F hF
  have hN : IsZCDP N ρ := (K.val.mapRecords_isZCDP f hf hρ K.property).postprocess _ F hF
  apply (mul_le_mul_right (privateMinimaxRisk_le Q localTarget N hN W S) c).trans
  rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
  apply iSup_le
  intro ξ
  have hr := quadraticRisk_mapRecords_postprocess_le K.val (Q ξ.val) f hf F hF W V
    (localTarget ξ.val) (target (e ξ.val)) c (hloss ξ.val ξ.property)
  rw [hlaw] at hr
  exact hr.trans (le_worstCaseQuadraticRisk P target K.val V T (e ξ.val) (hset ξ.val ξ.property))

end FormalDP
end

end

section

/-! Relating the private estimator-kernel infimum to mechanisms with readout functions.
No infimum over output types is required. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X Θ Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n p : ℕ}

/-- Worst risk for a mechanism followed by one measurable, parameter-independent estimator. -/
def mechanismWorstCaseRisk (P : Θ → Measure X) (target : Θ → E p)
    (M : Mechanism X Z n) (a : Z → E p) (W : E p →L[ℝ] E p) (T : Set Θ) : ℝ≥0∞ :=
  ⨆ θ : T, mechanismRisk M (iidLaw (P θ.val) n) (fun z => quadraticLoss W (target θ.val) (a z))

theorem worstCaseQuadraticRisk_postprocess (P : Θ → Measure X) (target : Θ → E p)
    (M : Mechanism X Z n) (a : Z → E p) (ha : Measurable a)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    worstCaseQuadraticRisk P target (M.postprocess a ha) W T =
      mechanismWorstCaseRisk P target M a W T := by
  unfold worstCaseQuadraticRisk mechanismWorstCaseRisk iidQuadraticRisk
  congr 1
  funext θ
  exact quadraticRisk_postprocess M a ha _ W _

/-- Every admissible mechanism and readout bounds the estimator-kernel minimax value. -/
theorem privateMinimaxRisk_le_mechanism (P : Θ → Measure X) (target : Θ → E p)
    (M : Mechanism X Z n) {ρ : ℝ} (hM : IsZCDP M ρ) (a : Z → E p) (ha : Measurable a)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    privateMinimaxRisk P target n ρ W T ≤ mechanismWorstCaseRisk P target M a W T := by
  rw [← worstCaseQuadraticRisk_postprocess P target M a ha W T]
  exact privateMinimaxRisk_le P target _ (hM.postprocess M a ha) W T

/-- A minimax lower bound applies to every output type and measurable readout. -/
theorem mechanismWorstCaseRisk_lower_bound (P : Θ → Measure X) (target : Θ → E p)
    (W : E p →L[ℝ] E p) (T : Set Θ) {ρ : ℝ} {c : ℝ≥0∞}
    (hc : c ≤ privateMinimaxRisk P target n ρ W T) (M : Mechanism X Z n)
    (hM : IsZCDP M ρ) (a : Z → E p) (ha : Measurable a) :
    c ≤ mechanismWorstCaseRisk P target M a W T :=
  hc.trans (privateMinimaxRisk_le_mechanism P target M hM a ha W T)

/-- Identity readout recovers the reverse representation without extra privacy hypotheses. -/
theorem mechanismWorstCaseRisk_id (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) (T : Set Θ) :
    mechanismWorstCaseRisk P target K id W T = worstCaseQuadraticRisk P target K W T := rfl

/-- Optimizing over Euclidean-output mechanisms and all measurable readouts gives exactly
the estimator-kernel minimax value. Arbitrary output types are covered by the comparison above. -/
theorem privateMinimaxRisk_eq_readout_inf (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) :
    privateMinimaxRisk P target n ρ W T =
      ⨅ M : {M : EstimatorKernel X n p // IsZCDP M ρ},
        ⨅ a : {a : E p → E p // Measurable a}, mechanismWorstCaseRisk P target M.val a.val W T := by
  apply le_antisymm
  · apply le_iInf
    intro M
    apply le_iInf
    intro a
    exact privateMinimaxRisk_le_mechanism P target M.val M.property a.val a.property W T
  · apply le_iInf
    intro K
    exact (iInf_le_of_le K (iInf_le_of_le ⟨id, measurable_id⟩ le_rfl))
end FormalDP
end

end

section

/-! Actual iid expectation of an adaptively selected mechanism on an independent
second block. No conditional-independence assumption is supplied by the caller. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X Z Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

/-- Exact iid risk of adaptive disjoint blocks for an arbitrary jointly
measurable second-stage kernel. The entire pilot value, not only a countable
chart index, may enter that kernel. Independence follows from the actual iid
sample split; infinite nonnegative losses and empty blocks are retained. -/
theorem adaptiveBlockMechanism_iid_lintegral {n m : ℕ}
    (M : Mechanism X Z n) (A : Kernel (Dataset X m × Z) Y) [IsMarkovKernel A]
    (P : Measure X) [IsProbabilityMeasure P]
    (loss : Z × Y → ℝ≥0∞) (hloss : Measurable loss) :
    (∫⁻ q, loss q ∂iidOutputLaw (adaptiveBlockMechanism M A) P) =
      ∫⁻ t, (∫⁻ y, loss (t, y) ∂iidOutputLaw (mechanismAtHistory A t) P)
        ∂iidOutputLaw M P := by
  let g := fun q : Dataset X m × Z => ∫⁻ y, loss (q.2, y) ∂A q
  have hg : Measurable g := by
    have hh : Measurable (fun q : (Dataset X m × Z) × Y => loss (q.1.2, q.2)) := by fun_prop
    exact hh.lintegral_kernel_prod_right' (κ := A)
  let f := fun S₁ : Dataset X n => fun S₂ : Dataset X m => ∫⁻ t, g (S₂, t) ∂M.kernel S₁
  have hf : Measurable (Function.uncurry f) := by
    have hh : Measurable (fun q : (Dataset X n × Dataset X m) × Z => g (q.1.2, q.2)) := by fun_prop
    exact hh.lintegral_kernel_prod_right' (κ := M.kernel.comap Prod.fst measurable_fst)
  have hmean : Measurable (fun t => ∫⁻ S₂, g (S₂, t) ∂iidLaw P m) := by
    have hh : Measurable (Function.uncurry (fun t S₂ => g (S₂, t))) :=
      hg.comp measurable_swap
    exact hh.lintegral_prod_right
  calc
    _ = ∫⁻ S, f (S ∘ Fin.castAddEmb m) (S ∘ Fin.natAddEmb n) ∂iidLaw P (n + m) := by
      rw [iidOutputLaw, Measure.lintegral_bind (by fun_prop) hloss.aemeasurable]
      apply lintegral_congr
      intro S
      change (∫⁻ q, loss q ∂((M.kernel.comap Prod.fst measurable_fst) ⊗ₖ
        A.comap (fun x => (x.1.2, x.2)) (by fun_prop))
          (S ∘ Fin.castAddEmb m, S ∘ Fin.natAddEmb n)) = _
      rw [Kernel.lintegral_compProd _ _ _ hloss]
      rfl
    _ = ∫⁻ S₁, (∫⁻ S₂, f S₁ S₂ ∂iidLaw P m) ∂iidLaw P n :=
      iidLaw_split_lintegral P n m f hf
    _ = ∫⁻ S₁, (∫⁻ t, (∫⁻ S₂, g (S₂, t) ∂iidLaw P m) ∂M.kernel S₁) ∂iidLaw P n := by
      apply lintegral_congr
      intro S₁
      exact lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ t, (∫⁻ S₂, g (S₂, t) ∂iidLaw P m) ∂iidOutputLaw M P :=
      (Measure.lintegral_bind M.kernel.aemeasurable hmean.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro t
      exact (Measure.lintegral_bind (mechanismAtHistory A t).kernel.aemeasurable
        (hloss.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

/-- The output law of the actual split transcript integrates first over the
preliminary output, then over the selected mechanism's fresh iid output law. -/
theorem selectedSplit_iid_lintegral {n m : ℕ}
    (M₀ : Mechanism X Z n) (M : ι → Mechanism X Y m)
    (j : Z → ι) (hj : Measurable j) (P : Measure X) [IsProbabilityMeasure P]
    (loss : Z × Y → ℝ≥0∞) (hloss : Measurable loss) :
    (∫⁻ q, loss q ∂iidOutputLaw
      (adaptiveMechanism (M₀.restrictRecords (Fin.castAddEmb m))
        (selectedMechanismKernel (fun i => (M i).restrictRecords (Fin.natAddEmb n)) j hj)) P) =
      ∫⁻ t, (∫⁻ y, loss (t, y) ∂iidOutputLaw (M (j t)) P) ∂iidOutputLaw M₀ P := by
  let g := fun q : Dataset X m × Z => ∫⁻ y, loss (q.2, y) ∂(M (j q.2)).kernel q.1
  have hg : Measurable g := by
    have hh : Measurable (fun q : (Dataset X m × Z) × Y => loss (q.1.2, q.2)) := by fun_prop
    exact hh.lintegral_kernel_prod_right' (κ := selectedMechanismKernel M j hj)
  let f := fun S₁ : Dataset X n => fun S₂ : Dataset X m => ∫⁻ t, g (S₂, t) ∂M₀.kernel S₁
  have hf : Measurable (Function.uncurry f) := by
    have hh : Measurable (fun q : (Dataset X n × Dataset X m) × Z => g (q.1.2, q.2)) := by fun_prop
    exact hh.lintegral_kernel_prod_right' (κ := M₀.kernel.comap Prod.fst measurable_fst)
  have hmean : Measurable (fun t => ∫⁻ S₂, g (S₂, t) ∂iidLaw P m) := by
    have hh : Measurable (Function.uncurry (fun t S₂ => g (S₂, t))) :=
      hg.comp measurable_swap
    exact hh.lintegral_prod_right
  calc
    _ = ∫⁻ S, f (S ∘ Fin.castAddEmb m) (S ∘ Fin.natAddEmb n) ∂iidLaw P (n + m) := by
      rw [iidOutputLaw, Measure.lintegral_bind (by fun_prop) hloss.aemeasurable]
      apply lintegral_congr
      intro S
      rw [adaptiveMechanism_apply, Measure.lintegral_compProd hloss]
      simp only [Mechanism.restrictRecords, Kernel.comap_apply, selectedMechanismKernel, f, g]
      rfl
    _ = ∫⁻ S₁, (∫⁻ S₂, f S₁ S₂ ∂iidLaw P m) ∂iidLaw P n :=
      iidLaw_split_lintegral P n m f hf
    _ = ∫⁻ S₁, (∫⁻ t, (∫⁻ S₂, g (S₂, t) ∂iidLaw P m) ∂M₀.kernel S₁) ∂iidLaw P n := by
      apply lintegral_congr
      intro S₁
      exact lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ t, (∫⁻ S₂, g (S₂, t) ∂iidLaw P m) ∂iidOutputLaw M₀ P := by
      exact (Measure.lintegral_bind M₀.kernel.aemeasurable hmean.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro t
      exact (Measure.lintegral_bind (M (j t)).kernel.aemeasurable
        (hloss.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
end FormalDP
end

end

section

/-! Bayes-to-local-sup risk and the mechanism-sequence quantifier in local minimax.
Manuscript: the conclusion of `subsec:matrix-local-lower`.
No exact minimizer or uniform finite-sample lower bound is assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace FormalDP

/-- A lower bound valid for every choice sequence is exactly a lower bound on the liminf
of the pointwise infima. Nonempty classes are essential; minimizers need not exist. -/
theorem le_liminf_iInf_iff_forall_sequences {I : ℕ → Type*} [∀ n, Nonempty (I n)]
    (f : ∀ n, I n → ℝ≥0∞) (C : ℝ≥0∞) :
    C ≤ liminf (fun n => ⨅ i, f n i) atTop ↔
      ∀ a : ∀ n, I n, C ≤ liminf (fun n => f n (a n)) atTop := by
  classical
  constructor
  · intro h a
    exact h.trans (liminf_le_liminf (Eventually.of_forall fun n => iInf_le (f n) (a n)))
  · intro h
    by_contra hn
    obtain ⟨b, hb, hbC⟩ := exists_between (lt_of_not_ge hn)
    have hf : ∃ᶠ n in atTop, (⨅ i, f n i) < b := frequently_lt_of_liminf_lt (by isBoundedDefault) hb
    have hchoice : ∀ n, ∃ i : I n, ((⨅ j, f n j) < b → f n i < b) := by
      intro n
      by_cases hn : (⨅ j, f n j) < b
      · obtain ⟨i, hi⟩ := iInf_lt_iff.mp hn
        exact ⟨i, fun _ => hi⟩
      · exact ⟨Classical.choice (inferInstance : Nonempty (I n)), fun hh => (hn hh).elim⟩
    choose a ha using hchoice
    have hfa : ∃ᶠ n in atTop, f n (a n) ≤ b := hf.mono fun n hn => (ha n hn).le
    exact (not_le_of_gt hbC) ((h a).trans (liminf_le_of_frequently_le' hfa))

/-- Finite nonnegative scaling commutes with the mechanism infimum, also at scale zero. -/
theorem ofReal_mul_iInf {I : Type*} [Nonempty I] (c : ℝ) (f : I → ℝ≥0∞) :
    ENNReal.ofReal c * (⨅ i, f i) = ⨅ i, ENNReal.ofReal c * f i :=
  ENNReal.mul_iInf (fun h => (ENNReal.ofReal_ne_top h).elim)

/-- Probability mass on a local set makes the Bayes risk no larger than its local supremum. -/
theorem lintegral_le_local_iSup {Θ : Type*} [MeasurableSpace Θ] {π : Measure Θ}
    [IsProbabilityMeasure π] (r : Θ → ℝ≥0∞) {T : Set Θ} (hT : ∀ᵐ θ ∂π, θ ∈ T) :
    (∫⁻ θ, r θ ∂π) ≤ ⨆ θ : T, r θ.val := by
  calc
    _ ≤ ∫⁻ _ : Θ, (⨆ θ : T, r θ.val) ∂π := by
      apply lintegral_mono_ae
      filter_upwards [hT] with θ hθ
      exact le_iSup (fun t : T => r t.val) ⟨θ, hθ⟩
    _ = _ := by simp

section PrivateRisk
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {p : ℕ}

/-- The Bayes risk under the actual iid experiment is bounded by the defined local worst risk. -/
theorem bayesRisk_le_worstCaseQuadraticRisk (P : Θ → Measure X) (target : Θ → E p)
    {n : ℕ} (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p)
    {π : Measure Θ} [IsProbabilityMeasure π] {T : Set Θ} (hT : ∀ᵐ θ ∂π, θ ∈ T) :
    (∫⁻ θ, iidQuadraticRisk P target K W θ ∂π) ≤ worstCaseQuadraticRisk P target K W T :=
  lintegral_le_local_iSup _ hT

/-- Private classes are inhabited at every nonnegative budget, including zero samples and dimensions. -/
theorem privateEstimatorClass_nonempty (X : Type*) [MeasurableSpace X]
    (n p : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Nonempty {K : EstimatorKernel X n p // IsZCDP K ρ} :=
  ⟨⟨Mechanism.deterministic (fun _ => (0 : E p)) measurable_const,
    isZCDP_constant_estimator n 0 ρ hρ⟩⟩

omit [MeasurableSpace Θ] in
/-- The exact outer asymptotic minimax quantifier, with one globally private estimator per n. -/
theorem privateMinimax_liminf_iff_sequences (P : Θ → Measure X) (target : Θ → E p)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) (W : E p →L[ℝ] E p)
    (T : ℕ → Set Θ) (a : ℕ → ℝ) (C : ℝ≥0∞) :
    C ≤ liminf (fun n => ENNReal.ofReal (a n) * privateMinimaxRisk P target n (ρ n) W (T n)) atTop ↔
      ∀ K : ∀ n, {K : EstimatorKernel X n p // IsZCDP K (ρ n)},
        C ≤ liminf (fun n => ENNReal.ofReal (a n) *
          worstCaseQuadraticRisk P target (K n).val W (T n)) atTop := by
  letI (n : ℕ) : Nonempty {K : EstimatorKernel X n p // IsZCDP K (ρ n)} :=
    privateEstimatorClass_nonempty X n p (ρ n) (hρ n)
  simp_rw [privateMinimaxRisk, ofReal_mul_iInf]
  exact le_liminf_iInf_iff_forall_sequences _ C

/-- A universal sequence Bayes bound gives the local minimax liminf bound after eventual
prior support is established. No maximizer or minimizer is selected. -/
theorem privateMinimax_liminf_of_bayes_sequences (P : Θ → Measure X) (target : Θ → E p)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) (W : E p →L[ℝ] E p)
    (T : ℕ → Set Θ) (a : ℕ → ℝ) (π : ℕ → Measure Θ) [∀ n, IsProbabilityMeasure (π n)]
    (hT : ∀ᶠ n in atTop, ∀ᵐ θ ∂π n, θ ∈ T n) (C : ℝ≥0∞)
    (hBayes : ∀ K : ∀ n, {K : EstimatorKernel X n p // IsZCDP K (ρ n)},
      C ≤ liminf (fun n => ENNReal.ofReal (a n) *
        ∫⁻ θ, iidQuadraticRisk P target (K n).val W θ ∂π n) atTop) :
    C ≤ liminf (fun n => ENNReal.ofReal (a n) * privateMinimaxRisk P target n (ρ n) W (T n)) atTop := by
  apply (privateMinimax_liminf_iff_sequences P target ρ hρ W T a C).mpr
  intro K
  apply (hBayes K).trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hT] with n hn
  exact mul_le_mul' le_rfl (bayesRisk_le_worstCaseQuadraticRisk P target (K n).val W hn)

omit [MeasurableSpace Θ] in
/-- A minimax liminf bound applies to every sequence of mechanisms and readouts, even when
the output measurable space changes with the sample size. -/
theorem mechanismSequence_risk_liminf_lowerBound
    (P : Θ → Measure X) (target : Θ → E p) (ρ : ℕ → ℝ) (W : E p →L[ℝ] E p)
    (T : ℕ → Set Θ) (a : ℕ → ℝ) {C : ℝ≥0∞}
    (hC : C ≤ liminf (fun n => ENNReal.ofReal (a n) * privateMinimaxRisk P target n (ρ n) W (T n)) atTop)
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (M : ∀ n, Mechanism X (Y n) n) (hM : ∀ n, IsZCDP (M n) (ρ n))
    (g : ∀ n, Y n → E p) (hg : ∀ n, Measurable (g n)) :
    C ≤ liminf (fun n => ENNReal.ofReal (a n) *
      mechanismWorstCaseRisk P target (M n) (g n) W (T n)) atTop := by
  apply hC.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  exact Eventually.of_forall fun n => mul_le_mul' le_rfl
    (privateMinimaxRisk_le_mechanism P target (M n) (hM n) (g n) (hg n) W (T n))
end PrivateRisk
end FormalDP
end

end

namespace FormalDP
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
variable {X Θ : Type*} [MeasurableSpace X] {p n : ℕ}
theorem IsZCDP.iidQuadraticRisk_pair_lower (K : EstimatorKernel X n p) {ρ : ℝ}
    (hK : IsZCDP K ρ) (hρ : 0 ≤ ρ) (P : Θ → Measure X) (target : Θ → E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (a b : Θ)
    [IsProbabilityMeasure (P a)] [IsProbabilityMeasure (P b)] :
    ENNReal.ofReal (⟪target a - target b, W (target a - target b)⟫ / 4) *
      groupTestingLowerBound n ρ ≤
      iidQuadraticRisk P target K W a + iidQuadraticRisk P target K W b := by
  rw [iidQuadraticRisk_output, iidQuadraticRisk_output]
  exact quadraticRisk_pair_lower_of_testing _ _ W hW _ _ _
    (fun s hs => hK.output_testing_lower K hρ (iidLaw (P a) n) (iidLaw (P b) n) hs)

end FormalDP

open MeasureTheory Filter
open scoped Topology ENNReal
namespace FormalDP
variable {X Θ : Type*} [MeasurableSpace X] {p n : ℕ}
theorem worstCaseQuadraticRisk_add_le (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W V : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) (hV : PositiveSemidefinite V) (T : Set Θ) :
    worstCaseQuadraticRisk P target K (W + V) T ≤
      worstCaseQuadraticRisk P target K W T + worstCaseQuadraticRisk P target K V T := by
  apply iSup_le
  intro θ
  change quadraticRisk K _ (W + V) _ ≤ _
  rw [quadraticRisk_add K _ W V hW hV]
  exact add_le_add (le_iSup (fun θ : T => iidQuadraticRisk P target K W θ.val) θ)
    (le_iSup (fun θ : T => iidQuadraticRisk P target K V θ.val) θ)

/-- Two attained risk limits bound the limiting minimax constant for the sum
weight. Scales, windows and mechanisms are all shared. -/
theorem minimax_limit_le_add_of_common_risk_limits (P : Θ → Measure X) (target : Θ → E p)
    (W V : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (hV : PositiveSemidefinite V)
    (ρ : ℕ → ℝ) (T : ℕ → Set Θ) (a : ℕ → ℝ≥0∞)
    (K : ∀ n, EstimatorKernel X n p) (hK : ∀ n, IsZCDP (K n) (ρ n))
    {cW cV cSum : ℝ≥0∞}
    (hmin : Tendsto (fun n => a n * privateMinimaxRisk P target n (ρ n) (W + V) (T n))
      atTop (𝓝 cSum))
    (hw : Tendsto (fun n => a n * worstCaseQuadraticRisk P target (K n) W (T n)) atTop (𝓝 cW))
    (hv : Tendsto (fun n => a n * worstCaseQuadraticRisk P target (K n) V (T n)) atTop (𝓝 cV)) :
    cSum ≤ cW + cV := by
  apply le_of_tendsto_of_tendsto hmin (hw.add hv)
  apply Eventually.of_forall
  intro n
  have hm : privateMinimaxRisk P target n (ρ n) (W + V) (T n) ≤
      worstCaseQuadraticRisk P target (K n) (W + V) (T n) :=
    iInf_le (fun M : {M : EstimatorKernel X n p // IsZCDP M (ρ n)} =>
      worstCaseQuadraticRisk P target M.val (W + V) (T n)) ⟨K n, hK n⟩
  simpa only [mul_add] using mul_le_mul_right
    (hm.trans (worstCaseQuadraticRisk_add_le P target (K n) W V hW hV (T n))) (a n)


/-- An exact parameter reduction preserves every estimator's extended risk.
Only the risk set is reparametrized; the original dataset space is unchanged. -/
theorem worstCaseQuadraticRisk_image_reparam
    {X Θ Ξ : Type*} [MeasurableSpace X] {n d : ℕ}
    (P : Ξ → Measure X) (target : Ξ → E d) (f : Θ → Ξ)
    (K : EstimatorKernel X n d) (W : E d →L[ℝ] E d) (T : Set Θ) :
    worstCaseQuadraticRisk (P ∘ f) (target ∘ f) K W T =
      worstCaseQuadraticRisk P target K W (f '' T) := by
  simp only [worstCaseQuadraticRisk, iSup_subtype, iSup_image,
    iidQuadraticRisk, Function.comp_apply]

/-- The zCDP class and the same estimator kernels are preserved by an exact
parameter reduction, including singular targets and infinite risks. -/
theorem privateMinimaxRisk_image_reparam
    {X Θ Ξ : Type*} [MeasurableSpace X] {d : ℕ}
    (P : Ξ → Measure X) (target : Ξ → E d) (f : Θ → Ξ)
    (n : ℕ) (ρ : ℝ) (W : E d →L[ℝ] E d) (T : Set Θ) :
    privateMinimaxRisk (P ∘ f) (target ∘ f) n ρ W T =
      privateMinimaxRisk P target n ρ W (f '' T) := by
  unfold privateMinimaxRisk
  simp_rw [worstCaseQuadraticRisk_image_reparam]


end FormalDP
