import FormalDP.Analysis.LocalInverse
import FormalDP.Statistics.DensityModels.CentralL1FromC1
import FormalDP.Statistics.DensityModels.TangentL1

/-!
# Moving score-window geometry

The original half-L¹ score norm of an actual smooth density model is
represented in the common dominating L¹ space. Positive Fisher information
and C¹ density regularity give compact uniform norm equivalence, a common
target radius, compact moving windows, and local propagation of strict bounds.

These are the geometric and continuity steps in `lem:compact-general-charts`.
They do not select a near-optimal
partition or claim finite-sample privacy or risk attainment.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP

namespace C1DensityScoreModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
  {U : Set (E p)} (M : C1DensityScoreModel μ U)

/-- The original half-L¹ score norm, represented in the common dominating
L¹ space so that its dependence on the center is visible. -/
def scoreTangentNorm (t h : E p) : ℝ := ‖fderiv ℝ M.densityMap t h‖ / 2

theorem scoreTangentNorm_eq (t : U) (h : E p) :
    M.scoreTangentNorm t.val h =
      (∫ x, |⟪(M.score t).toFun x, h⟫| ∂μ.withDensity (fun x => M.density t.val x)) / 2 := by
  simp only [scoreTangentNorm, M.norm_derivative_apply t h, Real.norm_eq_abs]

theorem scoreTangentNorm_eq_central (t : U) (h : E p) :
    M.scoreTangentNorm t.val h = ‖(M.toCentralL1 t).scoreHalfTangentCoordinate h‖ := by
  rw [M.scoreTangentNorm_eq t h, CentralL1DensityModel.scoreHalfTangentCoordinate_norm]
  rfl

theorem density_derivative_injective (t : U)
    (hI : PositiveDefinite (fisherInformation (M.score t))) :
    Function.Injective (fderiv ℝ M.densityMap t.val) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro h hh
  by_contra hne
  have hn := congrArg norm hh
  change ‖fderiv ℝ M.densityMap t.val h‖ = ‖(0 : Lp ℝ 1 μ)‖ at hn
  rw [M.norm_derivative_apply t h, norm_zero] at hn
  have hz : (fun x => ⟪(M.score t).toFun x, h⟫) =ᵐ[μ.withDensity (fun x => M.density t.val x)] 0 := by
    have he := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg ⟪(M.score t).toFun x, h⟫)
      (((M.score t).memLp.integrable (by norm_num)).inner_const h).norm).mp hn
    filter_upwards [he] with x hx
    exact norm_eq_zero.mp hx
  exact (ne_of_gt (hI.2 h hne)) ((fisherInformation_quadratic_eq_zero_iff (M.score t) h).mpr hz)

theorem scoreTangentNorm_continuousOn :
    ContinuousOn (fun z : E p × E p => M.scoreTangentNorm z.1 z.2) (U ×ˢ univ) := by
  have hD := M.smooth.continuousOn_fderiv_of_isOpen M.open_domain le_rfl
  have hfst : MapsTo Prod.fst (U ×ˢ (univ : Set (E p))) U := fun _ hz => hz.1
  exact (((hD.comp continuousOn_fst hfst).clm_apply continuousOn_snd).norm).div_const 2

theorem scoreTangentNorm_nonneg (t h : E p) : 0 ≤ M.scoreTangentNorm t h := by
  unfold scoreTangentNorm
  positivity

/-- Compact positive-Fisher models have uniformly equivalent original score
and Euclidean norms, without assuming Fisher continuity as an extra input. -/
theorem scoreTangentNorm_uniform_equivalence {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t))) :
    ∃ c > 0, ∃ D > 0, ∀ t ∈ K, ∀ h,
      c * ‖h‖ ≤ M.scoreTangentNorm t h ∧ M.scoreTangentNorm t h ≤ D * ‖h‖ := by
  have hD : ContinuousOn (fderiv ℝ M.densityMap) K :=
    (M.smooth.continuousOn_fderiv_of_isOpen M.open_domain le_rfl).mono hKU
  obtain ⟨c, hc, hlower⟩ := compact_linearFamily_lower_bound hK
    (fderiv ℝ M.densityMap) hD (fun t ht => M.density_derivative_injective ⟨t, hKU ht⟩ (hI _ ht))
  obtain ⟨D, hbound⟩ := hK.exists_bound_of_continuousOn hD
  refine ⟨c / 2, by positivity, max 0 D + 1, by positivity, ?_⟩
  intro t ht h
  constructor
  · unfold scoreTangentNorm
    linarith [hlower t ht h]
  · have hb := (fderiv ℝ M.densityMap t).le_opNorm h
    have hd := hbound t ht
    unfold scoreTangentNorm
    have hm := mul_le_mul_of_nonneg_right (hd.trans (le_max_right 0 D)) (norm_nonneg h)
    nlinarith [norm_nonneg (fderiv ℝ M.densityMap t h), norm_nonneg h]


/-- Joint continuity on the compact parameter subtype, used for moving
score windows without replacing them by a fixed Euclidean window. -/
theorem scoreTangentNorm_continuous_restrict {K : Set (E p)} (hKU : K ⊆ U) :
    Continuous (fun z : K × E p => M.scoreTangentNorm z.1.val z.2) := by
  have hD : Continuous (fun t : K => fderiv ℝ M.densityMap t.val) :=
    ((M.smooth.continuousOn_fderiv_of_isOpen M.open_domain le_rfl).mono hKU).restrict
  exact ((hD.comp continuous_fst).clm_apply continuous_snd).norm.div_const 2

/-- The joint graph of the original moving direction windows is compact,
including the zero-radius window, empty compact sets and zero dimensions. -/
theorem scoreTangentNorm_isCompact_windows {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t))) (R : ℝ) :
    IsCompact {z : K × E p | M.scoreTangentNorm z.1.val z.2 ≤ R} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨c, hc, D, hD, hb⟩ := M.scoreTangentNorm_uniform_equivalence hK hKU hI
  have hclosed : IsClosed {z : K × E p | M.scoreTangentNorm z.1.val z.2 ≤ R} :=
    isClosed_le (M.scoreTangentNorm_continuous_restrict hKU) continuous_const
  apply ((isCompact_univ : IsCompact (univ : Set K)).prod
    (isCompact_closedBall (0 : E p) (R / c))).of_isClosed_subset hclosed
  intro z hz
  refine ⟨mem_univ _, ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  apply (le_div_iff₀ hc).mpr
  simpa only [mul_comm] using (hb z.1.val z.1.property z.2).1.trans hz

/-- Common Euclidean bounds for all original score windows. -/
theorem scoreTangentNorm_uniform_radius {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t))) :
    ∃ A > 0, ∀ t ∈ K, ∀ h, ‖h‖ ≤ A * M.scoreTangentNorm t h := by
  obtain ⟨c, hc, D, hD, hb⟩ := M.scoreTangentNorm_uniform_equivalence hK hKU hI
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro t ht h
  have hh := mul_le_mul_of_nonneg_left (hb t ht h).1 (inv_nonneg.mpr hc.le)
  simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hh

/-- The change of center is bounded by the operator-norm change of the
actual density derivative. -/
theorem scoreTangentNorm_sub_le (t u h : E p) :
    |M.scoreTangentNorm t h - M.scoreTangentNorm u h| ≤
      ‖fderiv ℝ M.densityMap t - fderiv ℝ M.densityMap u‖ * ‖h‖ / 2 := by
  have ha := abs_norm_sub_norm_le (fderiv ℝ M.densityMap t h) (fderiv ℝ M.densityMap u h)
  have hb := (fderiv ℝ M.densityMap t - fderiv ℝ M.densityMap u).le_opNorm h
  unfold scoreTangentNorm
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (ha.trans hb) (by norm_num)

/-- A single Euclidean output radius works for all centers and all windows;
it is chosen before the window radius and before selecting partitions. -/
theorem scoreTangentNorm_target_bound {m : ℕ} {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (J : E p → E p →L[ℝ] E m) (hJ : ContinuousOn J K) :
    ∃ c > 0, ∀ R ≥ 0, ∀ t ∈ K, ∀ h,
      M.scoreTangentNorm t h ≤ R → ‖J t h‖ ≤ c * (1 + R) := by
  obtain ⟨A, hA, hbound⟩ := M.scoreTangentNorm_uniform_radius hK hKU hI
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hJ
  refine ⟨max 0 D * A + 1, by positivity, ?_⟩
  intro R hR t ht h hh
  have hr : ‖h‖ ≤ A * R := (hbound t ht h).trans (mul_le_mul_of_nonneg_left hh hA.le)
  calc ‖J t h‖ ≤ ‖J t‖ * ‖h‖ := (J t).le_opNorm h
    _ ≤ max 0 D * (A * R) := mul_le_mul (hD t ht |>.trans (le_max_right _ _)) hr
      (norm_nonneg _) (le_max_left _ _)
    _ ≤ (max 0 D * A + 1) * (1 + R) := by nlinarith [mul_nonneg (le_max_left 0 D) hA.le]


/-- The actual score norms vary relatively uniformly on a compact set.
The same neighborhood size works for all directions, not only a fixed ball. -/
theorem scoreTangentNorm_uniform_relative {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ K, ∀ u ∈ K, dist t u < δ → ∀ h,
      |M.scoreTangentNorm t h - M.scoreTangentNorm u h| ≤ ε * M.scoreTangentNorm u h := by
  obtain ⟨c, hc, D, hD, hb⟩ := M.scoreTangentNorm_uniform_equivalence hK hKU hI
  have hder : ContinuousOn (fderiv ℝ M.densityMap) K :=
    (M.smooth.continuousOn_fderiv_of_isOpen M.open_domain le_rfl).mono hKU
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hder) (2 * ε * c) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro t ht u hu htu h
  have he : ‖fderiv ℝ M.densityMap t - fderiv ℝ M.densityMap u‖ ≤ 2 * ε * c :=
    le_of_lt (by simpa only [dist_eq_norm] using hd t ht u hu htu)
  have hn := mul_le_mul_of_nonneg_right he (norm_nonneg h)
  have hl := mul_le_mul_of_nonneg_left (hb u hu h).1 hε.le
  exact (M.scoreTangentNorm_sub_le t u h).trans (by nlinarith)

/-- A small change of center enlarges every original direction window by
at most a prescribed factor; the radius is chosen after the neighborhood. -/
theorem scoreTangentNorm_uniform_window_inclusion {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ K, ∀ u ∈ K, dist t u < δ → ∀ R : ℝ,
      {h | M.scoreTangentNorm u h ≤ R} ⊆
        {h | M.scoreTangentNorm t h ≤ (1 + ε) * R} := by
  obtain ⟨δ, hδ, hd⟩ := M.scoreTangentNorm_uniform_relative hK hKU hI hε
  refine ⟨δ, hδ, ?_⟩
  intro t ht u hu htu R h hh
  have he := (le_abs_self (M.scoreTangentNorm t h - M.scoreTangentNorm u h)).trans
    (hd t ht u hu htu h)
  have hb := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1 + ε by linarith)
  change M.scoreTangentNorm t h ≤ (1 + ε) * R
  nlinarith


/-- A strict locally continuous bound on one original score window
persists for nearby centers on their own moving windows. No regularity is
required away from the anchor fiber of the joint compact window. -/
theorem scoreTangentNorm_eventually_lt {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    (R : ℝ) (r : K × E p → ℝ) (t₀ : K)
    (hr : ∀ h, M.scoreTangentNorm t₀.val h ≤ R →
      ContinuousWithinAt r {z | M.scoreTangentNorm z.1.val z.2 ≤ R} (t₀, h))
    (hanchor : ∀ h, M.scoreTangentNorm t₀.val h ≤ R → r (t₀, h) < 0) :
    ∀ᶠ t : K in 𝓝 t₀, ∀ h, M.scoreTangentNorm t.val h ≤ R → r (t, h) < 0 := by
  let S : Set (K × E p) := {z | M.scoreTangentNorm z.1.val z.2 ≤ R}
  have hs : IsCompact S := M.scoreTangentNorm_isCompact_windows hK hKU hI R
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let π : S → K := fun z => z.val.1
  have hp : Continuous π := continuous_fst.comp continuous_subtypeVal
  have he : ∀ᶠ t : K in 𝓝 t₀, ∀ z : S, π z = t → r z.val < 0 := by
    have hx := hp.isClosedMap.eventually_nhds_fiber (p := fun z : S => r z.val < 0) t₀
    apply hx
    intro z hz
    have hzt : z.val.1 = t₀ := hz
    have hq : M.scoreTangentNorm t₀.val z.val.2 ≤ R := by rw [← hzt]; exact z.property
    have hc : ContinuousWithinAt r S z.val := by
      simpa only [← hzt, Prod.mk.eta] using hr z.val.2 hq
    have hcont : ContinuousAt (fun z : S => r z.val) z :=
      (continuousWithinAt_iff_continuousAt_restrict r z.property).mp hc
    apply hcont.eventually (eventually_lt_nhds _)
    simpa only [← hzt, Prod.mk.eta] using hanchor z.val.2 hq
  filter_upwards [he] with t ht
  intro h hh
  exact ht ⟨(t, h), hh⟩ rfl

/-- Fixed original score windows stay in any open neighborhood of the compact
center set, uniformly over all centers and directions as the scale vanishes. -/
theorem scoreTangentNorm_eventually_add_mem
    {K : Set (E p)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hI : ∀ t : U, t.val ∈ K → PositiveDefinite (fisherInformation (M.score t)))
    {V : Set (E p)} (hV : IsOpen V) (hKV : K ⊆ V)
    (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 0)) (R : ℝ≥0) :
    ∀ᶠ n in atTop, ∀ t ∈ K, ∀ h, M.scoreTangentNorm t h ≤ (R : ℝ) →
      t + σ n • h ∈ V := by
  obtain ⟨A, hA, hbound⟩ := M.scoreTangentNorm_uniform_radius hK hKU hI
  obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open hV hKV
  have ht : Tendsto (fun n => ‖σ n‖ * (A * (R : ℝ))) atTop (𝓝 0) := by
    simpa using hσ.norm.mul_const (A * (R : ℝ))
  filter_upwards [ht.eventually_lt_const hr] with n hn t ht h hh
  apply hrV
  apply Metric.closedBall_subset_cthickening ht r
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact ((mul_le_mul_of_nonneg_left
    ((hbound t ht h).trans (mul_le_mul_of_nonneg_left hh hA.le))
    (norm_nonneg _)).trans_lt hn).le

end C1DensityScoreModel
end FormalDP
