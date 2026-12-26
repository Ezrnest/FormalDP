import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceRisk
import FormalDP.Analysis.Asymptotics
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.LaplaceEndpointNoise
import FormalDP.PrivateStatistics.Risk.ProfileFourthMoment
import FormalDP.PrivateStatistics.Risk.ScalarProfileConstant

/-!
# Actual normalized noise at nonnegative finite budgets

The positive total-scale family includes finite uniform and pure Laplace
budgets, as well as the truncated Laplace interior. The doubly zero budget
requires a constant entire release, and is not an additive-noise branch here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP

/-- The actual normalized noise when at least one privacy budget is positive.
The normalization is `dpGamma ε δ`; at `ε = 0 < δ` it cancels the raw uniform
scale. At `(0, 0)` this auxiliary object is totalized by the uniform law; it is
not used as the actual release law, which is constant in `dpFiniteBudgetCountMechanism`. -/
def dpFiniteBudgetNormalizedNoise (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    FiniteDimensionalCenteredNoise 1 :=
  if he : ε = 0 then uniformProfileNoise else
  if hd : δ = 0 then
    (laplaceRateProfileNoise ε (lt_of_le_of_ne hε (Ne.symm he))).scaledNoise
      (dpGamma ε 0)
  else dpTruncatedLaplaceNormalizedNoise ε δ
    (lt_of_le_of_ne hε (Ne.symm he)) (lt_of_le_of_ne hδ (Ne.symm hd))

/-- At zero epsilon this auxiliary law is unit-width uniform, including its
totalized value at the doubly zero budget. This identity alone makes no privacy claim. -/
theorem dpFiniteBudgetNormalizedNoise_zero_epsilon {δ : ℝ} (hδ : 0 ≤ δ) :
    dpFiniteBudgetNormalizedNoise 0 δ le_rfl hδ = uniformProfileNoise := by
  simp [dpFiniteBudgetNormalizedNoise]

/-- At a positive pure budget the raw Laplace noise is scaled by the exact
finite-budget normalization, rather than replaced by its limiting law. -/
theorem dpFiniteBudgetNormalizedNoise_zero_delta {ε : ℝ} (hε : 0 < ε) :
    dpFiniteBudgetNormalizedNoise ε 0 hε.le le_rfl =
      (laplaceRateProfileNoise ε hε).scaledNoise (dpGamma ε 0) := by
  simp [dpFiniteBudgetNormalizedNoise, hε.ne']

theorem dpFiniteBudgetNormalizedNoise_positive {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    dpFiniteBudgetNormalizedNoise ε δ hε.le hδ.le =
      dpTruncatedLaplaceNormalizedNoise ε δ hε hδ := by
  simp [dpFiniteBudgetNormalizedNoise, hε.ne', hδ.ne']

private def budgetColor (ε δ : ℝ) : Fin 3 :=
  if ε = 0 then 0 else if δ = 0 then 1 else 2

private theorem budgetColor_zero {ε δ : ℝ} (h : budgetColor ε δ = 0) : ε = 0 := by
  by_contra he
  by_cases hd : δ = 0 <;> simp [budgetColor, he, hd] at h

private theorem budgetColor_one {ε δ : ℝ} (h : budgetColor ε δ = 1) :
    ε ≠ 0 ∧ δ = 0 := by
  by_cases he : ε = 0
  · simp [budgetColor, he] at h
  · by_cases hd : δ = 0
    · exact ⟨he, hd⟩
    · simp [budgetColor, he, hd] at h

private theorem budgetColor_two {ε δ : ℝ} (h : budgetColor ε δ = 2) :
    ε ≠ 0 ∧ δ ≠ 0 := by
  by_cases he : ε = 0
  · simp [budgetColor, he] at h
  · by_cases hd : δ = 0
    · simp [budgetColor, he, hd] at h
    · exact ⟨he, hd⟩

/-- Every finite-budget branch has a finite fourth moment. -/
theorem dpFiniteBudgetNormalizedNoise_fourthMoment_ne_top
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (dpFiniteBudgetNormalizedNoise ε δ hε hδ).fourthMoment ≠ ∞ := by
  unfold dpFiniteBudgetNormalizedNoise
  split
  · exact uniformProfileNoise_lintegral_norm_four_ne_top
  · split
    · change (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂
        (laplaceRateProfileNoise ε _).scaledLaw (dpGamma ε 0)) ≠ ∞
      rw [FiniteDimensionalCenteredNoise.scaledLaw_lintegral_norm_four]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (laplaceRateProfileNoise_lintegral_norm_four_ne_top ε _)
    · change (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂
        (truncatedLaplaceProfileNoise ε (dpTruncatedLaplaceRadius ε δ) _ _).scaledLaw
          (dpGamma ε δ)) ≠ ∞
      rw [FiniteDimensionalCenteredNoise.scaledLaw_lintegral_norm_four]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (truncatedLaplaceProfileNoise_lintegral_norm_four_ne_top _ _)

/-- The actual laws converge under arbitrary interleaving of finite uniform,
pure Laplace, and positive truncated budgets. No eventual branch is assumed. -/
theorem dpFiniteBudgetNormalizedNoise_tendsto
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ n, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun n => centeredNoiseProbabilityMeasure
      (dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n))) atTop
      (𝓝 (centeredNoiseProbabilityMeasure (dpTruncatedLaplaceLimitNoise κ hκ hκ1))) := by
  apply tendsto_of_finite_color_strictMono_subsequences
    (fun n => budgetColor (ε n) (δ n))
  intro i u hu hc
  have hes := hε0.comp hu.tendsto_atTop
  have hks := hshare.comp hu.tendsto_atTop
  fin_cases i
  · have he : ∀ n, ε (u n) = 0 := fun n => budgetColor_zero (hc n)
    have hz : Tendsto (fun n => dpKappa (ε (u n)) (δ (u n))) atTop (𝓝 0) := by
      convert (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ))) using 1
      funext n
      exact (dpKappa_eq_zero_iff_epsilon_eq_zero (hε _) (hδ _) (hγ _)).mpr (he n)
    have hk0 : κ = 0 := tendsto_nhds_unique hks hz
    subst κ
    simp [dpFiniteBudgetNormalizedNoise, he, dpTruncatedLaplaceLimitNoise]
  · have he : ∀ n, ε (u n) ≠ 0 := fun n => (budgetColor_one (hc n)).1
    have hd : ∀ n, δ (u n) = 0 := fun n => (budgetColor_one (hc n)).2
    have hep : ∀ n, 0 < ε (u n) := fun n => lt_of_le_of_ne (hε _) (Ne.symm (he n))
    have hz : Tendsto (fun n => dpKappa (ε (u n)) (δ (u n))) atTop (𝓝 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))) using 1
      funext n
      exact (dpKappa_eq_one_iff_delta_eq_zero (hε _) (hδ _) (hγ _)).mpr (hd n)
    have hk1 : κ = 1 := tendsto_nhds_unique hks hz
    subst κ
    simpa [dpFiniteBudgetNormalizedNoise, he, hd, dpPureLaplaceNormalizedNoise,
      dpTruncatedLaplaceLimitNoise] using
      dpPureLaplaceNormalizedNoise_tendsto (fun n => ε (u n)) hep hes
  · have he : ∀ n, ε (u n) ≠ 0 := fun n => (budgetColor_two (hc n)).1
    have hd : ∀ n, δ (u n) ≠ 0 := fun n => (budgetColor_two (hc n)).2
    have hep : ∀ n, 0 < ε (u n) := fun n => lt_of_le_of_ne (hε _) (Ne.symm (he n))
    have hdp : ∀ n, 0 < δ (u n) := fun n => lt_of_le_of_ne (hδ _) (Ne.symm (hd n))
    simpa [dpFiniteBudgetNormalizedNoise, he, hd] using
      dpTruncatedLaplaceNormalizedNoise_tendsto_limitNoise
        (fun n => ε (u n)) (fun n => δ (u n)) hep hdp hes hks hκ hκ1

/-- Finitely many doubly zero budgets do not change the noise limit. The actual
release at those indices is handled separately by the constant mechanism. -/
theorem dpFiniteBudgetNormalizedNoise_tendsto_of_eventually_gamma_ne_zero
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun n => centeredNoiseProbabilityMeasure
      (dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n))) atTop
      (𝓝 (centeredNoiseProbabilityMeasure (dpTruncatedLaplaceLimitNoise κ hκ hκ1))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hγ
  apply (tendsto_add_atTop_iff_nat N).mp
  exact dpFiniteBudgetNormalizedNoise_tendsto
    (fun n => ε (n + N)) (fun n => δ (n + N))
    (fun n => hε _) (fun n => hδ _) (fun n => hN _ (Nat.le_add_left N n))
    (hε0.comp (tendsto_add_atTop_nat N)) (hshare.comp (tendsto_add_atTop_nat N)) hκ hκ1

/-- Arbitrary interleaving also preserves a common fourth-moment bound. Finite
initial indices are included; none of the branches needs to be eventually fixed. -/
theorem dpFiniteBudgetNormalizedNoise_fourthMoment_uniformly_bounded
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
      (dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n)).fourthMoment ≤ C := by
  let f : ℕ → ℝ≥0∞ := fun n =>
    (dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n)).fourthMoment
  have hb : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ n in atTop, f n ≤ C := by
    apply eventually_le_of_finite_color_strictMono_subsequences_ennreal
      (fun n => budgetColor (ε n) (δ n)) f
    intro i u hu hc
    have hes := hε0.comp hu.tendsto_atTop
    have hks := hshare.comp hu.tendsto_atTop
    fin_cases i
    · have he : ∀ n, ε (u n) = 0 := fun n => budgetColor_zero (hc n)
      refine ⟨uniformProfileNoise.fourthMoment, uniformProfileNoise_lintegral_norm_four_ne_top, ?_⟩
      exact Eventually.of_forall (fun n => by simp [f, dpFiniteBudgetNormalizedNoise, he])
    · have he : ∀ n, ε (u n) ≠ 0 := fun n => (budgetColor_one (hc n)).1
      have hd : ∀ n, δ (u n) = 0 := fun n => (budgetColor_one (hc n)).2
      have hep : ∀ n, 0 < ε (u n) := fun n => lt_of_le_of_ne (hε _) (Ne.symm (he n))
      obtain ⟨C, hC, hb⟩ := dpPureLaplaceNormalizedNoise_lintegral_norm_four_uniformly_bounded
        (fun n => ε (u n)) hep hes
      refine ⟨C, hC, Eventually.of_forall (fun n => ?_)⟩
      simpa [f, dpFiniteBudgetNormalizedNoise, he, hd, dpPureLaplaceNormalizedNoise,
        FiniteDimensionalCenteredNoise.fourthMoment] using hb n
    · have he : ∀ n, ε (u n) ≠ 0 := fun n => (budgetColor_two (hc n)).1
      have hd : ∀ n, δ (u n) ≠ 0 := fun n => (budgetColor_two (hc n)).2
      have hep : ∀ n, 0 < ε (u n) := fun n => lt_of_le_of_ne (hε _) (Ne.symm (he n))
      have hdp : ∀ n, 0 < δ (u n) := fun n => lt_of_le_of_ne (hδ _) (Ne.symm (hd n))
      obtain ⟨C, hC, hb⟩ := dpTruncatedLaplaceNormalizedNoise_lintegral_norm_four_uniformly_bounded
        (fun n => ε (u n)) (fun n => δ (u n)) hep hdp hes hks hκ hκ1
      refine ⟨C, hC, Eventually.of_forall (fun n => ?_)⟩
      simpa [f, dpFiniteBudgetNormalizedNoise, he, hd,
        FiniteDimensionalCenteredNoise.fourthMoment] using hb n
  obtain ⟨C, hC, hbound⟩ := hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  refine ⟨C + ∑ n ∈ Finset.range N, f n, ?_, ?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨hC, ENNReal.sum_ne_top.mpr (fun n _ =>
      dpFiniteBudgetNormalizedNoise_fourthMoment_ne_top _ _ (hε n) (hδ n))⟩
  · intro n
    by_cases hn : n < N
    · have hs : f n ≤ ∑ i ∈ Finset.range N, f i :=
        Finset.single_le_sum (fun i _ => show 0 ≤ f i from bot_le) (Finset.mem_range.mpr hn)
      exact hs.trans le_add_self
    · exact (hN n (by omega)).trans le_self_add

private theorem finiteBudget_bind_zero_eq_law
    (N : FiniteDimensionalCenteredNoise 1) :
    ((Measure.dirac (0 : E 1) : Measure (E 1)).bind N.noiseKernel) = N.law := by
  rw [Measure.dirac_bind N.noiseKernel.measurable]
  rw [N.noiseKernel_apply, FiniteDimensionalCenteredNoise.translatedLaw]
  simp

private theorem finiteBudget_quadraticLoss_id_zero_toReal_eq_secondMoment
    (N : FiniteDimensionalCenteredNoise 1) :
    (∫⁻ y : E 1, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) 0 y ∂N.law).toReal =
      N.secondMoment := by
  have hq :
      (∫⁻ y : E 1, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) 0 y ∂N.law) =
        ∫⁻ y : E 1, ENNReal.ofReal (‖y‖ ^ 2) ∂N.law := by
    apply lintegral_congr_ae
    filter_upwards [] with y
    unfold quadraticLoss
    simp
  rw [hq, ← ofReal_integral_eq_lintegral_ofReal N.secondMoment_integrable
    (Filter.Eventually.of_forall (fun y => by positivity))]
  change ENNReal.toReal (ENNReal.ofReal N.secondMoment) = N.secondMoment
  exact ENNReal.toReal_ofReal N.secondMoment_nonneg

/-- The actual nonnegative-budget normalized noise has the second-moment limit
of the same piecewise limit-noise object used for weak convergence.  The
zero-input Dirac law reduces the general additive quadratic-risk bridge to the
noise law itself, while the fourth-moment theorem supplies its uniform
integrability hypothesis. -/
theorem dpFiniteBudgetNormalizedNoise_secondMoment_tendsto
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto
      (fun n => (dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n)).secondMoment)
      atTop
      (𝓝 (dpTruncatedLaplaceLimitNoise κ hκ hκ1).secondMoment) := by
  let N : ℕ → FiniteDimensionalCenteredNoise 1 := fun n =>
    dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n)
  let N₀ : FiniteDimensionalCenteredNoise 1 :=
    dpTruncatedLaplaceLimitNoise κ hκ hκ1
  let P₀ : ProbabilityMeasure (E 1) :=
    ⟨Measure.dirac (0 : E 1), by infer_instance⟩
  let P : ℕ → ProbabilityMeasure (E 1) := fun _ => P₀
  have hP : Tendsto P atTop (𝓝 P₀) := by
    exact tendsto_const_nhds
  have hN : Tendsto
      (fun n => centeredNoiseProbabilityMeasure (N n)) atTop
      (@nhds (ProbabilityMeasure (E 1)) ProbabilityMeasure.instTopologicalSpace
        (centeredNoiseProbabilityMeasure N₀)) := by
    simpa [N, N₀] using
      dpFiniteBudgetNormalizedNoise_tendsto_of_eventually_gamma_ne_zero
        ε δ hε hδ hγ hε0 hshare hκ hκ1
  have hOutput : Tendsto
      (fun n =>
        (⟨(P n : Measure (E 1)).bind (N n).noiseKernel, by infer_instance⟩ :
          ProbabilityMeasure (E 1))) atTop
      (@nhds (ProbabilityMeasure (E 1)) ProbabilityMeasure.instTopologicalSpace
        (⟨(P₀ : Measure (E 1)).bind N₀.noiseKernel, by infer_instance⟩ :
          ProbabilityMeasure (E 1))) := by
    have hweak : Tendsto
        (fun n => centeredNoiseProbabilityMeasure (N n)) atTop
        (@nhds (ProbabilityMeasure (E 1)) ProbabilityMeasure.instTopologicalSpace
          (centeredNoiseProbabilityMeasure N₀)) := hN
    have hweak' : Tendsto
        (fun n =>
          (⟨(P n : Measure (E 1)).bind (N n).noiseKernel, by infer_instance⟩ :
            ProbabilityMeasure (E 1))) atTop
        (@nhds (ProbabilityMeasure (E 1)) ProbabilityMeasure.instTopologicalSpace
          (⟨N₀.law, N₀.probability⟩ : ProbabilityMeasure (E 1))) := by
      apply hweak.congr'
      filter_upwards [] with n
      apply Subtype.ext
      simpa [P, P₀] using (finiteBudget_bind_zero_eq_law (N n)).symm
    have hlim :
        (⟨(P₀ : Measure (E 1)).bind N₀.noiseKernel, by infer_instance⟩ :
          ProbabilityMeasure (E 1)) =
          centeredNoiseProbabilityMeasure N₀ := by
      apply Subtype.ext
      simpa [P₀] using finiteBudget_bind_zero_eq_law N₀
    rw [hlim]
    exact hweak'
  obtain ⟨C, hC, hbound⟩ :=
    dpFiniteBudgetNormalizedNoise_fourthMoment_uniformly_bounded
      ε δ hε hδ hε0 hshare hκ hκ1
  let C₀ : ℝ≥0∞ := N₀.fourthMoment
  let Cz : ℝ≥0∞ := C + C₀
  have hC₀ : C₀ ≠ ∞ := by
    dsimp [C₀, N₀]
    exact dpTruncatedLaplaceLimitNoise_fourthMoment_ne_top κ hκ hκ1
  have hCz : Cz ≠ ∞ := by
    dsimp [Cz]
    exact ENNReal.add_ne_top.mpr ⟨hC, hC₀⟩
  have hNoise : ∀ n, (N n).fourthMoment ≤ Cz := by
    intro n
    have hn := hbound n
    exact hn.trans (le_add_of_nonneg_right (by positivity))
  have hNoise_lim : N₀.fourthMoment ≤ Cz := by
    exact le_add_of_nonneg_left (by positivity)
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    refine ⟨by simp, ?_⟩
    intro z
    simp
  have hRisk := noiseKernel_quadraticRisk_toReal_tendsto_of_output_weak_of_fourth_moment
    N N₀ P P₀ hOutput 0 Cz (by simp) hCz
      (by intro n; simp [P, P₀]) (by simp [P₀]) hNoise hNoise_lim
      (ContinuousLinearMap.id ℝ (E 1)) 0 hW
  have hsource :
      (fun n =>
        (∫⁻ y : E 1, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) 0 y ∂
          ((P n : Measure (E 1)).bind (N n).noiseKernel)).toReal) =
        (fun n => (N n).secondMoment) := by
    funext n
    rw [show (P n : Measure (E 1)) = Measure.dirac 0 by rfl,
      finiteBudget_bind_zero_eq_law]
    exact finiteBudget_quadraticLoss_id_zero_toReal_eq_secondMoment (N n)
  have htarget :
      (∫⁻ y : E 1, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) 0 y ∂
        ((P₀ : Measure (E 1)).bind N₀.noiseKernel)).toReal = N₀.secondMoment := by
    rw [show (P₀ : Measure (E 1)) = Measure.dirac 0 by rfl,
      finiteBudget_bind_zero_eq_law]
    exact finiteBudget_quadraticLoss_id_zero_toReal_eq_secondMoment N₀
  rw [hsource, htarget] at hRisk
  simpa [N, N₀] using hRisk

/-- The piecewise limit-noise interface has the manuscript's scalar profile
second moment on all shares, including both endpoint conventions. -/
theorem dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (dpTruncatedLaplaceLimitNoise κ hκ hκ1).secondMoment = scalarProfileMoment κ := by
  by_cases h0 : κ = 0
  · subst κ
    simp [dpTruncatedLaplaceLimitNoise]
    rw [uniformProfileNoise_secondMoment]
    norm_num [scalarProfileMoment]
  by_cases h1 : κ = 1
  · subst κ
    simp [dpTruncatedLaplaceLimitNoise]
    rw [laplaceRateProfileNoise_secondMoment]
    norm_num [scalarProfileMoment]
  have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm h0)
  have hκlt : κ < 1 := lt_of_le_of_ne hκ1 h1
  simp only [dpTruncatedLaplaceLimitNoise, dite_eq_right h0, dite_eq_right h1]
  rw [truncatedLaplaceProfileNoise_secondMoment hκpos]
  rw [scalarProfileMoment_eq_truncatedLaplaceLaw_integral_sq hκpos hκlt]
  simp [scalarProfileInteriorThreshold]

end FormalDP
