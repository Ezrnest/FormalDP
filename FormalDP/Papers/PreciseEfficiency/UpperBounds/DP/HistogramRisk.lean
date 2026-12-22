import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramRelease
import FormalDP.Statistics.Models.Categorical.HistogramMoments
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.VectorTruncatedLaplaceRisk

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramRisk

This file connects the finite categorical sampling moment to the actual risk
of a released histogram coordinate.  The identity is finite-sample and keeps
the sampling and release-noise contributions separate.  It is not an
asymptotic privacy-attainment statement.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace FormalDP

variable {d n : ℕ}

/-- Under the actual categorical iid law, the truncated-Laplace release of a
single nonbaseline count coordinate has exactly the sum of its sampling
variance and the centred release-noise second moment as squared risk around
the expected count. -/
theorem categoricalCountTruncatedLaplaceRelease_iidRisk
    (q : CategoricalParameter d) (j : Fin d) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    mechanismRisk
      (categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ)
      (iidLaw (categoricalLaw q) n)
      (fun z : ℝ => ENNReal.ofReal ((z - (n : ℝ) * q.val j) ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * q.val j * (1 - q.val j)) +
        ENNReal.ofReal
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw ε
            (dpTruncatedLaplaceRadius ε δ)) := by
  unfold categoricalCountTruncatedLaplaceRelease
  rw [mechanismRisk_truncatedLaplaceRelease_additive]
  have hmem := categoricalCountVector_memLp q n
  have hcoord := hmem.continuousLinearMap_comp
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) j)
  have hcoord' : MemLp
      (fun S : Dataset (Option (Fin d)) n =>
        categoricalCountCoordinate j S - (n : ℝ) * q.val j) 2
      (iidLaw (categoricalLaw q) n) := by
    simpa [categoricalCountCoordinate, categoricalCountVector,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hcoord
  have hInt :
      (∫⁻ S : Dataset (Option (Fin d)) n,
        ENNReal.ofReal
          ((categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2)
        ∂iidLaw (categoricalLaw q) n) =
        ENNReal.ofReal ((n : ℝ) * q.val j * (1 - q.val j)) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      hcoord'.integrable_sq
      (Filter.Eventually.of_forall (fun S => sq_nonneg _))]
    rw [categoricalCountCoordinate_centered_secondMoment]
  rw [hInt]

/-! ### Normalized count readout -/

/-- The count release read on the empirical-frequency scale.  The definition
is total in `n`; statements that divide its risk by `n^2` expose the required
positive-sample assumption explicitly. -/
def categoricalCountMeanTruncatedLaplaceRelease
    (j : Fin d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    Mechanism (Option (Fin d)) ℝ n :=
  (categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ).postprocess
    (fun z : ℝ => z / (n : ℝ)) (measurable_id.div_const _)

@[simp] theorem categoricalCountMeanTruncatedLaplaceRelease_apply
    (j : Fin d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalCountMeanTruncatedLaplaceRelease (n := n) j ε δ hε hδ).kernel S =
      ((categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ).kernel S).map
        (fun z : ℝ => z / (n : ℝ)) := by
  exact Mechanism.postprocess_apply _ _ _ S

/-- Normalizing the released count is deterministic postprocessing, so the
same finite `(ε,δ)` certificate is retained. -/
theorem isApproxDP_categoricalCountMeanTruncatedLaplaceRelease
    (j : Fin d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hL : 1 ≤ dpTruncatedLaplaceRadius ε δ) :
    IsApproxDP
      (categoricalCountMeanTruncatedLaplaceRelease (n := n) j ε δ hε hδ)
      ε δ := by
  exact IsApproxDP.postprocess _
    (isApproxDP_categoricalCountTruncatedLaplaceRelease j hε hδ hL)
    (fun z : ℝ => z / (n : ℝ)) (measurable_id.div_const _)

/-- Exact empirical-frequency risk.  The identity is kept in multiplicative
`ENNReal` form so it remains valid without silently dividing an infinite risk;
the positive-sample hypothesis is used only for the scalar algebra. -/
theorem categoricalCountMeanTruncatedLaplaceRelease_iidRisk
    (q : CategoricalParameter d) (j : Fin d) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hn : 0 < n) :
    mechanismRisk
        (categoricalCountMeanTruncatedLaplaceRelease (n := n) j ε δ hε hδ)
        (iidLaw (categoricalLaw q) n)
        (fun z : ℝ => ENNReal.ofReal ((z - q.val j) ^ 2)) =
      ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
        (ENNReal.ofReal ((n : ℝ) * q.val j * (1 - q.val j)) +
          ENNReal.ofReal
            (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw ε
              (dpTruncatedLaplaceRadius ε δ))) := by
  change mechanismRisk
      ((categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ).postprocess
        (fun z : ℝ => z / (n : ℝ)) (measurable_id.div_const _))
      (iidLaw (categoricalLaw q) n)
      (fun z : ℝ => ENNReal.ofReal ((z - q.val j) ^ 2)) = _
  have hpost := mechanismRisk_postprocess
    (categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ)
    (fun z : ℝ => z / (n : ℝ)) (measurable_id.div_const _)
    (iidLaw (categoricalLaw q) n)
    (fun z : ℝ => ENNReal.ofReal ((z - q.val j) ^ 2)) (by fun_prop)
  rw [hpost]
  change mechanismRisk
      (categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ)
      (iidLaw (categoricalLaw q) n)
      (fun z : ℝ => ENNReal.ofReal ((z / (n : ℝ) - q.val j) ^ 2)) = _
  have hfun :
      (fun z : ℝ => ENNReal.ofReal ((z / (n : ℝ) - q.val j) ^ 2)) =
        (fun z : ℝ => ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
          ENNReal.ofReal ((z - (n : ℝ) * q.val j) ^ 2)) := by
    funext z
    rw [← ENNReal.ofReal_mul (sq_nonneg ((n : ℝ)⁻¹))]
    congr 1
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hn']
  rw [hfun, mechanismRisk_const_mul _ _ _ (by fun_prop)]
  rw [categoricalCountTruncatedLaplaceRelease_iidRisk (n := n) q j ε δ hε hδ]


/-! ### Moving finite-sample bridge -/

/-- The finite iid risk identity remains valid along a moving sequence of
sample sizes and calibrated budgets.  The hypotheses separate the sampling
term from the release-noise term: after rescaling by `a`, the former is
assumed negligible and the latter is assumed to converge to `C`.  This is a
risk-transfer interface only; it does not provide a joint histogram limit or
privacy attainment. -/
theorem categoricalCountTruncatedLaplaceRelease_iidRisk_tendsto
    (q : CategoricalParameter d) (j : Fin d)
    (ε δ a : ℕ → ℝ) (C : ℝ)
    (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 < δ n)
    (hquery : Tendsto
      (fun n => a n * ((n : ℝ) * q.val j * (1 - q.val j)))
      atTop (𝓝 0))
    (hnoise : Tendsto
      (fun n => a n *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
          (dpTruncatedLaplaceRadius (ε n) (δ n))))
      atTop (𝓝 C)) :
    Tendsto
      (fun n => a n *
        (mechanismRisk
          (categoricalCountTruncatedLaplaceRelease (n := n) j (ε n) (δ n)
            (hε n) (hδ n))
          (iidLaw (categoricalLaw q) n)
          (fun z : ℝ => ENNReal.ofReal
            ((z - (n : ℝ) * q.val j) ^ 2))).toReal)
      atTop (𝓝 C) := by
  have heq (n : ℕ) :
      (mechanismRisk
        (categoricalCountTruncatedLaplaceRelease (n := n) j (ε n) (δ n)
          (hε n) (hδ n))
        (iidLaw (categoricalLaw q) n)
        (fun z : ℝ => ENNReal.ofReal
          ((z - (n : ℝ) * q.val j) ^ 2))).toReal =
        (n : ℝ) * q.val j * (1 - q.val j) +
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
            (dpTruncatedLaplaceRadius (ε n) (δ n))) := by
    have hjle : q.val j ≤ ∑ i, q.val i := by
      exact Finset.single_le_sum (fun i _ => (q.property.1 i).le)
        (Finset.mem_univ j)
    have hjlt : q.val j < 1 := lt_of_le_of_lt hjle q.property.2
    have hvar : 0 ≤ (n : ℝ) * q.val j * (1 - q.val j) := by
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (q.property.1 j).le)
        (sub_nonneg.mpr hjlt.le)
    have hnoise' : 0 ≤
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
          (dpTruncatedLaplaceRadius (ε n) (δ n))) :=
      integral_nonneg (fun x => sq_nonneg x)
    rw [categoricalCountTruncatedLaplaceRelease_iidRisk]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_ofReal hvar, ENNReal.toReal_ofReal hnoise']
  have hsum := hquery.add hnoise
  have hsum0 : Tendsto
      (fun n => a n * ((n : ℝ) * q.val j * (1 - q.val j)) +
        a n * (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
          (dpTruncatedLaplaceRadius (ε n) (δ n))))
      atTop (𝓝 C) := by
    simpa using hsum
  apply hsum0.congr'
  filter_upwards [] with n
  rw [heq]
  ring


/-! ### Normalized vector release -/

def categoricalCountVectorMeanTruncatedLaplaceRelease
    {d n : ℕ} (ε δ : Fin d → ℝ)
    (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j) :
    Mechanism (Option (Fin d)) (E d) n :=
  (categoricalCountVectorTruncatedLaplaceRelease (n := n)
    ε δ hε hδ).postprocess
    (fun z : E d => (n : ℝ)⁻¹ • z) (by fun_prop)

@[simp] theorem categoricalCountVectorMeanTruncatedLaplaceRelease_apply
    {d n : ℕ} (ε δ : Fin d → ℝ)
    (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalCountVectorMeanTruncatedLaplaceRelease (n := n) ε δ hε hδ).kernel S =
      ((categoricalCountVectorTruncatedLaplaceRelease (n := n)
        ε δ hε hδ).kernel S).map
        (fun z : E d => (n : ℝ)⁻¹ • z) := by
  exact Mechanism.postprocess_apply _ _ _ S

theorem categoricalCountVectorMeanTruncatedLaplaceRelease_iidRisk
    {d n : ℕ} (q : CategoricalParameter d) (ε δ : Fin d → ℝ)
    (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j) (hn : 0 < n) :
    mechanismRisk
      (categoricalCountVectorMeanTruncatedLaplaceRelease (n := n) ε δ hε hδ)
      (iidLaw (categoricalLaw q) n)
      (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) =
      ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
        (ENNReal.ofReal ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)) +
          ∑ j : Fin d, ENNReal.ofReal
            (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε j)
              (dpTruncatedLaplaceRadius (ε j) (δ j)))) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change mechanismRisk
      ((categoricalCountVectorTruncatedLaplaceRelease (n := n) ε δ hε hδ).postprocess
        (fun z : E d => (n : ℝ)⁻¹ • z) (by fun_prop))
      (iidLaw (categoricalLaw q) n)
      (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) = _
  rw [mechanismRisk_postprocess _ _ (by fun_prop) _ _ (by fun_prop)]
  have hfun :
      (fun z : E d => ENNReal.ofReal (‖(n : ℝ)⁻¹ • z - q.val‖ ^ 2)) =
        (fun z : E d => ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
          ENNReal.ofReal (‖z - (n : ℝ) • q.val‖ ^ 2)) := by
    funext z
    have hvec : (n : ℝ)⁻¹ • z - q.val =
        (n : ℝ)⁻¹ • (z - (n : ℝ) • q.val) := by
      rw [smul_sub, smul_smul]
      ring_nf
      rw [mul_inv_cancel₀ hn', one_smul]
    rw [hvec, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    rw [← ENNReal.ofReal_mul (sq_nonneg ((n : ℝ)⁻¹))]
    congr 1
    ring
  change mechanismRisk _ _ (fun z : E d => ENNReal.ofReal (‖(n : ℝ)⁻¹ • z - q.val‖ ^ 2)) = _
  rw [hfun, mechanismRisk_const_mul _ _ _ (by fun_prop)]
  rw [categoricalCountVectorTruncatedLaplaceRelease_iidRisk (n := n) q ε δ hε hδ]

/-! ### Moving-budget bridge for the joint vector risk -/

/-- The exact joint-vector risk identity can be transported along moving budgets
and arbitrary external normalizations.  The sampling and release-noise terms
are kept as separate hypotheses; this is a finite-dimensional risk-transfer
interface and does not assert a histogram efficiency or privacy-attainment
theorem. -/
theorem categoricalCountVectorMeanTruncatedLaplaceRelease_iidRisk_tendsto
    {d : ℕ} (q : CategoricalParameter d)
    (ε δ : ℕ → Fin d → ℝ) (a : ℕ → ℝ) (C : ℝ)
    (hε : ∀ n j, 0 < ε n j) (hδ : ∀ n j, 0 < δ n j)
    (hpos : ∀ᶠ n in atTop, 0 < n)
    (hquery : Tendsto
      (fun n => a n * (n : ℝ)⁻¹ ^ 2 *
        ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)))
      atTop (𝓝 0))
    (hnoise : Tendsto
      (fun n => a n * (n : ℝ)⁻¹ ^ 2 *
        ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))
      atTop (𝓝 C)) :
    Tendsto
      (fun n => a n *
        (mechanismRisk
          (categoricalCountVectorMeanTruncatedLaplaceRelease (n := n)
            (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (categoricalLaw q) n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2))).toReal)
      atTop (𝓝 C) := by
  have hsum := hquery.add hnoise
  have hsum' : Tendsto
      (fun n => a n * (n : ℝ)⁻¹ ^ 2 *
          ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)) +
        a n * (n : ℝ)⁻¹ ^ 2 *
          ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
            (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))
      atTop (𝓝 C) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [hpos] with n hn
  have hRisk := categoricalCountVectorMeanTruncatedLaplaceRelease_iidRisk
    (n := n) q (ε n) (δ n) (hε n) (hδ n) hn
  have hvar : 0 ≤ (n : ℝ) * Matrix.trace (categoricalCovariance q.val) := by
    exact mul_nonneg (by positivity)
      (categoricalCovariance_posDef q.val q.property.1 q.property.2).posSemidef.trace_nonneg
  have hnoise_toReal :
      (∑ j : Fin d, ENNReal.ofReal
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))).toReal =
        ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)) := by
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      exact ENNReal.toReal_ofReal (integral_nonneg (fun x => sq_nonneg x))
    · intro j hj
      exact ENNReal.ofReal_ne_top
  have hsum_ne_top :
      (∑ j : Fin d, ENNReal.ofReal
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) ≠ ⊤ := by
    classical
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ih⟩
  have hadd :
      (ENNReal.ofReal ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)) +
        ∑ j : Fin d, ENNReal.ofReal
          (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
            (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))).toReal =
        (n : ℝ) * Matrix.trace (categoricalCovariance q.val) +
          ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
            (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)) := by
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hsum_ne_top,
      ENNReal.toReal_ofReal hvar, hnoise_toReal]
  rw [hRisk]
  rw [ENNReal.toReal_mul, hadd,
    ENNReal.toReal_ofReal (sq_nonneg (n : ℝ)⁻¹)]
  ring

end FormalDP
