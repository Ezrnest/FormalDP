import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.VectorTruncatedLaplaceMinimax

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / VectorTruncatedLaplaceSamplingEndpoint

This file records the finite-alphabet sampling-scale endpoint that follows
from the explicit vector release.  The sample-size scale is fixed to `a n = n`;
the sampling and release-noise limits are separate assumptions, and the exact
finite-product approximate-DP budget remains visible.  This is a singleton
sequence upper bound and does not assert a full sampling-efficiency theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

/-! The nonbaseline covariance trace is uniformly bounded on the open
simplex.  This elementary envelope is what permits the singleton endpoint
below to be lifted to a finite parameter window without introducing a
parameter-dependent mechanism. -/

theorem categoricalCovariance_trace_le_one
    {d : ℕ} (q : CategoricalParameter d) :
    Matrix.trace (categoricalCovariance q.val) ≤ 1 := by
  rw [categoricalCovariance, Matrix.trace_sub, Matrix.trace_diagonal,
    Matrix.trace_vecMulVec]
  simp only [dotProduct]
  have hsq : 0 ≤ ∑ i : Fin d, q.val i * q.val i := by
    exact Finset.sum_nonneg (fun i hi => mul_self_nonneg (q.val i))
  have hsum : ∑ i : Fin d, q.val i < 1 := q.property.2
  linarith

/-! ## Sampling-scale singleton upper bound -/

/--
At the sampling scale `a n = n`, the normalized categorical vector release
has singleton approximate-DP minimax limsup bounded by the covariance trace
plus the limiting release-noise energy.  The exact finite-product certificate
is `(approxDPBudgetFin d (ε n) (δ n)).1, (approxDPBudgetFin d (ε n) (δ n)).2`.

The displayed sampling-limit hypothesis is written in the same normalized
form as the finite risk identity.  Thus its limit is explicitly the
categorical covariance trace rather than an implicit cancellation.  This
statement is only a concrete sequence upper bound on `{q}`.
-/
theorem categoricalCountVectorMeanTruncatedLaplaceRelease_approxDP_minimax_limsup_le_of_sampling
    {d : ℕ} (q : CategoricalParameter d)
    (ε δ : ℕ → Fin d → ℝ) (C : ℝ)
    (hε : ∀ n j, 0 < ε n j) (hδ : ∀ n j, 0 < δ n j)
    (hδhalf : ∀ n j, δ n j ≤ 1 / 2)
    (hpos : ∀ᶠ n in atTop, 0 < n)
    (hquery : Tendsto
      (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹ ^ 2 *
        ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)))
      atTop (𝓝 (Matrix.trace (categoricalCovariance q.val))))
    (hnoise : Tendsto
      (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹ ^ 2 *
        ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))
      atTop (𝓝 C)) :
    limsup (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      approxDPMinimaxRisk
        (fun q : CategoricalParameter d => categoricalLaw q)
        (fun q : CategoricalParameter d => q.val) n
        (approxDPBudgetFin d (ε n) (δ n)).1
        (approxDPBudgetFin d (ε n) (δ n)).2
        (ContinuousLinearMap.id ℝ (E d))
        ({q} : Set (CategoricalParameter d))) atTop ≤
      ENNReal.ofReal (Matrix.trace (categoricalCovariance q.val) + C) := by
  let P : CategoricalParameter d → Measure (Option (Fin d)) :=
    fun q => categoricalLaw q
  let T : ℕ → Set (CategoricalParameter d) :=
    fun _ => ({q} : Set (CategoricalParameter d))
  let M : ∀ n : ℕ, Mechanism (Option (Fin d)) (E d) n := fun n =>
    categoricalCountVectorMeanTruncatedLaplaceRelease (n := n)
      (ε n) (δ n) (hε n) (hδ n)
  have hM : ∀ n, IsApproxDP (M n)
      (approxDPBudgetFin d (ε n) (δ n)).1
      (approxDPBudgetFin d (ε n) (δ n)).2 := by
    intro n
    dsimp [M]
    exact IsApproxDP.postprocess _
      (isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_delta_le_half
        (ε n) (δ n) (hε n) (hδ n) (hδhalf n))
      (fun z : E d => (n : ℝ)⁻¹ • z) (by fun_prop)
  have hupper := approxDP_mechanismSequence_risk_limsup_upperBound
    P (fun q : CategoricalParameter d => q.val)
      (fun n => (approxDPBudgetFin d (ε n) (δ n)).1)
      (fun n => (approxDPBudgetFin d (ε n) (δ n)).2)
      (ContinuousLinearMap.id ℝ (E d)) T (fun n : ℕ => (n : ℝ)) M hM
      (fun _ : ℕ => fun z : E d => z)
      (fun _ => measurable_id)
  apply hupper.trans
  have hWorstEq (n : ℕ) :
      mechanismWorstCaseRisk P (fun q : CategoricalParameter d => q.val)
          (M n) (fun z : E d => z) (ContinuousLinearMap.id ℝ (E d)) (T n) =
        mechanismRisk (M n) (iidLaw (categoricalLaw q) n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) := by
    unfold mechanismWorstCaseRisk
    apply le_antisymm
    · apply iSup_le
      intro u
      have hu : u.val = q := Set.mem_singleton_iff.mp u.property
      rw [hu]
      rw [show (fun z : E d => quadraticLoss (ContinuousLinearMap.id ℝ (E d))
          q.val ((fun z : E d => z) z)) =
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) by
            funext z
            simp only [quadraticLoss, ContinuousLinearMap.id_apply]
            rw [real_inner_self_eq_norm_sq]]
    · have hle := le_iSup (fun u : T n =>
        mechanismRisk (M n) (iidLaw (P u.val) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E d))
            u.val ((fun z : E d => z) z))) ⟨q, by simp [T]⟩
      simpa [P, quadraticLoss, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq] using hle
  have hRiskFinite : ∀ᶠ n in atTop,
      (mechanismRisk (M n) (iidLaw (categoricalLaw q) n)
        (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2))) ≠ ⊤ := by
    filter_upwards [hpos] with n hn
    rw [show M n = categoricalCountVectorMeanTruncatedLaplaceRelease
      (n := n) (ε n) (δ n) (hε n) (hδ n) by rfl]
    rw [categoricalCountVectorMeanTruncatedLaplaceRelease_iidRisk
      (n := n) q (ε n) (δ n) (hε n) (hδ n) hn]
    apply ENNReal.mul_ne_top
    · exact ENNReal.ofReal_ne_top
    · apply ENNReal.add_ne_top.mpr
      constructor
      · exact ENNReal.ofReal_ne_top
      · apply ENNReal.sum_ne_top.mpr
        intro j hj
        exact ENNReal.ofReal_ne_top
  have hrisk : Tendsto
      (fun n : ℕ => (n : ℝ) *
        (mechanismRisk
          (categoricalCountVectorMeanTruncatedLaplaceRelease (n := n)
            (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (categoricalLaw q) n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2))).toReal)
      atTop (𝓝 (Matrix.trace (categoricalCovariance q.val) + C)) := by
    have hsum := hquery.add hnoise
    have hsum' : Tendsto
        (fun n : ℕ =>
          (n : ℝ) * (n : ℝ)⁻¹ ^ 2 *
              ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)) +
            (n : ℝ) * (n : ℝ)⁻¹ ^ 2 *
              ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
                (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))
        atTop (𝓝 (Matrix.trace (categoricalCovariance q.val) + C)) := by
      simpa using hsum
    apply hsum'.congr'
    filter_upwards [hpos] with n hn
    have hRisk := categoricalCountVectorMeanTruncatedLaplaceRelease_iidRisk
      (n := n) q (ε n) (δ n) (hε n) (hδ n) hn
    have htrace : 0 ≤ Matrix.trace (categoricalCovariance q.val) := by
      exact (categoricalCovariance_posDef q.val q.property.1 q.property.2).posSemidef.trace_nonneg
    have hvar : 0 ≤ (n : ℝ) * Matrix.trace (categoricalCovariance q.val) := by
      exact mul_nonneg (by positivity) htrace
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
  have hright :
      limsup (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
        mechanismWorstCaseRisk P (fun q : CategoricalParameter d => q.val)
          (M n) (fun z : E d => z) (ContinuousLinearMap.id ℝ (E d)) (T n)) atTop =
      ENNReal.ofReal (Matrix.trace (categoricalCovariance q.val) + C) := by
    have heq :
        (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
          mechanismWorstCaseRisk P (fun q : CategoricalParameter d => q.val)
            (M n) (fun z : E d => z) (ContinuousLinearMap.id ℝ (E d)) (T n)) =ᶠ[atTop]
        (fun n => ENNReal.ofReal (n : ℝ) * ENNReal.ofReal
            (mechanismRisk (M n) (iidLaw (categoricalLaw q) n)
              (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2))).toReal) := by
      filter_upwards [hRiskFinite] with n hn
      rw [hWorstEq n, ENNReal.ofReal_toReal hn]
    rw [limsup_congr heq]
    exact limsup_ofReal_mul_ofReal_eq_of_tendsto
      (fun n : ℕ => (n : ℝ))
      (fun n =>
        (mechanismRisk (M n) (iidLaw (categoricalLaw q) n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2))).toReal)
      (Matrix.trace (categoricalCovariance q.val) + C)
      (fun _ => Nat.cast_nonneg _)
      (by simpa [M] using hrisk)
  exact (le_of_eq (by simpa [P, T] using hright))

/-! ## Finite-window sampling upper bound -/

/--
The singleton sampling endpoint extends to a finite parameter window once a
uniform envelope for the categorical sampling trace is supplied.  The
release mechanism is shared by the whole window, while the trace envelope and
the release-noise limit are kept as separate hypotheses.  In particular, the
statement is a uniform upper bound for this explicit mechanism sequence; it
does not identify a minimax limit or assert privacy attainment.
-/
theorem categoricalCountVectorMeanTruncatedLaplaceRelease_approxDP_minimax_limsup_le_of_finite_window
    {d : ℕ} (H : Finset (CategoricalParameter d))
    (ε δ : ℕ → Fin d → ℝ) (Cs Cn : ℝ)
    (hε : ∀ n j, 0 < ε n j) (hδ : ∀ n j, 0 < δ n j)
    (hδhalf : ∀ n j, δ n j ≤ 1 / 2)
    (hpos : ∀ᶠ n in atTop, 0 < n)
    (hCs : 0 ≤ Cs) (hCn : 0 ≤ Cn)
    (htrace : ∀ q ∈ H,
      Matrix.trace (categoricalCovariance q.val) ≤ Cs)
    (hquery : Tendsto
      (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹ ^ 2 *
        ((n : ℝ) * Cs))
      atTop (𝓝 Cs))
    (hnoise : Tendsto
      (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹ ^ 2 *
        ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))
      atTop (𝓝 Cn)) :
    limsup (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      approxDPMinimaxRisk
        (fun q : CategoricalParameter d => categoricalLaw q)
        (fun q : CategoricalParameter d => q.val) n
        (approxDPBudgetFin d (ε n) (δ n)).1
        (approxDPBudgetFin d (ε n) (δ n)).2
        (ContinuousLinearMap.id ℝ (E d))
        (H : Set (CategoricalParameter d))) atTop ≤
      ENNReal.ofReal (Cs + Cn) := by
  let P : CategoricalParameter d → Measure (Option (Fin d)) :=
    fun q => categoricalLaw q
  let T : ℕ → Set (CategoricalParameter d) := fun _ =>
    (H : Set (CategoricalParameter d))
  let M : ∀ n : ℕ, Mechanism (Option (Fin d)) (E d) n := fun n =>
    categoricalCountVectorMeanTruncatedLaplaceRelease (n := n)
      (ε n) (δ n) (hε n) (hδ n)
  have hM : ∀ n, IsApproxDP (M n)
      (approxDPBudgetFin d (ε n) (δ n)).1
      (approxDPBudgetFin d (ε n) (δ n)).2 := by
    intro n
    dsimp [M]
    exact IsApproxDP.postprocess _
      (isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_delta_le_half
        (ε n) (δ n) (hε n) (hδ n) (hδhalf n))
      (fun z : E d => (n : ℝ)⁻¹ • z) (by fun_prop)
  have hupper := approxDP_mechanismSequence_risk_limsup_upperBound
    P (fun q : CategoricalParameter d => q.val)
      (fun n => (approxDPBudgetFin d (ε n) (δ n)).1)
      (fun n => (approxDPBudgetFin d (ε n) (δ n)).2)
      (ContinuousLinearMap.id ℝ (E d)) T (fun n => (n : ℝ)) M hM
      (fun _ : ℕ => fun z : E d => z)
      (fun _ => measurable_id)
  apply hupper.trans
  let noise : ℕ → ℝ := fun n =>
    ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
      (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))
  have hnoise' : Tendsto
      (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹ ^ 2 * noise n)
      atTop (𝓝 Cn) := by
    simpa [noise] using hnoise
  have hnoise_nonneg : ∀ n : ℕ, 0 ≤ noise n := by
    intro n
    dsimp [noise]
    exact Finset.sum_nonneg (fun j hj =>
      integral_nonneg (fun x => sq_nonneg x))
  have hpoint : Filter.Eventually (fun n : ℕ =>
      ENNReal.ofReal (n : ℝ) *
          mechanismWorstCaseRisk P (fun q : CategoricalParameter d => q.val)
            (M n) (fun z : E d => z) (ContinuousLinearMap.id ℝ (E d)) (T n) ≤
        ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * Cs)) +
          ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹ ^ 2 * noise n)) (atTop : Filter ℕ) := by
    filter_upwards [hpos] with n hn
    have hWorst :
        mechanismWorstCaseRisk P (fun q : CategoricalParameter d => q.val)
            (M n) (fun z : E d => z) (ContinuousLinearMap.id ℝ (E d)) (T n) ≤
          ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * Cs)) +
            ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 * noise n) := by
      unfold mechanismWorstCaseRisk
      apply iSup_le
      intro u
      dsimp [P]
      simp only [quadraticLoss, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq]
      have hqtrace :
          Matrix.trace (categoricalCovariance u.val.val) ≤ Cs := by
        exact htrace u.val u.property
      have hnoise_sum :
          (∑ j : Fin d, ENNReal.ofReal
            (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
              (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) =
            ENNReal.ofReal (noise n) := by
        dsimp [noise]
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro j hj
        exact integral_nonneg (fun x => sq_nonneg x)
      rw [show M n = categoricalCountVectorMeanTruncatedLaplaceRelease
        (n := n) (ε n) (δ n) (hε n) (hδ n) by rfl]
      rw [categoricalCountVectorMeanTruncatedLaplaceRelease_iidRisk
        (n := n) u.val (ε n) (δ n) (hε n) (hδ n) hn]
      rw [hnoise_sum]
      have hsampling_mono :
          ENNReal.ofReal ((n : ℝ) * Matrix.trace (categoricalCovariance u.val.val)) ≤
            ENNReal.ofReal ((n : ℝ) * Cs) := by
        apply ENNReal.ofReal_mono
        exact mul_le_mul_of_nonneg_left hqtrace (by positivity)
      calc
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
              (ENNReal.ofReal ((n : ℝ) * Matrix.trace (categoricalCovariance u.val.val)) +
                ENNReal.ofReal (noise n)) ≤
            ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
              (ENNReal.ofReal ((n : ℝ) * Cs) + ENNReal.ofReal (noise n)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_left hsampling_mono _) (by positivity)
        _ = ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * Cs)) +
              ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 * noise n) := by
          rw [mul_add, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
    calc
      ENNReal.ofReal (n : ℝ) *
          mechanismWorstCaseRisk P (fun q : CategoricalParameter d => q.val)
            (M n) (fun z : E d => z) (ContinuousLinearMap.id ℝ (E d)) (T n) ≤
          ENNReal.ofReal (n : ℝ) *
            (ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * Cs)) +
              ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2 * noise n)) :=
        mul_le_mul_of_nonneg_left hWorst (by positivity)
      _ = ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * Cs)) +
            ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹ ^ 2 * noise n) := by
        rw [mul_add, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1 <;> ring_nf
  have hlim : Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * Cs)) +
          ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹ ^ 2 * noise n))
      atTop (𝓝 (ENNReal.ofReal (Cs + Cn))) := by
    have hq' : Tendsto
        (fun n : ℕ => ENNReal.ofReal
          ((n : ℝ) * (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * Cs)))
        atTop (𝓝 (ENNReal.ofReal Cs)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hquery
    have hn' : Tendsto
        (fun n : ℕ => ENNReal.ofReal
          ((n : ℝ) * (n : ℝ)⁻¹ ^ 2 * noise n))
        atTop (𝓝 (ENNReal.ofReal Cn)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hnoise'
    rw [ENNReal.ofReal_add hCs hCn]
    exact hq'.add hn'
  have hlimsup :
      limsup (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
          mechanismWorstCaseRisk P (fun q : CategoricalParameter d => q.val)
            (M n) (fun z : E d => z) (ContinuousLinearMap.id ℝ (E d)) (T n)) atTop ≤
        limsup (fun n : ℕ =>
          ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * Cs)) +
            ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹ ^ 2 * noise n)) atTop := by
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    exact hpoint
  exact hlimsup.trans (le_of_eq hlim.limsup_eq)

end FormalDP
