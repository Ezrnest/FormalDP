import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import FormalDP.Analysis.Lp
import FormalDP.Probability.Poisson
import FormalDP.Statistics.Scores.Basic
import FormalDP.Statistics.DQM.Basic

/-!
# Poisson mean score and quadratic-mean differentiation

The actual Poisson law, its centered L2 score, Fisher information and absolute
score moment, exact Hellinger geometry and L2 differentiation on the positive
mean domain, with the full DQM and C1 density-score interfaces.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology
namespace FormalDP

/-- Counting-measure density of the Poisson mean model on its positive domain. -/
def poissonMeanDensity (ν : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-ν)*ν^n/(n.factorial : ℝ)

theorem poissonMeanDensity_eq_mass (r : ℝ≥0) (n : ℕ) :
    poissonMeanDensity r n = (poissonMeasure r).real {n} :=
  (poissonMeasure_real_singleton r n).symm

/-- The counting density is exactly the actual observation law. -/
theorem poissonMeanDensity_law (r : ℝ≥0) :
    Measure.count.withDensity (fun n => ENNReal.ofReal (poissonMeanDensity r n)) =
      poissonMeasure r := by
  rw [count_withDensity]
  rfl

/-- Scalar mean score, before its canonical one-dimensional embedding. -/
def poissonMeanScoreValue (r : ℝ≥0) (n : ℕ) : ℝ := ((n : ℝ)-(r : ℝ))/(r : ℝ)

theorem poissonMeanScoreValue_memLp (r : ℝ≥0) :
    MemLp (poissonMeanScoreValue r) 2 (poissonMeasure r) := by
  have hh := ((poisson_memLp_two r).sub (memLp_const (r : ℝ))).const_smul (r : ℝ)⁻¹
  exact MemLp.ae_eq (Filter.Eventually.of_forall fun n => by
    simp [poissonMeanScoreValue, div_eq_mul_inv, mul_comm]) hh

theorem poissonMeanScoreValue_centered (r : ℝ≥0) :
    (∫ n, poissonMeanScoreValue r n ∂poissonMeasure r) = 0 := by
  unfold poissonMeanScoreValue
  rw [integral_div, integral_sub (poisson_integrable_id r) (integrable_const _), poisson_integral_id]
  simp

theorem poissonMeanScoreValue_secondMoment {r : ℝ≥0} (hr : 0 < r) :
    (∫ n, (poissonMeanScoreValue r n)^2 ∂poissonMeasure r) = (r : ℝ)⁻¹ := by
  simp only [poissonMeanScoreValue, div_pow]
  rw [integral_div, poisson_integral_centered_sq]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem poissonMeanScoreValue_absMean {r : ℝ≥0} (hr : 0 < r) :
    (∫ n, |poissonMeanScoreValue r n| ∂poissonMeasure r) =
      2*(poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
  simp only [poissonMeanScoreValue, abs_div, abs_of_nonneg r.coe_nonneg]
  rw [integral_div, poisson_integral_centered_abs]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

/-- Score pairing equals the discrete derivative of a test statistic. -/
theorem poissonMeanScoreValue_stein {r : ℝ≥0} (hr : 0 < r) {f : ℕ → ℝ}
    (hf : Integrable f (poissonMeasure r))
    (hs : Integrable (fun n => f (n+1)) (poissonMeasure r)) :
    (∫ n, poissonMeanScoreValue r n*f n ∂poissonMeasure r) =
      ∫ n, f (n+1)-f n ∂poissonMeasure r := by
  have he (n : ℕ) : poissonMeanScoreValue r n*f n = ((n : ℝ)-(r : ℝ))*f n/(r : ℝ) := by
    unfold poissonMeanScoreValue
    ring
  simp_rw [he]
  rw [integral_div, poisson_stein r hf hs]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  exact mul_div_cancel_left₀ _ hr'

/-- The mean score as an actual centered L2 vector on the count space. -/
def poissonMeanScore (r : ℝ≥0) : Score (poissonMeasure r) 1 where
  toFun n := poissonMeanScoreValue r n • EuclideanSpace.basisFun (Fin 1) ℝ 0
  memLp := by
    let T : ℝ →L[ℝ] E 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    exact (poissonMeanScoreValue_memLp r).continuousLinearMap_comp T
  centered := by
    rw [integral_smul_const, poissonMeanScoreValue_centered, zero_smul]

theorem poissonMeanScore_apply (r : ℝ≥0) (n : ℕ) :
    (poissonMeanScore r).toFun n 0 = poissonMeanScoreValue r n := by
  simp [poissonMeanScore, EuclideanSpace.basisFun_apply]

theorem poissonMeanScore_fisher {r : ℝ≥0} (hr : 0 < r) :
    fisherInformation (poissonMeanScore r) = (r : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (E 1) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (by simp only [map_smul, ContinuousLinearMap.adjoint_id])
  intro h
  rw [fisherInformation_quadratic]
  have he (n : ℕ) : ⟪(poissonMeanScore r).toFun n, h⟫ = poissonMeanScoreValue r n*h 0 := by
    simp [poissonMeanScore, inner_smul_left, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp_rw [he, mul_pow]
  rw [integral_mul_const, poissonMeanScoreValue_secondMoment hr]
  simp [PiLp.inner_apply, pow_two, mul_comm, mul_left_comm]

theorem poissonMeanScore_fisher_posDef {r : ℝ≥0} (hr : 0 < r) :
    (operatorMatrix 1 (fisherInformation (poissonMeanScore r))).PosDef := by
  rw [poissonMeanScore_fisher hr, map_smul]
  have hi : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  rw [hi]
  exact Matrix.PosDef.one.smul (inv_pos.mpr (by exact_mod_cast hr))

/-- The actual density derivative equals density times the scalar score. -/
theorem poissonMeanDensity_hasDerivAt {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    HasDerivAt (fun ν : ℝ => poissonMeanDensity ν n)
      (poissonMeanDensity r n*poissonMeanScoreValue r n) (r : ℝ) := by
  have hd := (((hasDerivAt_id (r : ℝ)).neg.exp).mul ((hasDerivAt_id (r : ℝ)).pow n)).div_const
    (n.factorial : ℝ)
  convert! hd using 1
  simp only [poissonMeanDensity, poissonMeanScoreValue, Pi.pow_apply, Pi.neg_apply, id_eq]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  cases n with
  | zero => simp [hr']
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    field_simp
    ring

/-- Winsorized count statistic before diameter normalization. -/
def poissonClippedCount (a b : ℝ) (n : ℕ) : ℝ := min (max ((n : ℝ)-a) 0) (b-a)

theorem poissonClippedCount_bounds {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    0 ≤ poissonClippedCount a b n ∧ poissonClippedCount a b n ≤ b-a :=
  ⟨le_min (le_max_right _ _) (sub_nonneg.mpr hab), min_le_right _ _⟩

theorem poissonClippedCount_memLp (r : ℝ≥0) {a b : ℝ} (hab : a ≤ b) :
    MemLp (poissonClippedCount a b) 2 (poissonMeasure r) :=
  MemLp.of_bound (by fun_prop) (b-a) (Filter.Eventually.of_forall fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (poissonClippedCount_bounds hab n).1]
    exact (poissonClippedCount_bounds hab n).2)

theorem poissonClippedCount_shift_integrable (r : ℝ≥0) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun n => poissonClippedCount a b (n+1)) (poissonMeasure r) :=
  Integrable.of_bound (by fun_prop) (b-a) (Filter.Eventually.of_forall fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (poissonClippedCount_bounds hab (n+1)).1]
    exact (poissonClippedCount_bounds hab (n+1)).2)

/-- Pointwise tail decomposition, valid at both clipping thresholds. -/
theorem poissonClippedCount_eq_tails {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    poissonClippedCount a b n = (n : ℝ)-a+max (a-(n : ℝ)) 0-max ((n : ℝ)-b) 0 := by
  unfold poissonClippedCount
  by_cases hna : (n : ℝ) ≤ a
  · rw [max_eq_right (by linarith : (n : ℝ)-a ≤ 0), min_eq_left (sub_nonneg.mpr hab),
      max_eq_left (by linarith : 0 ≤ a-(n : ℝ)), max_eq_right (by linarith : (n : ℝ)-b ≤ 0)]
    ring
  · by_cases hnb : (n : ℝ) ≤ b
    · rw [max_eq_left (by linarith : 0 ≤ (n : ℝ)-a), min_eq_left (by linarith : (n : ℝ)-a ≤ b-a),
        max_eq_right (by linarith : a-(n : ℝ) ≤ 0), max_eq_right (by linarith : (n : ℝ)-b ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ (n : ℝ)-a), min_eq_right (by linarith : b-a ≤ (n : ℝ)-a),
        max_eq_right (by linarith : a-(n : ℝ) ≤ 0), max_eq_left (by linarith : 0 ≤ (n : ℝ)-b)]
      ring

theorem poissonClippedCount_mean (r : ℝ≥0) {a b : ℝ} (hab : a ≤ b) :
    (∫ n, poissonClippedCount a b n ∂poissonMeasure r) =
      (r : ℝ)-a+poissonLowerTail r a-poissonUpperTail r b := by
  simp_rw [poissonClippedCount_eq_tails hab]
  have hi : Integrable (fun n : ℕ => (n : ℝ)-a+max (a-(n : ℝ)) 0) (poissonMeasure r) :=
    ((poisson_integrable_id r).sub (integrable_const a)).add (poissonLowerTail_integrable r a)
  have hj : Integrable (fun n : ℕ => (n : ℝ)-a) (poissonMeasure r) :=
    (poisson_integrable_id r).sub (integrable_const a)
  rw [integral_sub hi (poissonUpperTail_integrable r b),
    integral_add hj (poissonLowerTail_integrable r a),
    integral_sub (poisson_integrable_id r) (integrable_const a), poisson_integral_id,
    ← poissonLowerTail_eq_integral]
  simp [poissonUpperTail, radialExcess]

/-- A pointwise quadratic identity underlying the exact variance correction. -/
theorem poissonClippedCount_quadratic {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ((n : ℝ)-a)*poissonClippedCount a b n-(poissonClippedCount a b n)^2 =
      (b-a)*max ((n : ℝ)-b) 0 := by
  unfold poissonClippedCount
  by_cases hna : (n : ℝ) ≤ a
  · rw [max_eq_right (by linarith : (n : ℝ)-a ≤ 0), min_eq_left (sub_nonneg.mpr hab),
      max_eq_right (by linarith : (n : ℝ)-b ≤ 0)]
    ring
  · by_cases hnb : (n : ℝ) ≤ b
    · rw [max_eq_left (by linarith : 0 ≤ (n : ℝ)-a), min_eq_left (by linarith : (n : ℝ)-a ≤ b-a),
        max_eq_right (by linarith : (n : ℝ)-b ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ (n : ℝ)-a), min_eq_right (by linarith : b-a ≤ (n : ℝ)-a),
        max_eq_left (by linarith : 0 ≤ (n : ℝ)-b)]
      ring

/-- Under balanced tails, the actual Poisson Stein increment and variance
satisfy ν E[G(X+1)−G(X)] − Var(G) = (b−a)q. -/
theorem poissonClippedCount_variance_balance (r : ℝ≥0) {a b q : ℝ} (hab : a ≤ b)
    (hL : poissonLowerTail r a = q) (hU : poissonUpperTail r b = q) :
    (r : ℝ)*(∫ n, poissonClippedCount a b (n+1)-poissonClippedCount a b n ∂poissonMeasure r) -
      variance (poissonClippedCount a b) (poissonMeasure r) = (b-a)*q := by
  let G := poissonClippedCount a b
  have hG := poissonClippedCount_memLp r hab
  have hi := hG.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hmean : (∫ n, G n ∂poissonMeasure r) = (r : ℝ)-a := by
    dsimp [G]
    rw [poissonClippedCount_mean r hab, hL, hU]
    ring
  have he (n : ℕ) : ((n : ℝ)-(r : ℝ))*G n =
      (G n)^2+(a-(r : ℝ))*G n+(b-a)*max ((n : ℝ)-b) 0 := by
    have hh := poissonClippedCount_quadratic hab n
    dsimp [G]
    nlinarith
  rw [← poisson_stein r hi (poissonClippedCount_shift_integrable r hab), variance_eq_sub hG]
  have hsq : poissonClippedCount a b ^ 2 = fun n => (G n)^2 := rfl
  rw [hsq, show (fun n : ℕ => ((n : ℝ)-(r : ℝ))*poissonClippedCount a b n) = _ from funext he]
  have hsum : Integrable (fun n => (G n)^2+(a-(r : ℝ))*G n) (poissonMeasure r) :=
    hG.integrable_sq.add (hi.const_mul _)
  rw [integral_add hsum ((poissonUpperTail_integrable r b).const_mul (b-a)),
    integral_add hG.integrable_sq (hi.const_mul (a-(r : ℝ))), integral_const_mul, integral_const_mul,
    hmean]
  have htail : (∫ n : ℕ, max ((n : ℝ) - b) 0 ∂poissonMeasure r) = q := hU
  rw [htail]
  ring

/-- Balanced clipping controls pairing with every [0,1]-valued competitor,
not merely other clipped counts. -/
theorem poissonClippedCount_pairing_le (r : ℝ≥0) {a b q : ℝ} (hab : a ≤ b)
    (hL : poissonLowerTail r a = q) (hU : poissonUpperTail r b = q)
    {f : ℕ → ℝ} (hf : MemLp f 2 (poissonMeasure r))
    (hf01 : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    (∫ n : ℕ, ((n : ℝ)-(r : ℝ))*f n ∂poissonMeasure r) ≤
      covariance (poissonClippedCount a b) f (poissonMeasure r)+q := by
  let G := poissonClippedCount a b
  have hG := poissonClippedCount_memLp r hab
  have hi := (poisson_memLp_two r).sub (memLp_const (r : ℝ)) |>.integrable_mul hf
  have hj : Integrable (fun n => (G n-((r : ℝ)-a))*f n) (poissonMeasure r) :=
    (hG.sub (memLp_const ((r : ℝ)-a))).integrable_mul hf
  have hp : (∫ n : ℕ, ((n : ℝ)-(r : ℝ))*f n ∂poissonMeasure r) ≤
      ∫ n : ℕ, (G n-((r : ℝ)-a))*f n+max ((n : ℝ)-b) 0 ∂poissonMeasure r := by
    apply integral_mono hi (hj.add (poissonUpperTail_integrable r b))
    intro n
    have he := poissonClippedCount_eq_tails hab n
    have hl := mul_nonneg (le_max_right (a-(n : ℝ)) 0) (hf01 n).1
    have hu := mul_le_mul_of_nonneg_left (hf01 n).2 (le_max_right ((n : ℝ)-b) 0)
    dsimp [G]
    have he' := congrArg (fun x => x*f n) he
    nlinarith only [he', hl, hu]
  rw [integral_add hj (poissonUpperTail_integrable r b)] at hp
  have hmean : (∫ n, G n ∂poissonMeasure r) = (r : ℝ)-a := by
    rw [poissonClippedCount_mean r hab, hL, hU]
    ring
  have he : (∫ n, (G n-((r : ℝ)-a))*f n ∂poissonMeasure r) =
      covariance G f (poissonMeasure r) := by
    have hfun : (fun n => (G n-((r : ℝ)-a))*f n) =
        (fun n => G n*f n-((r : ℝ)-a)*f n) := by funext n; ring
    rw [hfun]
    have hgf : Integrable (fun n => G n*f n) (poissonMeasure r) := hG.integrable_mul hf
    rw [integral_sub hgf ((hf.integrable (by norm_num)).const_mul ((r : ℝ)-a)),
      integral_const_mul, covariance_eq_sub hG hf, hmean]
    rfl
  rw [he] at hp
  change _ ≤ covariance G f (poissonMeasure r)+poissonUpperTail r b at hp
  rwa [hU] at hp

/-- Expanding count clipping converges pointwise to the original count. -/
theorem poissonClippedCount_tendsto_id (a b : ℕ → ℝ) (hab : ∀ n, a n ≤ b n)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop atTop) (k : ℕ) :
    Tendsto (fun n => poissonClippedCount (a n) (b n) k) atTop (𝓝 (k : ℝ)) := by
  have hh : Tendsto (fun n => max ((k : ℝ)-a n) 0) atTop (𝓝 (k : ℝ)) := by
    simpa only [sub_zero, max_eq_left (Nat.cast_nonneg k)] using ((tendsto_const_nhds (x := (k : ℝ))).sub ha).max (tendsto_const_nhds (x := (0 : ℝ)))
  apply hh.congr'
  filter_upwards [hb.eventually (eventually_ge_atTop (k : ℝ))] with n hn
  exact (min_eq_left (max_le (by linarith) (sub_nonneg.mpr (hab n)))).symm

/-- The actual mean Stein increment tends to one for expanding clipping. -/
theorem poissonClippedCount_increment_tendsto_one {r : ℝ≥0} (hr : 0 < r)
    (a b : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ∫ k, poissonClippedCount (a n) (b n) (k+1)-
      poissonClippedCount (a n) (b n) k ∂poissonMeasure r) atTop (𝓝 1) := by
  have hbound n k : poissonClippedCount (a n) (b n) k ≤ (k : ℝ) := by
    apply le_trans (min_le_left _ _)
    exact max_le (by linarith [ha0 n]) (Nat.cast_nonneg k)
  have hprod : Integrable (fun k : ℕ => |poissonMeanScoreValue r k| *(k : ℝ)) (poissonMeasure r) := by
    convert! (poissonMeanScoreValue_memLp r).norm.integrable_mul (poisson_memLp_two r) using 1
  have hlim : Tendsto (fun n => ∫ k, poissonMeanScoreValue r k*poissonClippedCount (a n) (b n) k
      ∂poissonMeasure r) atTop (𝓝 (∫ k : ℕ, poissonMeanScoreValue r k*(k : ℝ) ∂poissonMeasure r)) := by
    apply tendsto_integral_of_dominated_convergence (fun k : ℕ => |poissonMeanScoreValue r k| *(k : ℝ))
    · intro n
      exact ((poissonMeanScoreValue_memLp r).integrable_mul (poissonClippedCount_memLp r (hab n))).aestronglyMeasurable
    · exact hprod
    · intro n
      exact Eventually.of_forall fun k => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (poissonClippedCount_bounds (hab n) k).1]
        exact mul_le_mul_of_nonneg_left (hbound n k) (abs_nonneg _)
    · exact Eventually.of_forall fun k => tendsto_const_nhds.mul (poissonClippedCount_tendsto_id a b hab ha hb k)
  have hmean : (∫ k : ℕ, poissonMeanScoreValue r k*(k : ℝ) ∂poissonMeasure r) = 1 := by
    rw [poissonMeanScoreValue_stein hr (poisson_integrable_id r)
      (by simpa using (poisson_integrable_id r).add (integrable_const 1))]
    simp
  rw [hmean] at hlim
  apply hlim.congr
  intro n
  exact poissonMeanScoreValue_stein hr ((poissonClippedCount_memLp r (hab n)).integrable (by norm_num))
    (poissonClippedCount_shift_integrable r (hab n))

/-- Collapsing clipping preserves the score-weighted threshold limit even
when the mean is an atom: the score at that atom is zero. -/
theorem poissonClippedCount_scorePairing_tendsto_mass {r : ℝ≥0} (hr : 0 < r)
    (a b : ℕ → ℝ) (hab : ∀ n, a n < b n)
    (ha : Tendsto a atTop (𝓝 (r : ℝ))) (hb : Tendsto b atTop (𝓝 (r : ℝ))) :
    Tendsto (fun n => ∫ k, poissonMeanScoreValue r k*
      (poissonClippedCount (a n) (b n) k/(b n-a n)) ∂poissonMeasure r) atTop
      (𝓝 ((poissonMeasure r).real {⌊(r : ℝ)⌋₊})) := by
  let f : ℕ → ℝ := fun k => poissonMeanScoreValue r k*(if (r : ℝ) < (k : ℝ) then 1 else 0)
  have hpoint k : Tendsto (fun n => poissonMeanScoreValue r k*
      (poissonClippedCount (a n) (b n) k/(b n-a n))) atTop (𝓝 (f k)) := by
    rcases lt_trichotomy (k : ℝ) (r : ℝ) with hk | hk | hk
    · apply tendsto_const_nhds.congr'
      filter_upwards [ha.eventually (lt_mem_nhds hk)] with n hn
      simp [f, not_lt.mpr hk.le, poissonClippedCount, max_eq_right (sub_nonpos.mpr hn.le),
        min_eq_left (sub_pos.mpr (hab n)).le]
    · apply tendsto_const_nhds.congr
      intro n
      simp [f, poissonMeanScoreValue, hk]
    · apply tendsto_const_nhds.congr'
      filter_upwards [hb.eventually (gt_mem_nhds hk)] with n hn
      have hw : b n-a n ≤ max ((k : ℝ)-a n) 0 := (by linarith : b n-a n ≤ (k : ℝ)-a n).trans (le_max_left _ _)
      simp [f, hk, poissonClippedCount, min_eq_right hw, (sub_pos.mpr (hab n)).ne']
  have hlim : Tendsto (fun n => ∫ k, poissonMeanScoreValue r k*
      (poissonClippedCount (a n) (b n) k/(b n-a n)) ∂poissonMeasure r) atTop
      (𝓝 (∫ k, f k ∂poissonMeasure r)) := by
    apply tendsto_integral_of_dominated_convergence (fun k => |poissonMeanScoreValue r k|)
    · intro n
      fun_prop
    · exact ((poissonMeanScoreValue_memLp r).integrable (by norm_num)).abs
    · intro n
      exact Eventually.of_forall fun k => by
        have hG := poissonClippedCount_bounds (hab n).le k
        have hp := sub_pos.mpr (hab n)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hG.1 hp.le)]
        exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hp).mpr hG.2)
    · exact Eventually.of_forall hpoint
  have he k : f k = max ((k : ℝ)-(r : ℝ)) 0/(r : ℝ) := by
    dsimp [f, poissonMeanScoreValue]
    split_ifs with hk
    · rw [max_eq_left (sub_pos.mpr hk).le, mul_one]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hk)), mul_zero, zero_div]
  have hm : (∫ k, f k ∂poissonMeasure r) = (poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
    simp_rw [he]
    rw [integral_div, poisson_integral_centered_posPart]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')
  rwa [hm] at hlim

/-- Nonnegative density used by the dominated-model interfaces. -/
def poissonMeanNNRealDensity (r : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ⟨poissonMeanDensity r n, by rw [poissonMeanDensity_eq_mass]; positivity⟩

theorem poissonMeanDensity_nonneg (r : ℝ≥0) (n : ℕ) : 0 ≤ poissonMeanDensity r n :=
  (poissonMeanNNRealDensity r n).coe_nonneg

theorem poissonMeanNNRealDensity_law (r : ℝ≥0) :
    Measure.count.withDensity (fun n => (poissonMeanNNRealDensity r n : ℝ≥0∞)) =
      poissonMeasure r := by
  convert poissonMeanDensity_law r using 1
  congr 1
  funext n
  exact ENNReal.ofReal_coe_nnreal.symm

/-- Transfer square-integrable functions from the actual law to the fixed reference. -/
theorem poissonMean_sqrt_mul_memLp (r : ℝ≥0) {f : ℕ → ℝ}
    (hf : MemLp f 2 (poissonMeasure r)) :
    MemLp (fun n => Real.sqrt (poissonMeanDensity r n)*f n) 2 Measure.count := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have hi : Integrable (fun n => f n^2)
      (Measure.count.withDensity (fun n => (poissonMeanNNRealDensity r n : ℝ≥0∞))) := by
    rw [poissonMeanNNRealDensity_law]
    exact hf.integrable_sq
  have hh := (integrable_withDensity_iff_integrable_smul
    (show Measurable (poissonMeanNNRealDensity r) from measurable_of_countable _)).mp hi
  convert! hh using 1
  funext n
  simp only [mul_pow, Real.sq_sqrt (poissonMeanDensity_nonneg r n),
    NNReal.smul_def, smul_eq_mul]
  rfl

theorem poissonMeanSqrtDensity_memLp (r : ℝ≥0) :
    MemLp (fun n => Real.sqrt (poissonMeanDensity r n)) 2 Measure.count := by
  simpa only [mul_one] using poissonMean_sqrt_mul_memLp r (memLp_const (1 : ℝ))

/-- Reference-density integration agrees with expectation under the Poisson law. -/
theorem poissonMeanDensity_integral_mul (r : ℝ≥0) (f : ℕ → ℝ) :
    (∫ n, poissonMeanDensity r n*f n ∂Measure.count) = ∫ n, f n ∂poissonMeasure r := by
  have he := integral_withDensity_eq_integral_smul₀ (μ := Measure.count)
    (show AEMeasurable (poissonMeanNNRealDensity r) Measure.count from
      (measurable_of_countable _).aemeasurable) f
  rw [poissonMeanNNRealDensity_law] at he
  exact he.symm

theorem poissonMeanSqrtDensity_integral_sq (r : ℝ≥0) :
    (∫ n, Real.sqrt (poissonMeanDensity r n)^2 ∂Measure.count) = 1 := by
  simp_rw [Real.sq_sqrt (poissonMeanDensity_nonneg r _)]
  simpa using poissonMeanDensity_integral_mul r (fun _ => 1)

/-- Square-root density as an element of the fixed counting-reference L2 space. -/
def poissonMeanSqrtMap (r : ℝ≥0) : Lp ℝ 2 (Measure.count : Measure ℕ) :=
  (poissonMeanSqrtDensity_memLp r).toLp _

theorem poissonMeanSqrtMap_coe (r : ℝ≥0) :
    poissonMeanSqrtMap r =ᵐ[Measure.count] fun n => Real.sqrt (poissonMeanDensity r n) :=
  (poissonMeanSqrtDensity_memLp r).coeFn_toLp

/-- The proposed mean-parameter tangent is square integrable at every positive mean. -/
theorem poissonMeanSqrtTangent_memLp (r : ℝ≥0) :
    MemLp (fun n => (1/2 : ℝ)*Real.sqrt (poissonMeanDensity r n)*
      poissonMeanScoreValue r n) 2 Measure.count := by
  simpa only [mul_assoc] using
    (poissonMean_sqrt_mul_memLp r (poissonMeanScoreValue_memLp r)).const_mul (1/2 : ℝ)

theorem poissonMeanSqrtTangent_integral_sq {r : ℝ≥0} (hr : 0 < r) :
    (∫ n, ((1/2 : ℝ)*Real.sqrt (poissonMeanDensity r n)*
      poissonMeanScoreValue r n)^2 ∂Measure.count) = (r : ℝ)⁻¹/4 := by
  simp_rw [mul_pow, Real.sq_sqrt (poissonMeanDensity_nonneg r _), mul_assoc]
  rw [integral_const_mul, poissonMeanDensity_integral_mul,
    poissonMeanScoreValue_secondMoment hr]
  ring

/-- In square-root mean coordinates, the density has a simple exponential form. -/
theorem poissonMeanSqrtDensity_sq (r : ℝ≥0) (n : ℕ) :
    Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n) =
      Real.exp (-(r : ℝ)^2/2)*(r : ℝ)^n/Real.sqrt (n.factorial : ℝ) := by
  unfold poissonMeanDensity
  simp only [NNReal.coe_pow]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half,
    ← pow_mul, mul_comm 2 n, pow_mul, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (pow_nonneg r.coe_nonneg _)]

/-- Exact pointwise overlap, including the degenerate zero-mean boundary. -/
theorem poissonMeanSqrtDensity_mul (r s : ℝ≥0) (n : ℕ) :
    Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n)*Real.sqrt (poissonMeanDensity (↑(s^2 : ℝ≥0)) n) =
      Real.exp (-((r : ℝ)-(s : ℝ))^2/2)*poissonMeanDensity (↑(r*s : ℝ≥0)) n := by
  rw [poissonMeanSqrtDensity_sq, poissonMeanSqrtDensity_sq]
  unfold poissonMeanDensity
  simp only [NNReal.coe_mul, mul_pow]
  have he : Real.exp (-(r : ℝ)^2/2)*Real.exp (-(s : ℝ)^2/2) =
      Real.exp (-((r : ℝ)-(s : ℝ))^2/2)*Real.exp (-((r : ℝ)*(s : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hn : (n.factorial : ℝ) > 0 := by positivity
  have hs := Real.sq_sqrt hn.le
  have hz := (Real.sqrt_pos.mpr hn).ne'
  field_simp
  rw [hs]
  simp only [neg_div] at he ⊢
  nlinarith only [congrArg (fun x : ℝ => x*(r : ℝ)^n*(s : ℝ)^n*(n.factorial : ℝ)) he]

/-- Hellinger affinity of the actual Poisson laws in square-root mean coordinates. -/
theorem poissonMeanSqrtDensity_overlap (r s : ℝ≥0) :
    (∫ n, Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n)*
      Real.sqrt (poissonMeanDensity (↑(s^2 : ℝ≥0)) n) ∂Measure.count) =
        Real.exp (-((r : ℝ)-(s : ℝ))^2/2) := by
  simp_rw [poissonMeanSqrtDensity_mul]
  rw [integral_const_mul]
  have hi := poissonMeanDensity_integral_mul (r*s) (fun _ => 1)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at hi
  rw [hi, mul_one]

theorem poissonMeanSqrtDensity_distance_sq (r s : ℝ≥0) :
    (∫ n, (Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n)-
      Real.sqrt (poissonMeanDensity (↑(s^2 : ℝ≥0)) n))^2 ∂Measure.count) =
        2*(1-Real.exp (-((r : ℝ)-(s : ℝ))^2/2)) := by
  have hr := poissonMeanSqrtDensity_memLp (r^2)
  have hs := poissonMeanSqrtDensity_memLp (s^2)
  have hp : Integrable (fun n => 2*(Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n)*
      Real.sqrt (poissonMeanDensity (↑(s^2 : ℝ≥0)) n))) Measure.count :=
    (hr.integrable_mul hs).const_mul 2
  have hd : Integrable (fun n => Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n)^2-
      2*(Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n)*
      Real.sqrt (poissonMeanDensity (↑(s^2 : ℝ≥0)) n))) Measure.count := hr.integrable_sq.sub hp
  conv_lhs => arg 2; ext n; rw [sub_sq, mul_assoc]
  rw [integral_add hd hs.integrable_sq, integral_sub hr.integrable_sq hp,
    integral_const_mul, poissonMeanSqrtDensity_integral_sq,
    poissonMeanSqrtDensity_integral_sq, poissonMeanSqrtDensity_overlap]
  ring

theorem poissonMeanSqrtMap_norm_sub_sq (r s : ℝ≥0) :
    ‖poissonMeanSqrtMap (r^2)-poissonMeanSqrtMap (s^2)‖^2 =
      2*(1-Real.exp (-((r : ℝ)-(s : ℝ))^2/2)) := by
  rw [real_l2_norm_sq, ← poissonMeanSqrtDensity_distance_sq r s]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (poissonMeanSqrtMap (r^2)) (poissonMeanSqrtMap (s^2)),
    poissonMeanSqrtMap_coe (r^2), poissonMeanSqrtMap_coe (s^2)] with n hn hr hs
  simp only [Pi.sub_apply] at hn
  rw [hn, hr, hs]

/-- Global Lipschitz control in square-root mean coordinates. -/
theorem poissonMeanSqrtMap_norm_sub_le (r s : ℝ≥0) :
    ‖poissonMeanSqrtMap (r^2)-poissonMeanSqrtMap (s^2)‖ ≤ |(r : ℝ)-(s : ℝ)| := by
  have he := Real.add_one_le_exp (-((r : ℝ)-(s : ℝ))^2/2)
  have hh := poissonMeanSqrtMap_norm_sub_sq r s
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs]
  linarith

/-- The square-root-coordinate tangent uses the actual Poisson mean score. -/
def poissonSqrtMeanTangent (r : ℝ≥0) (n : ℕ) : ℝ :=
  (r : ℝ)*Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n)*poissonMeanScoreValue (r^2) n

theorem poissonSqrtMeanTangent_memLp (r : ℝ≥0) :
    MemLp (poissonSqrtMeanTangent r) 2 Measure.count := by
  have hh := (poissonMean_sqrt_mul_memLp (r^2)
    (poissonMeanScoreValue_memLp (r^2))).const_mul (r : ℝ)
  convert! hh using 1
  funext n
  exact mul_assoc _ _ _

theorem poissonSqrtMeanTangent_integral_sq {r : ℝ≥0} (hr : 0 < r) :
    (∫ n, poissonSqrtMeanTangent r n^2 ∂Measure.count) = 1 := by
  simp_rw [poissonSqrtMeanTangent, mul_pow,
    Real.sq_sqrt (poissonMeanDensity_nonneg _ _), mul_assoc]
  rw [integral_const_mul, poissonMeanDensity_integral_mul,
    poissonMeanScoreValue_secondMoment (pow_pos hr 2)]
  simp only [NNReal.coe_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hr.ne'))

/-- Exact cross moment needed for the L2 differentiability remainder. -/
theorem poissonSqrtMeanTangent_cross (r : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) :
    (∫ n, Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n)*
      poissonSqrtMeanTangent s n ∂Measure.count) =
        ((r : ℝ)-(s : ℝ))*Real.exp (-((r : ℝ)-(s : ℝ))^2/2) := by
  have he (n : ℕ) : Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n)*poissonSqrtMeanTangent s n =
      Real.exp (-((r : ℝ)-(s : ℝ))^2/2)*
        (poissonMeanDensity (↑(r*s : ℝ≥0)) n*((n : ℝ)/(s : ℝ)-(s : ℝ))) := by
    unfold poissonSqrtMeanTangent poissonMeanScoreValue
    have hh := poissonMeanSqrtDensity_mul r s n
    simp only [NNReal.coe_pow]
    have hz : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    calc
      _ = (Real.sqrt (poissonMeanDensity (↑(r^2 : ℝ≥0)) n)*
          Real.sqrt (poissonMeanDensity (↑(s^2 : ℝ≥0)) n))*((n : ℝ)/(s : ℝ)-(s : ℝ)) := by
        field_simp
        simp only [NNReal.coe_pow]
        ring
      _ = _ := by rw [hh]; ring
  simp_rw [he]
  rw [integral_const_mul, poissonMeanDensity_integral_mul,
    integral_sub ((poisson_integrable_id (r*s)).div_const _) (integrable_const _),
    integral_div, poisson_integral_id]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, NNReal.coe_mul]
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast hs.ne')]
  ring

/-- Tangent as an element of the same reference L2 space as the density map. -/
def poissonSqrtMeanTangentMap (r : ℝ≥0) : Lp ℝ 2 (Measure.count : Measure ℕ) :=
  (poissonSqrtMeanTangent_memLp r).toLp _

theorem poissonSqrtMeanTangentMap_coe (r : ℝ≥0) :
    poissonSqrtMeanTangentMap r =ᵐ[Measure.count] poissonSqrtMeanTangent r :=
  (poissonSqrtMeanTangent_memLp r).coeFn_toLp

theorem poissonSqrtMeanTangentMap_norm_sq {r : ℝ≥0} (hr : 0 < r) :
    ‖poissonSqrtMeanTangentMap r‖^2 = 1 := by
  rw [real_l2_norm_sq, ← poissonSqrtMeanTangent_integral_sq hr]
  apply integral_congr_ae
  filter_upwards [poissonSqrtMeanTangentMap_coe r] with n hn
  rw [hn]

theorem poissonSqrtMeanTangentMap_inner (r : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) :
    ⟪poissonMeanSqrtMap (r^2), poissonSqrtMeanTangentMap s⟫ =
      ((r : ℝ)-(s : ℝ))*Real.exp (-((r : ℝ)-(s : ℝ))^2/2) := by
  rw [L2.inner_def, ← poissonSqrtMeanTangent_cross r hs]
  apply integral_congr_ae
  filter_upwards [poissonMeanSqrtMap_coe (r^2), poissonSqrtMeanTangentMap_coe s] with n hn ht
  rw [hn, ht]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- A uniform quadratic remainder, with no moment truncation or limit exchange. -/
theorem poissonSqrtMean_remainder_le (r : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) :
    ‖poissonMeanSqrtMap (r^2)-poissonMeanSqrtMap (s^2)-
      ((r : ℝ)-(s : ℝ)) • poissonSqrtMeanTangentMap s‖ ≤ ((r : ℝ)-(s : ℝ))^2 := by
  let d : ℝ := (r : ℝ)-(s : ℝ)
  have he := Real.add_one_le_exp (-d^2/2)
  have hsq : ‖poissonMeanSqrtMap (r^2)-poissonMeanSqrtMap (s^2)-
      d • poissonSqrtMeanTangentMap s‖^2 =
        2*(1-Real.exp (-d^2/2))+d^2-2*d^2*Real.exp (-d^2/2) := by
    rw [norm_sub_sq_real, poissonMeanSqrtMap_norm_sub_sq, inner_smul_right,
      inner_sub_left, poissonSqrtMeanTangentMap_inner r hs,
      poissonSqrtMeanTangentMap_inner s hs, norm_smul, mul_pow,
      poissonSqrtMeanTangentMap_norm_sq hs]
    simp only [sub_self, zero_mul, sub_zero, mul_one, Real.norm_eq_abs, sq_abs]
    dsimp [d]
    ring
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+d^2 by positivity)
  apply (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  change ‖poissonMeanSqrtMap (r^2)-poissonMeanSqrtMap (s^2)-
    d • poissonSqrtMeanTangentMap s‖^2 ≤ (d^2)^2
  rw [hsq]
  nlinarith

/-- A real-domain extension for differentiating at positive square-root means. -/
def poissonSqrtMeanMap (t : ℝ) : Lp ℝ 2 (Measure.count : Measure ℕ) :=
  poissonMeanSqrtMap ((Real.toNNReal t)^2)

/-- Actual L2 differentiation, proved from the uniform quadratic remainder. -/
theorem poissonSqrtMeanMap_hasDerivAt {r : ℝ≥0} (hr : 0 < r) :
    HasDerivAt poissonSqrtMeanMap (poissonSqrtMeanTangentMap r) (r : ℝ) := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have he : ∀ᶠ h : ℝ in 𝓝 0, ‖h‖ < min c (r : ℝ) := by
    have hb := Metric.ball_mem_nhds (0 : ℝ) (show 0 < min c (r : ℝ) by
      exact lt_min hc (by exact_mod_cast hr))
    filter_upwards [hb] with h hh
    simpa only [Metric.mem_ball, dist_zero_right] using hh
  filter_upwards [he] with h hh
  have hp : 0 ≤ (r : ℝ)+h := by
    have ha := neg_abs_le h
    rw [Real.norm_eq_abs] at hh
    have hb := (lt_min_iff.mp hh).2
    linarith
  have hb := poissonSqrtMean_remainder_le (Real.toNNReal ((r : ℝ)+h)) hr
  simp only [Real.coe_toNNReal _ hp, add_sub_cancel_left] at hb
  simpa only [poissonSqrtMeanMap, Real.toNNReal_coe] using
    hb.trans (show h^2 ≤ c*‖h‖ by
      have hm := mul_le_mul_of_nonneg_right (lt_min_iff.mp hh).1.le (norm_nonneg h)
      simpa only [Real.norm_eq_abs, ← sq, sq_abs] using hm)

/-- The real mean-parameter map; its extension outside the positive domain is immaterial. -/
def poissonMeanRealSqrtMap (ν : ℝ) : Lp ℝ 2 (Measure.count : Measure ℕ) :=
  poissonSqrtMeanMap (Real.sqrt ν)

theorem poissonMeanRealSqrtMap_eq (r : ℝ≥0) :
    poissonMeanRealSqrtMap r = poissonMeanSqrtMap r := by
  unfold poissonMeanRealSqrtMap poissonSqrtMeanMap
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_pow, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    Real.sq_sqrt r.coe_nonneg]

/-- The L2 tangent with respect to the original mean parameter. -/
def poissonMeanSqrtTangentMap (r : ℝ≥0) : Lp ℝ 2 (Measure.count : Measure ℕ) :=
  (poissonMeanSqrtTangent_memLp r).toLp _

theorem poissonMeanSqrtTangentMap_coe (r : ℝ≥0) :
    poissonMeanSqrtTangentMap r =ᵐ[Measure.count] fun n =>
      (1/2 : ℝ)*Real.sqrt (poissonMeanDensity r n)*poissonMeanScoreValue r n :=
  (poissonMeanSqrtTangent_memLp r).coeFn_toLp

/-- Quadratic-mean differentiation in the original positive mean parameter. -/
theorem poissonMeanRealSqrtMap_hasDerivAt {r : ℝ≥0} (hr : 0 < r) :
    HasDerivAt poissonMeanRealSqrtMap (poissonMeanSqrtTangentMap r) (r : ℝ) := by
  let t := Real.toNNReal (Real.sqrt (r : ℝ))
  have ht : (t : ℝ) = Real.sqrt (r : ℝ) := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have htpos : 0 < t := by
    apply NNReal.coe_pos.mp
    rw [ht]
    exact Real.sqrt_pos.mpr (by exact_mod_cast hr)
  have htsq : t^2 = r := by
    apply NNReal.eq
    simpa only [NNReal.coe_pow, ht] using Real.sq_sqrt r.coe_nonneg
  have hd := poissonSqrtMeanMap_hasDerivAt htpos
  rw [ht] at hd
  have hh := hd.scomp (r : ℝ) (Real.hasDerivAt_sqrt (by exact_mod_cast hr.ne'))
  have he : (1/(2*Real.sqrt (r : ℝ))) • poissonSqrtMeanTangentMap t =
      poissonMeanSqrtTangentMap r := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (1/(2*Real.sqrt (r : ℝ))) (poissonSqrtMeanTangentMap t),
      poissonSqrtMeanTangentMap_coe t, poissonMeanSqrtTangentMap_coe r] with n hn ht' hr'
    rw [hn]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ht', hr']
    simp only [ poissonSqrtMeanTangent, htsq, ht]
    have hz : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hr)).ne'
    field_simp
  rw [he] at hh
  exact hh

/-- Positive mean domain in the canonical one-dimensional parameter space. -/
def poissonMeanDomain : Set (E 1) := {θ | 0 < θ 0}

theorem poissonMeanDomain_isOpen : IsOpen poissonMeanDomain :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

/-- The existing actual-law score transported to the reference-density interface. -/
def poissonMeanDensityScore (r : ℝ≥0) :
    Score (Measure.count.withDensity (fun n => (poissonMeanNNRealDensity r n : ℝ≥0∞))) 1 where
  toFun := (poissonMeanScore r).toFun
  memLp := by rw [poissonMeanNNRealDensity_law]; exact (poissonMeanScore r).memLp
  centered := by rw [poissonMeanNNRealDensity_law]; exact (poissonMeanScore r).centered

/-- The full dominated Poisson model, on exactly the positive mean domain. -/
def poissonMeanDQM : DQMDensityModel (Measure.count : Measure ℕ) poissonMeanDomain where
  open_domain := poissonMeanDomain_isOpen
  density θ := poissonMeanNNRealDensity (Real.toNNReal (θ 0))
  measurable_density _ := (measurable_of_countable _).aemeasurable
  probability _ := by rw [poissonMeanNNRealDensity_law]; infer_instance
  score θ := poissonMeanDensityScore (Real.toNNReal (θ.val 0))
  sqrtDensityMap θ := poissonMeanRealSqrtMap (θ 0)
  sqrtDensityMap_eq θ := by
    have he : ((Real.toNNReal (θ.val 0) : ℝ≥0) : ℝ) = θ.val 0 :=
      Real.coe_toNNReal _ θ.property.le
    have hh := poissonMeanRealSqrtMap_eq (Real.toNNReal (θ.val 0))
    rw [he] at hh
    rw [hh]
    exact poissonMeanSqrtMap_coe _
  derivative θ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
    (poissonMeanSqrtTangentMap (Real.toNNReal (θ.val 0)))
  dqm θ := by
    have hr : 0 < Real.toNNReal (θ.val 0) := Real.toNNReal_pos.mpr θ.property
    have hd := poissonMeanRealSqrtMap_hasDerivAt hr
    rw [Real.coe_toNNReal _ θ.property.le] at hd
    have hp : HasFDerivAt (fun x : E 1 => x 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) θ.val :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    convert! hd.hasFDerivAt.comp θ.val hp using 1
  derivative_eq θ h := by
    change (h 0 • poissonMeanSqrtTangentMap (Real.toNNReal (θ.val 0))) =ᵐ[Measure.count] _
    filter_upwards [Lp.coeFn_smul (h 0) (poissonMeanSqrtTangentMap (Real.toNNReal (θ.val 0))),
      poissonMeanSqrtTangentMap_coe (Real.toNNReal (θ.val 0))] with n hn ht
    rw [hn]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ht]
    change _ = (1/2 : ℝ)*⟪(poissonMeanScore (Real.toNNReal (θ.val 0))).toFun n,h⟫*
      Real.sqrt (poissonMeanDensity (Real.toNNReal (θ.val 0)) n)
    simp only [poissonMeanScore, inner_smul_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply, starRingEnd_apply, star_trivial]
    ring

theorem poissonMeanDQM_law (θ : poissonMeanDomain) :
    Measure.count.withDensity (fun n => (poissonMeanDQM.density θ.val n : ℝ≥0∞)) =
      poissonMeasure (Real.toNNReal (θ.val 0)) := poissonMeanNNRealDensity_law _

theorem poissonMeanDQM_score (θ : poissonMeanDomain) :
    (poissonMeanDQM.score θ).toFun =
      (poissonMeanScore (Real.toNNReal (θ.val 0))).toFun := rfl

theorem poissonMeanDQM_fisher (θ : poissonMeanDomain) :
    fisherInformation (poissonMeanDQM.score θ) =
      (θ.val 0)⁻¹ • ContinuousLinearMap.id ℝ (E 1) := by
  apply ContinuousLinearMap.ext
  intro h
  change (∫ n, ⟪(poissonMeanScore (Real.toNNReal (θ.val 0))).toFun n,h⟫ •
      (poissonMeanScore (Real.toNNReal (θ.val 0))).toFun n
      ∂Measure.count.withDensity (fun n => (poissonMeanNNRealDensity
        (Real.toNNReal (θ.val 0)) n : ℝ≥0∞))) = _
  rw [poissonMeanNNRealDensity_law]
  change fisherInformation (poissonMeanScore (Real.toNNReal (θ.val 0))) h = _
  rw [poissonMeanScore_fisher (Real.toNNReal_pos.mpr θ.property),
    Real.coe_toNNReal _ θ.property.le]

/-- The square-root-coordinate tangent is continuous on the positive domain. -/
theorem poissonSqrtMeanTangentMap_continuousOn :
    ContinuousOn (fun t : ℝ => poissonSqrtMeanTangentMap (Real.toNNReal t)) (Set.Ioi 0) := by
  let T := fun t : ℝ => poissonSqrtMeanTangentMap (Real.toNNReal t)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt poissonSqrtMeanMap (T x) x := by
    have hh := poissonSqrtMeanMap_hasDerivAt (Real.toNNReal_pos.mpr hx)
    simpa only [Real.coe_toNNReal _ hx.le] using hh
  have hF : ContinuousOn poissonSqrtMeanMap (Set.Ioi 0) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  let Q : ℝ → ℝ → Lp ℝ 2 (Measure.count : Measure ℕ) :=
    fun t x => t⁻¹ • (poissonSqrtMeanMap (x+t)-poissonSqrtMeanMap x)
  have hQ (t : ℝ) (ht : 0 < t) : ContinuousOn (Q t) (Set.Ioi 0) := by
    apply continuousOn_const.fun_smul
    apply ContinuousOn.fun_sub _ hF
    exact hF.comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => show 0 < x+t from add_pos hx ht)
  have hbound (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : 0 < x) : ‖Q t x-T x‖ ≤ t := by
    have he : Q t x-T x = t⁻¹ • (poissonSqrtMeanMap (x+t)-poissonSqrtMeanMap x-t • T x) := by
      simp [Q, smul_sub, smul_smul, ht.ne']
    have hb := poissonSqrtMean_remainder_le (Real.toNNReal (x+t)) (Real.toNNReal_pos.mpr hx)
    simp only [Real.coe_toNNReal _ hx.le, Real.coe_toNNReal _ (by linarith : 0 ≤ x+t),
      add_sub_cancel_left] at hb
    change ‖poissonSqrtMeanMap (x+t)-poissonSqrtMeanMap x-t • T x‖ ≤ t^2 at hb
    rw [he, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
    calc
      _ ≤ t⁻¹*t^2 := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht.le)
      _ = t := by field_simp
  have hlim : TendstoUniformlyOn Q T (𝓝[>] (0 : ℝ)) (Set.Ioi 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t < ε :=
      (gt_mem_nhds hε).filter_mono nhdsWithin_le_nhds
    filter_upwards [he, self_mem_nhdsWithin] with t ht hp
    intro x hx
    rw [dist_comm, dist_eq_norm]
    exact (hbound t hp x hx).trans_lt ht
  have hcont : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ContinuousOn (Q t) (Set.Ioi 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hQ t ht
  exact hlim.continuousOn hcont.frequently

theorem poissonSqrtMeanMap_contDiffOn :
    ContDiffOn ℝ 1 poissonSqrtMeanMap (Set.Ioi 0) := by
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr
  have hd (x : ℝ) (hx : x ∈ Set.Ioi 0) :
      HasDerivAt poissonSqrtMeanMap (poissonSqrtMeanTangentMap (Real.toNNReal x)) x := by
    have hh := poissonSqrtMeanMap_hasDerivAt (Real.toNNReal_pos.mpr hx)
    simpa only [Real.coe_toNNReal _ hx.le] using hh
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_⟩
  apply poissonSqrtMeanTangentMap_continuousOn.congr
  intro x hx
  exact (hd x hx).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffOn x hx)

theorem poissonMeanRealSqrtMap_contDiffOn :
    ContDiffOn ℝ 1 poissonMeanRealSqrtMap (Set.Ioi 0) := by
  apply poissonSqrtMeanMap_contDiffOn.comp
  · exact contDiffOn_id.sqrt (fun x hx => ne_of_gt hx)
  · intro x hx
    exact Real.sqrt_pos.mpr hx

theorem poissonMeanParameterSqrt_contDiffOn :
    ContDiffOn ℝ 1 (fun θ : E 1 => poissonMeanRealSqrtMap (θ 0)) poissonMeanDomain := by
  have hp : ContDiffOn ℝ 1 (fun θ : E 1 => θ 0) poissonMeanDomain :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffOn
  exact poissonMeanRealSqrtMap_contDiffOn.comp hp (fun θ hθ => hθ)

/-- The same actual-model density is continuously differentiable in L1. -/
theorem poissonMeanDQM_densityL1_contDiffOn :
    ContDiffOn ℝ 1 poissonMeanDQM.densityL1Map poissonMeanDomain := by
  have hh := poissonMeanParameterSqrt_contDiffOn
  have hb := (l2MultiplyL1 (μ := (Measure.count : Measure ℕ))).isBoundedBilinearMap.contDiff.comp_contDiffOn
    (hh.prodMk hh)
  exact hb

/-- The C1 score-density model shares the DQM model's actual density and score. -/
def poissonMeanC1Model : C1DensityScoreModel (Measure.count : Measure ℕ) poissonMeanDomain :=
  poissonMeanDQM.toC1DensityScoreModel poissonMeanDQM_densityL1_contDiffOn

theorem poissonMeanDQM_fisher_posDef (θ : poissonMeanDomain) :
    (operatorMatrix 1 (fisherInformation (poissonMeanDQM.score θ))).PosDef := by
  rw [poissonMeanDQM_fisher, map_smul]
  have hi : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
  rw [hi]
  exact Matrix.PosDef.one.smul (inv_pos.mpr θ.property)

/-- The actual Poisson family identifies the scalar parameter on its positive domain. -/
theorem poissonMeanLaw_injOn : Set.InjOn
    (fun θ : E 1 => poissonMeasure (Real.toNNReal (θ 0))) poissonMeanDomain := by
  intro θ hθ η hη he
  have hh := congrArg (fun r : ℝ≥0 => (r : ℝ)) (poissonMeasure_injective he)
  simp only [Real.coe_toNNReal _ hθ.le, Real.coe_toNNReal _ hη.le] at hh
  ext i
  fin_cases i
  exact hh

theorem poissonMeanDQM_fisher_continuous :
    Continuous (fun θ : poissonMeanDomain =>
      operatorMatrix 1 (fisherInformation (poissonMeanDQM.score θ))) := by
  simp_rw [poissonMeanDQM_fisher, map_smul]
  have hc : Continuous (fun θ : poissonMeanDomain => θ.val 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtypeVal
  exact (hc.inv₀ (fun θ => ne_of_gt θ.property)).smul continuous_const

/-- Identifiability also holds in the fixed-reference DQM representation. -/
theorem poissonMeanDQM_injOn : Set.InjOn
    (fun θ : E 1 => Measure.count.withDensity
      (fun n => (poissonMeanDQM.density θ n : ℝ≥0∞))) poissonMeanDomain := by
  have he (θ : E 1) : Measure.count.withDensity
      (fun n => (poissonMeanDQM.density θ n : ℝ≥0∞)) =
      poissonMeasure (Real.toNNReal (θ 0)) := poissonMeanNNRealDensity_law _
  simpa only [he] using poissonMeanLaw_injOn

/-- The first two actual moments of expanding clipped counts converge to Poisson moments. -/
theorem poissonClippedCount_moments_tendsto (r : ℝ≥0) (a b : ℕ → ℝ)
    (ha0 : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ∫ k, poissonClippedCount (a n) (b n) k ∂poissonMeasure r)
      atTop (𝓝 (r : ℝ)) ∧
    Tendsto (fun n => ∫ k, poissonClippedCount (a n) (b n) k^2 ∂poissonMeasure r)
      atTop (𝓝 ((r : ℝ)^2+(r : ℝ))) := by
  have hbound n k : poissonClippedCount (a n) (b n) k ≤ (k : ℝ) := by
    exact (min_le_left _ _).trans (max_le (by linarith [ha0 n]) (Nat.cast_nonneg k))
  have hfirst : Tendsto (fun n => ∫ k, poissonClippedCount (a n) (b n) k ∂poissonMeasure r)
      atTop (𝓝 (∫ k : ℕ, (k : ℝ) ∂poissonMeasure r)) := by
    apply tendsto_integral_of_dominated_convergence (fun k : ℕ => (k : ℝ))
    · intro n; exact (measurable_of_countable _).aestronglyMeasurable
    · exact poisson_integrable_id r
    · intro n
      exact Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (poissonClippedCount_bounds (hab n) k).1]
        exact hbound n k
    · exact Eventually.of_forall (poissonClippedCount_tendsto_id a b hab ha hb)
  have hsecond : Tendsto (fun n => ∫ k, poissonClippedCount (a n) (b n) k^2 ∂poissonMeasure r)
      atTop (𝓝 (∫ k : ℕ, (k : ℝ)^2 ∂poissonMeasure r)) := by
    apply tendsto_integral_of_dominated_convergence (fun k : ℕ => (k : ℝ)^2)
    · intro n; exact (measurable_of_countable _).aestronglyMeasurable
    · exact poisson_integrable_sq r
    · intro n
      exact Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (poissonClippedCount_bounds (hab n) k).1 (hbound n k) 2
    · exact Eventually.of_forall fun k => (poissonClippedCount_tendsto_id a b hab ha hb k).pow 2
  rw [poisson_integral_id] at hfirst
  rw [poisson_integral_sq] at hsecond
  exact ⟨hfirst, hsecond⟩

/-- Expanding clipping retains the full sampling variance, rather than merely its mean derivative. -/
theorem poissonClippedCount_variance_tendsto (r : ℝ≥0) (a b : ℕ → ℝ)
    (ha0 : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => variance (poissonClippedCount (a n) (b n)) (poissonMeasure r))
      atTop (𝓝 (r : ℝ)) := by
  obtain ⟨hm, hs⟩ := poissonClippedCount_moments_tendsto r a b ha0 hab ha hb
  have hh := hs.sub (hm.pow 2)
  have he : (r : ℝ)^2+(r : ℝ)-(r : ℝ)^2 = (r : ℝ) := by ring
  rw [he] at hh
  apply hh.congr
  intro n
  exact (variance_eq_sub (poissonClippedCount_memLp r (hab n))).symm

/-- Every nonempty nonnegative clipping interval has a strictly positive mean derivative. -/
theorem poissonClippedCount_increment_pos {r : ℝ≥0} (hr : 0 < r)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < ∫ n, poissonClippedCount a b (n+1)-poissonClippedCount a b n ∂poissonMeasure r := by
  apply poisson_integral_pos (n := ⌊a⌋₊) hr ((poissonClippedCount_shift_integrable r hab.le).sub
    ((poissonClippedCount_memLp r hab.le).integrable (by norm_num)))
  · intro n
    apply sub_nonneg.mpr
    unfold poissonClippedCount
    apply min_le_min _ le_rfl
    apply max_le_max _ le_rfl
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  · have hlo : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
    have hhi : a < (⌊a⌋₊ : ℝ)+1 := Nat.lt_floor_add_one a
    have hz : poissonClippedCount a b ⌊a⌋₊ = 0 := by
      unfold poissonClippedCount
      rw [max_eq_right (sub_nonpos.mpr hlo), min_eq_left (sub_nonneg.mpr hab.le)]
    simp only [Pi.sub_apply]
    rw [hz, sub_zero]
    unfold poissonClippedCount
    apply lt_min
    · apply lt_max_of_lt_left
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
    · exact sub_pos.mpr hab

end FormalDP
