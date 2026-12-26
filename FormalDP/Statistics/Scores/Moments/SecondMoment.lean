import FormalDP.Probability.ConditionalTransport
import FormalDP.LinearAlgebra.HilbertSchmidt
import FormalDP.LinearAlgebra.Factorization
import FormalDP.Statistics.Scores.Basic
import FormalDP.Analysis.Lp
import FormalDP.Probability.BoundedStatistics
import FormalDP.Probability.IID
import FormalDP.Statistics.Scores.Covariance
import FormalDP.Statistics.Scores.Conditional
import FormalDP.Probability.ConditionalRoot
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Statistics / Scores / Moments / SecondMoment

Score operators and centered empirical noise admit exact second-moment formulas.
-/

section

/-! The score as a continuous operator into centered real L².
Manuscript: `lem:cond-score-operator`, the operator B and its Gram identity. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} {p : ℕ}

/-- Directional evaluations of an arbitrary square-integrable random vector. -/
def l2DirectionOperator (f : Y → E p) (hf : MemLp f 2 Q) : E p →L[ℝ] Lp ℝ 2 Q :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => (hf.inner_const (𝕜 := ℝ) a).toLp (fun y => ⟪f y, a⟫)
    map_add' := by
      intro a b
      apply Lp.ext
      filter_upwards [(hf.inner_const (𝕜 := ℝ) (a + b)).coeFn_toLp,
        Lp.coeFn_add ((hf.inner_const (𝕜 := ℝ) a).toLp _) ((hf.inner_const (𝕜 := ℝ) b).toLp _),
        (hf.inner_const (𝕜 := ℝ) a).coeFn_toLp, (hf.inner_const (𝕜 := ℝ) b).coeFn_toLp]
        with y hy hab ha hb
      rw [hy, hab]
      change ⟪f y, a + b⟫ = _ + _
      rw [ha, hb, inner_add_right]
    map_smul' := by
      intro r a
      apply Lp.ext
      filter_upwards [(hf.inner_const (𝕜 := ℝ) (r • a)).coeFn_toLp,
        Lp.coeFn_smul r ((hf.inner_const (𝕜 := ℝ) a).toLp _),
        (hf.inner_const (𝕜 := ℝ) a).coeFn_toLp] with y hy hra ha
      simp only [RingHom.id_apply]
      rw [hy, hra]
      change ⟪f y, r • a⟫ = r * _
      rw [ha, inner_smul_right] }

/-- Sending a parameter direction to the corresponding scalar score in L². -/
def scoreDirectionOperator (s : Score Q p) : E p →L[ℝ] Lp ℝ 2 Q :=
  l2DirectionOperator s.toFun s.memLp

/-- The L² representative agrees almost everywhere with the directional score. -/
theorem scoreDirectionOperator_coe (s : Score Q p) (a : E p) :
    (fun y => scoreDirectionOperator s a y) =ᵐ[Q] (fun y => ⟪s.toFun y, a⟫) :=
  (s.memLp.inner_const (𝕜 := ℝ) a).coeFn_toLp

/-- The directional score norm is exactly its Fisher quadratic form. -/
theorem scoreDirectionOperator_norm_sq (s : Score Q p) (a : E p) :
    ‖scoreDirectionOperator s a‖^2 = ⟪a, fisherInformation s a⟫ := by
  rw [real_l2_norm_sq, fisherInformation_quadratic]
  apply integral_congr_ae
  filter_upwards [scoreDirectionOperator_coe s a] with y hy
  rw [hy]

/-- The operator has centered range, as required by L²₀ in the manuscript. -/
theorem scoreDirectionOperator_centered [IsProbabilityMeasure Q] (s : Score Q p) (a : E p) :
    (∫ y, scoreDirectionOperator s a y ∂Q) = 0 := by
  rw [integral_congr_ae (scoreDirectionOperator_coe s a)]
  exact score_mean_inner s a

/-- B*B is Fisher information; no positive-definiteness or positive dimension is required. -/
theorem scoreDirectionOperator_gram (s : Score Q p) :
    gram (scoreDirectionOperator s) = fisherInformation s := by
  apply selfAdjoint_eq_of_quadratic_eq (gram_selfAdjoint _) (fisherInformation_selfAdjoint _)
  intro a
  rw [gram_inner, real_inner_self_eq_norm_sq, scoreDirectionOperator_norm_sq]
/-- The Hilbert--Schmidt energy of any score operator is its Fisher trace. -/
theorem scoreDirectionOperator_hilbertSchmidt (s : Score Q p) :
    hilbertSchmidtNorm (scoreDirectionOperator s)^2 =
      Matrix.trace (operatorMatrix p (fisherInformation s)) := by
  rw [← trace_operatorMatrix_gram, scoreDirectionOperator_gram]
end FormalDP
end

end

section

/-! Actual iid sampling noise for bounded statistics, preserving the original sample law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

/-- A diameter-one vector statistic is within one of its actual expectation. -/
theorem statistic_sub_mean_norm_le (Φ : UnitDiameterStatistic X (E p)) (x : X) :
    ‖Φ.toFun x - ∫ y, Φ.toFun y ∂P‖ ≤ 1 := by
  have hi := (Φ.memLp P 1).integrable le_rfl
  have he : Φ.toFun x - ∫ y, Φ.toFun y ∂P = ∫ y, Φ.toFun x - Φ.toFun y ∂P := by
    rw [integral_sub (integrable_const _) hi]
    simp
  rw [he]
  simpa using norm_integral_le_of_norm_le_const (μ := P)
    (Filter.Eventually.of_forall fun y => Φ.diameter_le x y)

/-- A bounded centered scalar test under the actual iid law has the required mean rates. -/
theorem iid_bounded_centered_mean_moments (ξ : X → ℝ) (hξ : Measurable ξ)
    (hbound : ∀ x, ‖ξ x‖ ≤ 1) (hzero : ∫ x, ξ x ∂P = 0) (n : ℕ) :
    (∫ S, ((n : ℝ)⁻¹ * ∑ i : Fin n, ξ (S i)) ^ 2 ∂iidLaw P n) ≤ (n : ℝ)⁻¹ ∧
    (∫ S, ((n : ℝ)⁻¹ * ∑ i : Fin n, ξ (S i)) ^ 4 ∂iidLaw P n) ≤ 3 * (n : ℝ)⁻¹ ^ 2 := by
  have hmem (i : Fin n) : MemLp (fun S : Dataset X n => ξ (S i)) 4 (iidLaw P n) :=
    MemLp.of_bound (hξ.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun S => hbound (S i))
  apply independent_centered_mean_moment_bounds (μ := iidLaw P n) (n := n) (fun i S => ξ (S i)) hmem
  · exact iIndepFun_pi (fun _ => hξ.aemeasurable)
  · intro i
    calc
      _ = ∫ x, ξ x ∂(iidLaw P n).map (fun S => S i) :=
        (integral_map (measurable_pi_apply i).aemeasurable hξ.aestronglyMeasurable).symm
      _ = 0 := by rw [iidLaw_coordinate, hzero]
  · intro i
    have hb := integral_mono (integrable_pow_of_memLp_four (hmem i) (by norm_num : 2 ≤ 4))
      (integrable_const (1 : ℝ)) (fun S => by
        calc
          ξ (S i) ^ 2 = ‖ξ (S i)‖ ^ 2 := (sq_abs _).symm
          _ ≤ 1 := pow_le_one₀ (norm_nonneg _) (hbound _))
    simpa using hb
  · intro i
    have hb := integral_mono (integrable_pow_of_memLp_four (hmem i) (by norm_num : 4 ≤ 4))
      (integrable_const (1 : ℝ)) (fun S => by
        calc
          ξ (S i) ^ 4 = ‖ξ (S i)‖ ^ 4 := by rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
          _ ≤ 1 := pow_le_one₀ (norm_nonneg _) (hbound _))
    simpa using hb
/-- Every finite moment of the actual empirical noise exists. -/
theorem empiricalNoise_memLp (Φ : UnitDiameterStatistic X (E p)) (n : ℕ) (q : ℝ≥0∞) :
    MemLp (fun S => empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P) q (iidLaw P n) := by
  have hi (i : Fin n) : MemLp (fun S : Dataset X n => Φ.toFun (S i)) q (iidLaw P n) :=
    (Φ.memLp P q).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  exact ((memLp_finsetSum Finset.univ (fun i _ => hi i)).const_smul ((n : ℝ)⁻¹)).sub (memLp_const _)

/-- Each coordinate of the actual centered empirical mean has uniform second/fourth
moment bounds, with no model-dependent constants. Positive n is needed for centering. -/
theorem empiricalNoise_coordinate_moments (Φ : UnitDiameterStatistic X (E p)) {n : ℕ} (hn : 0 < n)
    (j : Fin p) :
    (∫ S, (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P) j ^ 2 ∂iidLaw P n) ≤ (n : ℝ)⁻¹ ∧
    (∫ S, (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P) j ^ 4 ∂iidLaw P n) ≤ 3 * (n : ℝ)⁻¹ ^ 2 := by
  let ξ : X → ℝ := fun x => (centeredStatistic Φ P x) j
  have hm : Measurable ξ := by
    have hΦ := Φ.measurable_toFun
    dsimp [ξ, centeredStatistic]
    fun_prop
  have hb (x : X) : ‖ξ x‖ ≤ 1 :=
    (PiLp.norm_apply_le (centeredStatistic Φ P x) j).trans (statistic_sub_mean_norm_le Φ x)
  have hz : (∫ x, ξ x ∂P) = 0 := by
    have he := integral_inner (𝕜 := ℝ) ((centeredStatistic_memLp (μ := P) Φ).integrable (by norm_num))
      (EuclideanSpace.basisFun (Fin p) ℝ j)
    simpa only [ξ, EuclideanSpace.basisFun_inner, centeredStatistic_integral, inner_zero_right] using he
  have hcoord (S : Dataset X n) : (empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P) j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ξ (S i) := by
    have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hs : (∑ i : Fin n, Φ.toFun (S i)).ofLp j = ∑ i : Fin n, (Φ.toFun (S i)).ofLp j := by
      change ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)) (∑ i : Fin n, Φ.toFun (S i))) j = _
      rw [map_sum]
      simp only [Finset.sum_apply, PiLp.continuousLinearEquiv_apply]
    simp only [empiricalMean, ξ, centeredStatistic, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hs, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [hcoord]
  exact iid_bounded_centered_mean_moments ξ hm hb hz n

/-- A coordinate fourth-moment bound controls the Euclidean fourth moment. -/
theorem euclidean_norm_fourth_le (z : E p) :
    ‖z‖ ^ 4 ≤ (p : ℝ) * ∑ j : Fin p, z j ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin p => (1 : ℝ)) (fun j => z j ^ 2)
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, EuclideanSpace.real_norm_sq_eq]
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← pow_mul, show (2 * 2 : ℕ) = 4 from rfl] using h

/-- Actual iid sampling noise has second moment ≤p/n and fourth moment ≤3p²/n²,
uniformly over all probability laws and all globally diameter-one statistics. -/
theorem empiricalNoise_second_fourth_moments (Φ : UnitDiameterStatistic X (E p)) {n : ℕ} (hn : 0 < n) :
    (∫ S, ‖empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P‖ ^ 2 ∂iidLaw P n) ≤ (p : ℝ) * (n : ℝ)⁻¹ ∧
    (∫ S, ‖empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P‖ ^ 4 ∂iidLaw P n) ≤ 3 * (p : ℝ) ^ 2 * (n : ℝ)⁻¹ ^ 2 := by
  let Z : Dataset X n → E p := fun S => empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P
  have hz4 := empiricalNoise_memLp (P := P) Φ n 4
  have hcoord (j : Fin p) : MemLp (fun S => Z S j) 4 (iidLaw P n) := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      hz4.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ j)
  have hi (j : Fin p) (k : ℕ) (hk : k ≤ 4) := integrable_pow_of_memLp_four (hcoord j) hk
  constructor
  · simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ (fun j _ => hi j 2 (by norm_num))]
    calc
      _ ≤ ∑ _j : Fin p, (n : ℝ)⁻¹ := Finset.sum_le_sum fun j _ => (empiricalNoise_coordinate_moments Φ hn j).1
      _ = _ := by simp
  · have hsum : Integrable (fun S => ∑ j : Fin p, Z S j ^ 4) (iidLaw P n) :=
      integrable_finsetSum _ (fun j _ => hi j 4 le_rfl)
    have hb := integral_mono hz4.integrable_norm_pow' (hsum.const_mul (p : ℝ))
      (fun S => euclidean_norm_fourth_le (Z S))
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j 4 le_rfl)] at hb
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (empiricalNoise_coordinate_moments (P := P) Φ hn j).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg p)
    exact hb.trans (by nlinarith)
end FormalDP
end

end

section

/-! Uncentered second moments of square-integrable random vectors.
Manuscript: `lem:matrix-van-trees`, the error and total-score moment matrices. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}

/-- The directional L² element represents the actual scalar projection. -/
theorem l2DirectionOperator_coe (f : Ω → E p) (hf : MemLp f 2 μ) (a : E p) :
    (fun x => l2DirectionOperator f hf a x) =ᵐ[μ] (fun x => ⟪f x, a⟫) :=
  (hf.inner_const (𝕜 := ℝ) a).coeFn_toLp

/-- The directional norm is the actual, uncentered second moment. -/
theorem l2DirectionOperator_norm_sq (f : Ω → E p) (hf : MemLp f 2 μ) (a : E p) :
    ‖l2DirectionOperator f hf a‖^2 = ∫ x, ⟪f x, a⟫^2 ∂μ := by
  rw [real_l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [l2DirectionOperator_coe f hf a] with x hx
  rw [hx]

/-- The uncentered second-moment operator; no mean-zero assumption is imposed. -/
def secondMoment (f : Ω → E p) (hf : MemLp f 2 μ) : E p →L[ℝ] E p :=
  gram (l2DirectionOperator f hf)

theorem secondMoment_selfAdjoint (f : Ω → E p) (hf : MemLp f 2 μ) :
    (secondMoment f hf).adjoint = secondMoment f hf := gram_selfAdjoint _

theorem secondMoment_positiveSemidefinite (f : Ω → E p) (hf : MemLp f 2 μ) :
    PositiveSemidefinite (secondMoment f hf) := gram_positiveSemidefinite _

/-- Quadratic forms identify the second-moment operator with the integral. -/
theorem secondMoment_quadratic (f : Ω → E p) (hf : MemLp f 2 μ) (a : E p) :
    ⟪a, secondMoment f hf a⟫ = ∫ x, ⟪f x, a⟫^2 ∂μ := by
  rw [secondMoment, gram_inner, real_inner_self_eq_norm_sq, l2DirectionOperator_norm_sq]

/-- The bilinear form is the integral of the product of actual projections. -/
theorem secondMoment_bilinear (f : Ω → E p) (hf : MemLp f 2 μ) (a b : E p) :
    ⟪a, secondMoment f hf b⟫ = ∫ x, ⟪f x, a⟫ * ⟪f x, b⟫ ∂μ := by
  rw [secondMoment, gram_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2DirectionOperator_coe f hf a, l2DirectionOperator_coe f hf b]
    with x ha hb
  simp only [ha, hb, RCLike.inner_apply, conj_trivial]
  ring

/-- Raw mixed second moments of two square-integrable vectors. -/
def crossMoment (f : Ω → E p) (hf : MemLp f 2 μ) (g : Ω → E p) (hg : MemLp g 2 μ) :
    E p →L[ℝ] E p := (l2DirectionOperator f hf).adjoint.comp (l2DirectionOperator g hg)

/-- The mixed moment operator represents the actual integral of the two projections. -/
theorem crossMoment_bilinear (f : Ω → E p) (hf : MemLp f 2 μ)
    (g : Ω → E p) (hg : MemLp g 2 μ) (a b : E p) :
    ⟪a, crossMoment f hf g hg b⟫ = ∫ x, ⟪f x, a⟫ * ⟪g x, b⟫ ∂μ := by
  unfold crossMoment
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2DirectionOperator_coe f hf a, l2DirectionOperator_coe g hg b]
    with x ha hb
  simp only [ha, hb, RCLike.inner_apply, conj_trivial]
  ring

/-- Coordinate entries of the mixed moment are actual products under the same law. -/
theorem crossMoment_matrix_apply (f : Ω → E p) (hf : MemLp f 2 μ)
    (g : Ω → E p) (hg : MemLp g 2 μ) (i j : Fin p) :
    operatorMatrix p (crossMoment f hf g hg) i j = ∫ x, f x i * g x j ∂μ := by
  rw [operatorMatrix_apply, crossMoment_bilinear]
  simp only [EuclideanSpace.inner_basisFun_real]

/-- Changing a random vector on a null set preserves its entire second-moment operator. -/
theorem secondMoment_congr_ae {f g : Ω → E p} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfg : f =ᵐ[μ] g) : secondMoment f hf = secondMoment g hg := by
  apply selfAdjoint_eq_of_quadratic_eq (secondMoment_selfAdjoint _ _)
    (secondMoment_selfAdjoint _ _)
  intro a
  rw [secondMoment_quadratic, secondMoment_quadratic]
  apply integral_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx]

/-- Pullback along a measure-preserving observation keeps the second moment unchanged. -/
theorem secondMoment_comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} (f : Ω → E p) (hf : MemLp f 2 μ)
    (e : Ω' → Ω) (he : MeasurePreserving e ν μ) :
    secondMoment (f ∘ e) (hf.comp_measurePreserving he) = secondMoment f hf := by
  apply selfAdjoint_eq_of_quadratic_eq (secondMoment_selfAdjoint _ _)
    (secondMoment_selfAdjoint _ _)
  intro a
  rw [secondMoment_quadratic, secondMoment_quadratic]
  have hi := integral_map (μ := ν) he.measurable.aemeasurable
    (by rw [he.map_eq]; exact (hf.inner_const (𝕜 := ℝ) a).integrable_sq.aestronglyMeasurable)
  rw [he.map_eq] at hi
  exact hi.symm

/-- Matrix entries are the raw coordinate second moments, not centered covariances. -/
theorem secondMoment_matrix_apply (f : Ω → E p) (hf : MemLp f 2 μ) (i j : Fin p) :
    operatorMatrix p (secondMoment f hf) i j = ∫ x, f x i * f x j ∂μ := by
  rw [operatorMatrix_apply, secondMoment_bilinear]
  simp only [EuclideanSpace.inner_basisFun_real]

/-- The trace is the full squared-norm moment, including dimension zero. -/
theorem secondMoment_trace (f : Ω → E p) (hf : MemLp f 2 μ) :
    Matrix.trace (operatorMatrix p (secondMoment f hf)) = ∫ x, ‖f x‖^2 ∂μ := by
  change (∑ i, operatorMatrix p (secondMoment f hf) i i) = _
  simp only [secondMoment_matrix_apply, ← pow_two]
  have hi (i : Fin p) : Integrable (fun x => (f x i)^2) μ := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      (hf.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ i)).integrable_sq
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => (EuclideanSpace.real_norm_sq_eq (f x)).symm

/-- For a score, the same uncentered construction is Fisher information. -/
theorem secondMoment_score (s : Score μ p) :
    secondMoment s.toFun s.memLp = fisherInformation s :=
  scoreDirectionOperator_gram s

/-- Vanishing raw cross moments make second moments additive; means need not vanish. -/
theorem secondMoment_add_orthogonal {f g : Ω → E p}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (ho : ∀ a, (∫ x, ⟪f x, a⟫ * ⟪g x, a⟫ ∂μ) = 0) :
    secondMoment (fun x => f x + g x) (hf.add hg) =
      secondMoment f hf + secondMoment g hg := by
  apply selfAdjoint_eq_of_quadratic_eq (secondMoment_selfAdjoint _ _)
    (by simp [secondMoment_selfAdjoint])
  intro a
  rw [secondMoment_quadratic]
  have hfa := hf.inner_const (𝕜 := ℝ) a
  have hga := hg.inner_const (𝕜 := ℝ) a
  have hx := integrable_product_of_memLp_two hfa hga
  have hi : Integrable (fun x => ⟪f x, a⟫^2 + 2 * (⟪f x, a⟫ * ⟪g x, a⟫)) μ :=
    hfa.integrable_sq.add (hx.const_mul 2)
  have he : (fun x => ⟪f x + g x, a⟫^2) =
      (fun x => (⟪f x, a⟫^2 + 2 * (⟪f x, a⟫ * ⟪g x, a⟫)) + ⟪g x, a⟫^2) := by
    funext x
    rw [inner_add_left]
    ring
  rw [he, integral_add hi hga.integrable_sq,
    integral_add hfa.integrable_sq (hx.const_mul 2), integral_const_mul, ho a]
  simp only [mul_zero, add_zero, add_apply, inner_add_right,
    secondMoment_quadratic]
/-- Linear transformations act on second moments by covariance congruence. -/
theorem secondMoment_linearMap {r : ℕ} (f : Ω → E p) (hf : MemLp f 2 μ)
    (B : E p →L[ℝ] E r) :
    secondMoment (fun x => B (f x)) (hf.continuousLinearMap_comp B) =
      B.comp ((secondMoment f hf).comp B.adjoint) := by
  apply selfAdjoint_eq_of_quadratic_eq (secondMoment_selfAdjoint _ _)
    (by simp [ContinuousLinearMap.adjoint_comp, secondMoment_selfAdjoint, ContinuousLinearMap.comp_assoc])
  intro a
  rw [secondMoment_quadratic]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left B, secondMoment_quadratic]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [ContinuousLinearMap.adjoint_inner_right]

/-- Exact squared loss after a linear map, expressed by the actual moment matrix. -/
theorem secondMoment_linearMap_trace (f : Ω → E p) (hf : MemLp f 2 μ)
    (B : E p →L[ℝ] E p) :
    (∫ x, ‖B (f x)‖ ^ 2 ∂μ) =
      Matrix.trace (operatorMatrix p B * operatorMatrix p (secondMoment f hf) *
        (operatorMatrix p B).conjTranspose) := by
  rw [← secondMoment_trace _ (hf.continuousLinearMap_comp B), secondMoment_linearMap f hf B,
    operatorMatrix_comp, operatorMatrix_comp, operatorMatrix_adjoint, Matrix.mul_assoc]
  rfl

/-- Rectangular linear maps preserve the same covariance-trace formula. -/
theorem secondMoment_rectangular_linearMap_trace {r : ℕ} (f : Ω → E p) (hf : MemLp f 2 μ)
    (B : E p →L[ℝ] E r) :
    (∫ x, ‖B (f x)‖ ^ 2 ∂μ) =
      Matrix.trace (rectangularOperatorMatrix B * operatorMatrix p (secondMoment f hf) *
        (rectangularOperatorMatrix B).transpose) := by
  rw [← secondMoment_trace _ (hf.continuousLinearMap_comp B), secondMoment_linearMap f hf B,
    operatorMatrix_rectangular_covariance]

/-- Every PSD weighted energy of an L² vector is integrable, including
singular weights and dimension zero. -/
theorem memLp_two_integrable_quadratic (f : Ω → E p) (hf : MemLp f 2 μ)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    Integrable (fun x => ⟪f x, W (f x)⟫) μ := by
  obtain ⟨B, rfl⟩ := positiveSemidefinite_exists_gram hW
  simpa only [gram_inner, real_inner_self_eq_norm_sq] using
    (hf.continuousLinearMap_comp B).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)

/-- The actual weighted quadratic moment is the trace against the full
second-moment matrix. No density or nonsingularity is required. -/
theorem secondMoment_weighted_trace (f : Ω → E p) (hf : MemLp f 2 μ)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    (∫ x, ⟪f x, W (f x)⟫ ∂μ) =
      Matrix.trace (operatorMatrix p W * operatorMatrix p (secondMoment f hf)) := by
  obtain ⟨B, rfl⟩ := positiveSemidefinite_exists_gram hW
  simp only [gram_inner, real_inner_self_eq_norm_sq]
  rw [secondMoment_linearMap_trace f hf B, operatorMatrix_gram, Matrix.trace_mul_cycle]
  simp

/-- Scaling a centered random vector and adding a deterministic bias gives
the exact covariance-plus-bias quadratic risk. -/
theorem integral_quadratic_centered_affine [IsProbabilityMeasure μ]
    (f : Ω → E p) (hf : MemLp f 2 μ) (hmean : ∫ x, f x ∂μ = 0)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : ℝ) (b : E p) :
    (∫ x, ⟪c • f x + b, W (c • f x + b)⟫ ∂μ) =
      c ^ 2 * Matrix.trace (operatorMatrix p W *
        operatorMatrix p (secondMoment f hf)) + ⟪b, W b⟫ := by
  obtain ⟨B, hB⟩ := positiveSemidefinite_exists_gram hW
  have hBf := hf.continuousLinearMap_comp B
  have hcross : (∫ x, ⟪B (f x), B b⟫ ∂μ) = 0 := by
    conv_lhs => arg 2; ext x; rw [real_inner_comm]
    rw [integral_inner (hBf.integrable (by norm_num)),
      B.integral_comp_comm (hf.integrable (by norm_num)), hmean, map_zero, inner_zero_right]
  have he (x : Ω) : ⟪c • f x + b, W (c • f x + b)⟫ =
      c ^ 2 * ‖B (f x)‖ ^ 2 + 2 * c * ⟪B (f x), B b⟫ + ‖B b‖ ^ 2 := by
    rw [← hB, gram_inner, real_inner_self_eq_norm_sq, map_add, map_smul,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_left]
    simp only [RCLike.conj_to_real]
    nlinarith [sq_abs c]
  simp_rw [he]
  have h1 := hBf.integrable_norm_pow'.const_mul (c ^ 2)
  have h2 := ((hBf.inner_const (B b)).integrable (by norm_num)).const_mul (2 * c)
  have hadd := integral_add (h1.add h2) (integrable_const (‖B b‖ ^ 2))
  have hadd' := integral_add h1 h2
  simp only [Pi.add_apply] at hadd hadd'
  rw [hadd, hadd',
    integral_const_mul, integral_const_mul, hcross]
  simp only [mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  rw [← secondMoment_weighted_trace f hf W hW, ← hB]
  simp only [gram_inner, real_inner_self_eq_norm_sq]

/-- A tunable quadratic bound for a product perturbed in both coordinates. -/
theorem abs_product_perturbation_le {u v f g ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hu : |u - f| ≤ ε) (hv : |v - g| ≤ ε) :
    |u * v - f * g| ≤ δ / 2 * (f^2 + g^2) + (1 + δ⁻¹) * ε^2 := by
  have he : u * v - f * g = f * (v - g) + g * (u - f) + (u - f) * (v - g) := by ring
  have hy (x : ℝ) : ε * |x| ≤ δ / 2 * x^2 + ε^2 / (2 * δ) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * δ by positivity)).mp
    have he : (2 * δ) * (δ / 2 * x^2 + ε^2 / (2 * δ)) = δ^2 * x^2 + ε^2 := by field_simp
    rw [he]
    nlinarith [sq_nonneg (δ * |x| - ε), sq_abs x]
  calc
    _ ≤ |f| * |v - g| + |g| * |u - f| + |u - f| * |v - g| := by
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add (by simpa [abs_mul] using abs_add_le (f * (v-g)) (g * (u-f))) (le_of_eq (abs_mul _ _)))
    _ ≤ ε * |f| + ε * |g| + ε^2 := by
      have h1 := mul_le_mul_of_nonneg_left hv (abs_nonneg f)
      have h2 := mul_le_mul_of_nonneg_left hu (abs_nonneg g)
      have h3 := mul_le_mul hu hv (abs_nonneg _) hε
      nlinarith
    _ ≤ _ := by
      have h1 := hy f
      have h2 := hy g
      have he : ε^2 / (2 * δ) + ε^2 / (2 * δ) = δ⁻¹ * ε^2 := by ring
      linarith

/-- Central-region Gram errors are controlled by full L² moments and a uniform remainder.
The free positive weight permits balancing both terms at the required asymptotic scale. -/
theorem setIntegral_product_perturbation_le {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {s : Set Y} (hs : MeasurableSet s)
    {u v f g : Y → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hu : ∀ x ∈ s, |u x - f x| ≤ ε) (hv : ∀ x ∈ s, |v x - g x| ≤ ε) :
    |∫ x in s, u x * v x - f x * g x ∂μ| ≤
      δ / 2 * ((∫ x, (f x)^2 ∂μ) + ∫ x, (g x)^2 ∂μ) + (1 + δ⁻¹) * ε^2 := by
  let B : Y → ℝ := fun x => δ / 2 * ((f x)^2 + (g x)^2) + (1 + δ⁻¹) * ε^2
  have hfi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hgi := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hi : Integrable B μ := ((hfi.add hgi).const_mul (δ / 2)).add (integrable_const _)
  have hb : ∀ᵐ x ∂μ.restrict s, ‖u x * v x - f x * g x‖ ≤ B x := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact abs_product_perturbation_le hε hδ (hu x hx) (hv x hx)
  have h := (norm_integral_le_of_norm_le hi.integrableOn hb).trans
    (setIntegral_le_integral hi (ae_of_all _ (fun x => by dsimp [B]; positivity)))
  rw [Real.norm_eq_abs] at h
  calc
    _ ≤ ∫ x, B x ∂μ := h
    _ = _ := by
      change (∫ x, δ / 2 * ((f x)^2 + (g x)^2) + (1 + δ⁻¹) * ε^2 ∂μ) = _
      have hi2 : Integrable (fun x => (f x)^2 + (g x)^2) μ := hfi.add hgi
      have hi3 : Integrable (fun x => δ / 2 * ((f x)^2 + (g x)^2)) μ := hi2.const_mul _
      rw [integral_add hi3 (integrable_const _), integral_const_mul,
        integral_add hfi hgi, integral_const]
      simp

end FormalDP
end

end

section

/-! Exact conditional second-moment decomposition, used by
`lem:trans-count-residual-info`. Residuals have the manuscript sign E[f|Z] - f. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP

/-- Conditional expectation pulls back through a measure-preserving map when the conditioning
sigma-algebra is pulled back too. No injectivity or measurable inverse is required. -/
theorem condExp_comp_measurePreserving {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω]
    {m : MeasurableSpace Ω'} [mΩ' : MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {π : Ω → Ω'} (hπ : MeasurePreserving π μ ν)
    (hm : m ≤ mΩ') {p : ℕ} {f : Ω' → E p} (hf : Integrable f ν) :
    (fun x => ν[f | m] (π x)) =ᵐ[μ] μ[(fun x => f (π x)) | m.comap π] :=
  condExp_pullback hπ hm hf

/-- Conditional expectation preserves pairings against sub-sigma-algebra measurable L² tests. -/
theorem integral_condExp_pairing {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hgm : AEStronglyMeasurable[m] g μ) :
    (∫ x, μ[f | m] x * g x ∂μ) = ∫ x, f x * g x ∂μ := by
  have he := condExp_mul_of_aestronglyMeasurable_right hgm
    (integrable_product_of_memLp_two hf hg) (hf.integrable (by norm_num))
  calc
    _ = ∫ x, μ[f * g | m] x ∂μ := integral_congr_ae he.symm
    _ = _ := integral_condExp hm

/-- A scalar observation in [0,C] has conditional residual bounded by C. -/
theorem conditionalResidual_abs_le {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : Integrable f μ) {C : ℝ}
    (hl : ∀ᵐ x ∂μ, 0 ≤ f x) (hu : ∀ᵐ x ∂μ, f x ≤ C) :
    ∀ᵐ x ∂μ, |μ[f | m] x - f x| ≤ C := by
  have hlo := condExp_nonneg (m := m) hl
  have hup := condExp_mono (m := m) hf (integrable_const C) hu
  rw [condExp_const hm] at hup
  filter_upwards [hl, hu, hlo, hup] with x hx0 hxC he0 heC
  change 0 ≤ μ[f | m] x at he0
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Centered L² variables make both mixed terms in an affine product vanish. -/
theorem integral_affine_centered_product {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ]
    (u v : Y → ℝ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hu0 : ∫ y, u y ∂μ = 0) (hv0 : ∫ y, v y ∂μ = 0) (a b : ℝ) :
    (∫ y, (a + u y) * (b + v y) ∂μ) = a * b + ∫ y, u y * v y ∂μ := by
  have hui := hu.integrable (by norm_num)
  have hvi := hv.integrable (by norm_num)
  have huv := integrable_product_of_memLp_two hu hv
  have hlin : Integrable (fun y => a * v y + b * u y) μ := (hvi.const_mul a).add (hui.const_mul b)
  have hlin0 : (∫ y, a * v y + b * u y ∂μ) = 0 := by
    rw [integral_add (hvi.const_mul a) (hui.const_mul b), integral_const_mul, integral_const_mul, hu0, hv0]
    ring
  have he : (fun y => (a + u y) * (b + v y)) =
      (fun y => a * b + (a * v y + b * u y) + u y * v y) := by funext y; ring
  have hab : Integrable (fun y => a * b + (a * v y + b * u y)) μ := (integrable_const _).add hlin
  rw [he, integral_add hab huv, integral_add (integrable_const _) hlin, hlin0]
  simp

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {p : ℕ}

/-- Conditioning commutes with every scalar projection of an arbitrary L² vector. -/
theorem conditionalVector_inner {f : Ω → E p} (hf : MemLp f 2 μ) (a : E p) :
    (fun x => ⟪μ[f | m] x, a⟫) =ᵐ[μ] μ[(fun x => ⟪f x, a⟫) | m] := by
  simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm a] using
    (innerSL ℝ a).comp_condExp_comm (hf.integrable (by norm_num))

/-- The conditional residual is orthogonal to every observation-measurable L² test direction. -/
theorem conditionalResidual_pairing (hm : m ≤ m₀) {f g : Ω → E p}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hgm : AEStronglyMeasurable[m] g μ)
    (a b : E p) :
    (∫ x, ⟪μ[f | m] x - f x, a⟫ * ⟪g x, b⟫ ∂μ) = 0 := by
  have hc := (hf.condExp (m := m) (by norm_num)).inner_const (𝕜 := ℝ) a
  have ha := hf.inner_const (𝕜 := ℝ) a
  have hb := hg.inner_const (𝕜 := ℝ) b
  have hp := integral_condExp_pairing hm ha hb hgm.inner_const
  have he : (∫ x, ⟪μ[f | m] x, a⟫ * ⟪g x, b⟫ ∂μ) =
      ∫ x, ⟪f x, a⟫ * ⟪g x, b⟫ ∂μ := by
    rw [← hp]
    apply integral_congr_ae
    filter_upwards [conditionalVector_inner (m := m) hf a] with x hx
    rw [hx]
  simp_rw [inner_sub_left, sub_mul]
  rw [integral_sub (integrable_product_of_memLp_two hc hb)
    (integrable_product_of_memLp_two ha hb), he, sub_self]

/-- The exact total second moment is the sum of the conditional and residual second moments. -/
theorem conditional_secondMoment_decomposition (hm : m ≤ m₀) {f : Ω → E p}
    (hf : MemLp f 2 μ) :
    secondMoment f hf = secondMoment (μ[f | m]) (hf.condExp (by norm_num)) +
      secondMoment (fun x => μ[f | m] x - f x) ((hf.condExp (by norm_num)).sub hf) := by
  let c := μ[f | m]
  have ho (a : E p) : (∫ x, ⟪c x, a⟫ * ⟪f x - c x, a⟫ ∂μ) = 0 := by
    have h := conditionalResidual_pairing hm hf (hf.condExp (by norm_num))
      stronglyMeasurable_condExp.aestronglyMeasurable a a
    have he : (fun x => ⟪c x, a⟫ * ⟪f x - c x, a⟫) =
        fun x => -(⟪c x - f x, a⟫ * ⟪c x, a⟫) := by
      funext x
      simp only [inner_sub_left]
      ring
    rw [he, integral_neg, h, neg_zero]
  have hd := secondMoment_add_orthogonal (hf.condExp (m := m) (by norm_num)) (hf.sub (hf.condExp (m := m) (by norm_num))) ho
  have he : secondMoment (fun x => c x + (f x - c x))
      ((hf.condExp (by norm_num)).add (hf.sub (hf.condExp (m := m) (by norm_num)))) = secondMoment f hf :=
    secondMoment_congr_ae _ _ (Filter.Eventually.of_forall fun x => by dsimp; abel)
  change secondMoment (fun x => c x + (f x - c x)) _ =
    secondMoment c (hf.condExp (by norm_num)) + secondMoment (fun x => f x - c x) _ at hd
  rw [he] at hd
  rw [hd]
  congr 1
  apply selfAdjoint_eq_of_quadratic_eq (secondMoment_selfAdjoint _ _)
    (secondMoment_selfAdjoint _ _)
  intro a
  rw [secondMoment_quadratic, secondMoment_quadratic]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp only [inner_sub_left]; ring

/-- A linear transform of the conditional residual contributes by covariance congruence. -/
theorem conditional_secondMoment_linearResidual (hm : m ≤ m₀) {f : Ω → E p}
    (hf : MemLp f 2 μ) (B : E p →L[ℝ] E p) :
    secondMoment (μ[(fun x => B (f x)) | m])
        ((hf.continuousLinearMap_comp B).condExp (m := m) (by norm_num)) =
      B.comp ((secondMoment f hf).comp B.adjoint) -
      B.comp ((secondMoment (fun x => μ[f | m] x - f x)
        ((hf.condExp (by norm_num)).sub hf)).comp B.adjoint) := by
  have hc := B.comp_condExp_comm (m := m) (hf.integrable (by norm_num))
  have he := secondMoment_congr_ae ((hf.condExp (m := m) (by norm_num)).continuousLinearMap_comp B)
    ((hf.continuousLinearMap_comp B).condExp (m := m) (by norm_num)) hc
  rw [← he, secondMoment_linearMap (μ[f | m]) (hf.condExp (m := m) (by norm_num)) B]
  have hd := congrArg (fun J : E p →L[ℝ] E p => B.comp (J.comp B.adjoint))
    (conditional_secondMoment_decomposition hm hf)
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add] at hd
  exact eq_sub_of_add_eq hd.symm

/-- Conditional Fisher information has an exact PSD residual, strengthening contraction. -/
theorem conditionalScore_fisher_decomposition (s : Score μ p) (hm : m ≤ m₀) :
    fisherInformation s = fisherInformation (conditionalScore s hm) +
      secondMoment (fun x => μ[s.toFun | m] x - s.toFun x) ((s.memLp.condExp (by norm_num)).sub s.memLp) := by
  simpa only [← secondMoment_score, conditionalScore] using
    conditional_secondMoment_decomposition hm s.memLp

end FormalDP
end

end

section

/-! Exact iid covariance of the actual empirical noise, including singular covariance. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

/-- Exact second moment of an actual iid centered scalar empirical mean. -/
theorem iid_centered_mean_second_moment (ξ : X → ℝ) (hξ : MemLp ξ 2 P)
    (h0 : ∫ x, ξ x ∂P = 0) {n : ℕ} (hn : 0 < n) :
    (∫ S, ((n : ℝ)⁻¹ * ∑ i : Fin n, ξ (S i)) ^ 2 ∂iidLaw P n) =
      (n : ℝ)⁻¹ * ∫ x, ξ x ^ 2 ∂P := by
  have hc (i : Fin n) : MemLp (fun S : Dataset X n => ξ (S i)) 2 (iidLaw P n) :=
    hξ.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  have he (i : Fin n) (k : ℕ) : (∫ S, ξ (S i) ^ k ∂iidLaw P n) = ∫ x, ξ x ^ k ∂P := by
    calc
      _ = ∫ x, ξ x ^ k ∂(iidLaw P n).map (fun S => S i) :=
        (integral_map (measurable_pi_apply i).aemeasurable (by
          rw [iidLaw_coordinate]
          have hmeas := hξ.aestronglyMeasurable
          fun_prop)).symm
      _ = _ := by rw [iidLaw_coordinate]
  have hzero (i : Fin n) : (∫ S, ξ (S i) ∂iidLaw P n) = 0 := by
    simpa only [pow_one, h0] using he i 1
  have hb := independent_centered_sum_second_moment
    (fun i : Fin n => fun S : Dataset X n => ξ (S i)) hc
    (iIndepFun_pi (fun _ => hξ.aemeasurable)) hzero Finset.univ
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  simp only [mul_pow, integral_const_mul]
  rw [hb]
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- The projection of the actual empirical error has the exact population variance/n. -/
theorem empiricalNoise_direction_second_moment (Φ : UnitDiameterStatistic X (E p)) {n : ℕ} (hn : 0 < n)
    (a : E p) :
    (∫ S, ⟪empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P, a⟫ ^ 2 ∂iidLaw P n) =
      (n : ℝ)⁻¹ * ∫ x, ⟪centeredStatistic Φ P x, a⟫ ^ 2 ∂P := by
  let ξ : X → ℝ := fun x => ⟪centeredStatistic Φ P x, a⟫
  have hm : MemLp ξ 2 P := (centeredStatistic_memLp (μ := P) Φ).inner_const a
  have hz : ∫ x, ξ x ∂P = 0 := score_mean_inner (statisticCenteredL2 Φ P) a
  have he (S : Dataset X n) : ⟪empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P, a⟫ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ξ (S i) := by
    have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [empiricalMean, ξ, centeredStatistic, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, sum_inner, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [he]
  exact iid_centered_mean_second_moment ξ hm hz hn

/-- Actual empirical-error second moments equal the population covariance divided by n.
No invertibility assumption on the covariance or loss is made. -/
theorem empiricalNoise_secondMoment_eq (Φ : UnitDiameterStatistic X (E p)) {n : ℕ} (hn : 0 < n) :
    secondMoment (fun S => empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P)
      (empiricalNoise_memLp Φ n 2) = (n : ℝ)⁻¹ • statisticCovarianceOperator Φ P := by
  apply selfAdjoint_eq_of_quadratic_eq (secondMoment_selfAdjoint _ _)
  · simp [statisticCovarianceOperator, fisherInformation_selfAdjoint]
  · intro a
    rw [secondMoment_quadratic, empiricalNoise_direction_second_moment Φ hn a]
    simp only [smul_apply, inner_smul_right, statisticCovarianceOperator_quadratic]
/-- The actual empirical error is centered for every positive sample size. -/
theorem empiricalNoise_integral (Φ : UnitDiameterStatistic X (E p)) {n : ℕ} (hn : 0 < n) :
    (∫ S, empiricalMean Φ n S - ∫ x, Φ.toFun x ∂P ∂iidLaw P n) = 0 := by
  have hc (i : Fin n) : Integrable (fun S : Dataset X n => Φ.toFun (S i)) (iidLaw P n) :=
    ((Φ.memLp P 1).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)).integrable le_rfl
  have he (i : Fin n) : (∫ S, Φ.toFun (S i) ∂iidLaw P n) = ∫ x, Φ.toFun x ∂P := by
    calc
      _ = ∫ x, Φ.toFun x ∂(iidLaw P n).map (fun S => S i) :=
        (integral_map (measurable_pi_apply i).aemeasurable Φ.measurable_toFun.aestronglyMeasurable).symm
      _ = _ := by rw [iidLaw_coordinate]
  have hsum : Integrable (fun S : Dataset X n => ∑ i : Fin n, Φ.toFun (S i)) (iidLaw P n) :=
    integrable_finsetSum _ (fun i _ => hc i)
  change (∫ S, (n : ℝ)⁻¹ • (∑ i : Fin n, Φ.toFun (S i)) - ∫ x, Φ.toFun x ∂P ∂iidLaw P n) = 0
  have hmean : Integrable (fun S : Dataset X n => (n : ℝ)⁻¹ • ∑ i : Fin n, Φ.toFun (S i)) (iidLaw P n) := by
    convert! hsum.smul ((n : ℝ)⁻¹) using 1
  rw [integral_sub hmean (integrable_const _), integral_smul,
    integral_finsetSum _ (fun i _ => hc i)]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, integral_const,
    probReal_univ, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hnreal]
end FormalDP
end

end
