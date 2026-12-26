import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Bernoulli
import FormalDP.Probability.GaussianSteinThreshold

/-! Likelihood and score of independent Bernoulli signs in natural parameters. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace FormalDP

/-- Real-valued encoding of a Bernoulli sign. -/
def logisticSignValue (b : Bool) : ℝ := if b then 1 else -1

/-- The probability of the positive sign at the given natural parameter. -/
def logisticSignSuccess (l : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨(1 + Real.tanh l) / 2, by
    have h := abs_lt.mp (Real.abs_tanh_lt_one l)
    constructor <;> linarith [h.1,h.2]⟩

/-- The actual Bernoulli sign likelihood in natural parameters. -/
def logisticSignLikelihood (b : Bool) (l : ℝ) : ℝ :=
  (1 + logisticSignValue b * Real.tanh l) / 2

/-- The likelihood written as an exponential family with its normalization. -/
theorem logisticSignLikelihood_eq_exp (b : Bool) (l : ℝ) :
    logisticSignLikelihood b l =
      Real.exp (logisticSignValue b * l) / (2 * Real.cosh l) := by
  have hpos : 0 < Real.exp l + Real.exp (-l) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [logisticSignLikelihood, Real.tanh_eq, Real.cosh_eq]
  cases b <;> simp [logisticSignValue] <;> field_simp <;> ring

/-- The analytic likelihood is the singleton probability under the actual
Bernoulli law at success probability `(1 + tanh l)/2`. -/
theorem logisticSignLikelihood_eq_bernoulli (b : Bool) (l : ℝ) :
    (bernoulliMeasure true false (logisticSignSuccess l)).real {b} = logisticSignLikelihood b l := by
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) (by simp)]
    simp [logisticSignSuccess, logisticSignLikelihood, logisticSignValue]
    ring
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) (by simp) (by simp)]
    simp [logisticSignSuccess, logisticSignLikelihood, logisticSignValue]

/-- Each likelihood lies in the unit interval. -/
theorem logisticSignLikelihood_bounds (b : Bool) (l : ℝ) :
    0 ≤ logisticSignLikelihood b l ∧ logisticSignLikelihood b l ≤ 1 := by
  have h := abs_lt.mp (Real.abs_tanh_lt_one l)
  cases b <;> simp only [logisticSignLikelihood, logisticSignValue, Bool.false_eq_true, if_true, if_false] <;> constructor <;>
    linarith [h.1,h.2]

/-- The centered sign is the log-likelihood derivative, expressed in
likelihood-times-score form that remains directly usable in products. -/
theorem logisticSignLikelihood_hasDerivAt (b : Bool) (l : ℝ) :
    HasDerivAt (logisticSignLikelihood b)
      (logisticSignLikelihood b l * (logisticSignValue b - Real.tanh l)) l := by
  let s := logisticSignValue b
  have hd : HasDerivAt (fun x => Real.exp (s * x)) (Real.exp (s * l) * s) l := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id l).const_mul s).exp)
  have he : HasDerivAt (fun x => 2 * Real.cosh x) (2 * Real.sinh l) l :=
    (Real.hasDerivAt_cosh l).const_mul 2
  have hz : 2 * Real.cosh l ≠ 0 := (mul_pos two_pos (Real.cosh_pos l)).ne'
  have hf := hd.div he hz
  have hd' : (Real.exp (s * l) * s * (2 * Real.cosh l) - Real.exp (s * l) * (2 * Real.sinh l)) /
      (2 * Real.cosh l) ^ 2 = logisticSignLikelihood b l * (s - Real.tanh l) := by
    rw [logisticSignLikelihood_eq_exp, Real.tanh_eq_sinh_div_cosh]
    change _ = Real.exp (s * l) / (2 * Real.cosh l) * (s - Real.sinh l / Real.cosh l)
    field_simp
  have hfun : logisticSignLikelihood b = fun x => Real.exp (s * x) / (2 * Real.cosh x) :=
    funext (logisticSignLikelihood_eq_exp b)
  rw [hfun] at hd' ⊢
  exact hf.congr_deriv hd'

/-- The score of a finite independent sign likelihood is the sum of centered
signs, weighted by the derivatives of their natural parameters. -/
theorem logisticSignLikelihood_prod_hasDerivAt {ι : Type*} (s : Finset ι) (b : ι → Bool)
    {l : ι → ℝ → ℝ} {dl : ι → ℝ} {z : ℝ} (hl : ∀ i ∈ s, HasDerivAt (l i) (dl i) z) :
    HasDerivAt (fun x => ∏ i ∈ s, logisticSignLikelihood (b i) (l i x))
      ((∏ i ∈ s, logisticSignLikelihood (b i) (l i z)) *
        ∑ i ∈ s, ((logisticSignValue (b i) - Real.tanh (l i z)) * dl i)) z := by
  classical
  have h (i : ι) (hi : i ∈ s) : HasDerivAt (fun x => logisticSignLikelihood (b i) (l i x))
      (logisticSignLikelihood (b i) (l i z) *
        (logisticSignValue (b i) - Real.tanh (l i z)) * dl i) z :=
    (logisticSignLikelihood_hasDerivAt (b i) (l i z)).comp z (hl i hi)
  apply (HasDerivAt.fun_finsetProd h).congr_deriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [smul_eq_mul]
  rw [← Finset.prod_erase_mul _ _ hi]
  ring

section GaussianScore

variable {ι : Type*} [Fintype ι] {p : ℕ}

/-- Independent Bernoulli sign draws at a prescribed vector of natural
parameters. -/
def logisticSignProductLaw (l : ι → ℝ) : Measure (ι → Bool) :=
  Measure.pi fun i => bernoulliMeasure true false (logisticSignSuccess (l i))

/-- The finite likelihood product is an event mass of the independent signs. -/
theorem logisticSignProductLaw_mass (l : ι → ℝ) (b : ι → Bool) :
    (logisticSignProductLaw l).real {b} = ∏ i, logisticSignLikelihood (b i) (l i) := by
  unfold logisticSignProductLaw
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact logisticSignLikelihood_eq_bernoulli (b i) (l i)

/-- Conditioned on all other latent types, a single Gaussian latent vector
enters each sign's natural parameter affinely. The slopes may be zero, as
for signs generated by other types. -/
def gaussianLogisticSignParameter (offset slope : ι → ℝ) (coord : ι → Fin p)
    (y : E p) (i : ι) : ℝ :=
  offset i + slope i * y (coord i)

/-- Directional score of the actual product of Bernoulli sign laws. -/
def gaussianLogisticSignScore (offset slope : ι → ℝ) (coord : ι → Fin p) (b : ι → Bool)
    (v y : E p) : ℝ :=
  ∑ i, (logisticSignValue (b i) - Real.tanh (gaussianLogisticSignParameter offset slope coord y i))
    * (slope i * v (coord i))

/-- Conditional Gaussian tail transfer for the actual independent sign
likelihood. A fixed sign configuration and fixed other latent types give the
affine natural parameters on the left. The right side is the exact
likelihood-weighted sum of individual centered signs in direction `u`. -/
theorem stdGaussian_logisticSign_tailTransfer (T : ℝ) (u : E p) (hu : ‖u‖ = 1)
    (offset slope : ι → ℝ) (coord : ι → Fin p) (b : ι → Bool) :
    let likelihood := fun y => (logisticSignProductLaw (gaussianLogisticSignParameter offset slope coord y)).real {b}
    (∫ y : E p, (max 0 (⟪u, y⟫ - T) - ∫ x, max 0 (x - T) ∂gaussianReal 0 1) *
      likelihood y ∂stdGaussian (E p)) =
      ∫ y : E p, standardNormalHingeStein T ⟪u, y⟫ * likelihood y *
        gaussianLogisticSignScore offset slope coord b u y ∂stdGaussian (E p) := by
  dsimp only
  simp_rw [logisticSignProductLaw_mass]
  let l := gaussianLogisticSignParameter offset slope coord
  let L := fun y : E p => ∏ i, logisticSignLikelihood (b i) (l y i)
  let S := gaussianLogisticSignScore offset slope coord b u
  let v := fun i => slope i * u (coord i)
  have hl (i : ι) : Continuous (fun y : E p => l y i) := by
    unfold l gaussianLogisticSignParameter
    fun_prop
  have hcont (i : ι) : Continuous (logisticSignLikelihood (b i)) :=
    continuous_iff_continuousAt.mpr fun x => (logisticSignLikelihood_hasDerivAt (b i) x).continuousAt
  have hL : Continuous L :=
    continuous_finsetProd _ (fun i _ => (hcont i).comp (hl i))
  have htanh : Continuous Real.tanh := by
    have he : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [he]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  have hS : Continuous S := by
    unfold S gaussianLogisticSignScore
    exact continuous_finsetSum _ (fun i _ =>
      (continuous_const.sub (htanh.comp (hl i))).mul continuous_const)
  have hderiv (y : E p) (t : ℝ) :
      HasDerivAt (fun s : ℝ => L (s • u + y)) (L (t • u + y) * S (t • u + y)) t := by
    have hf (i : ι) : HasDerivAt (fun s : ℝ => l (s • u + y) i) (v i) t := by
      have he : (fun s : ℝ => l (s • u + y) i) =
          (fun s : ℝ => v i * s + (offset i + slope i * y (coord i))) := by
        funext s
        simp only [l, gaussianLogisticSignParameter, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v]
        ring
      rw [he]
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id t).const_mul (v i)).add_const (offset i + slope i * y (coord i)))
    exact logisticSignLikelihood_prod_hasDerivAt Finset.univ b (fun i _ => hf i)
  have hL0 (y) : 0 ≤ L y :=
    Finset.prod_nonneg (fun i _ => (logisticSignLikelihood_bounds (b i) (l y i)).1)
  have hL1 (y) : |L y| ≤ 1 := by
    rw [abs_of_nonneg (hL0 y)]
    apply Finset.prod_le_one₀
    · exact fun i _ => (logisticSignLikelihood_bounds (b i) (l y i)).1
    · exact fun i _ => (logisticSignLikelihood_bounds (b i) (l y i)).2
  let D := ∑ i, 2 * |v i|
  have hD (y) : |L y * S y| ≤ D := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (hL1 y) (abs_nonneg _)).trans ?_
    rw [one_mul]
    unfold S gaussianLogisticSignScore D
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    have hb : |logisticSignValue (b i)| = 1 := by cases b i <;> simp [logisticSignValue]
    linarith [Real.abs_tanh_lt_one (l y i)]
  have ht := stdGaussian_hingeStein_directional T u hu hL (hL.mul hS) hderiv hL1 hD
  simpa only [L, S, l, Pi.mul_apply, mul_assoc] using ht

/-- The threshold-transfer identity in its unnormalized score direction.
The quotient represents zero at a zero direction, and the identity still
holds at that endpoint. -/
theorem stdGaussian_logisticSign_tailTransfer_scaled (T : ℝ) (v : E p)
    (offset slope : ι → ℝ) (coord : ι → Fin p) (b : ι → Bool) :
    let likelihood := fun y => (logisticSignProductLaw (gaussianLogisticSignParameter offset slope coord y)).real {b}
    (∫ y : E p, ‖v‖ * (max 0 (⟪v, y⟫ / ‖v‖ - T) - ∫ x, max 0 (x - T) ∂gaussianReal 0 1) *
      likelihood y ∂stdGaussian (E p)) =
      ∫ y : E p, standardNormalHingeStein T (⟪v, y⟫ / ‖v‖) * likelihood y *
        gaussianLogisticSignScore offset slope coord b v y ∂stdGaussian (E p) := by
  dsimp only
  by_cases hv : v = 0
  · simp [hv, gaussianLogisticSignScore]
  · let u := ‖v‖⁻¹ • v
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hu : ‖u‖ = 1 := by
      rw [show u = ‖v‖⁻¹ • v by rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ hv']
    have hi (y : E p) : ⟪u, y⟫ = ⟪v, y⟫ / ‖v‖ := by
      unfold u
      rw [real_inner_smul_left]
      ring
    have hvu : ‖v‖ • u = v := by rw [show u = ‖v‖⁻¹ • v by rfl, smul_smul, mul_inv_cancel₀ hv', one_smul]
    have hs (y : E p) : gaussianLogisticSignScore offset slope coord b v y =
        ‖v‖ * gaussianLogisticSignScore offset slope coord b u y := by
      unfold gaussianLogisticSignScore
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hproj : v (coord i) = ‖v‖ * u (coord i) := by
        calc
          _ = (‖v‖ • u) (coord i) := congrArg (fun a : E p => a (coord i)) hvu.symm
          _ = _ := by rfl
      rw [hproj]
      ring
    have ht := stdGaussian_logisticSign_tailTransfer T u hu offset slope coord b
    dsimp only at ht
    simp_rw [hi] at ht
    have he := congrArg (fun x : ℝ => ‖v‖ * x) ht
    rw [← integral_const_mul, ← integral_const_mul] at he
    simp_rw [hs]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using he

end GaussianScore

end FormalDP
