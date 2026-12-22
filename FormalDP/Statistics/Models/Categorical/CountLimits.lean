import FormalDP.Probability.CountLattice
import FormalDP.Probability.LimitTheorems
import FormalDP.Probability.AdditiveWeakConvergence
import FormalDP.Statistics.Models.Categorical.Counts

/-!
# Probability / Count CLT

Finite-alphabet interfaces used by the DP histogram argument.  The lattice
part is deterministic: it records the exact mass constraint and the
`O(m/n)` approximation of a simplex point.  The probabilistic part is the
finite-dimensional iid CLT applied to centered categorical indicators.  No
projective-limit kernel or privacy assertion is included here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology RealInnerProductSpace

namespace FormalDP

variable {d : ℕ}

/-! ## Deterministic normalized count frequencies -/

/-- The canonical count-lattice frequency vector.  Its zero-sample value is set
to the target simplex point; this only fixes a finite exceptional index and
makes the convergence statement literal. -/
def countLatticeFrequencies (m n : ℕ) (p : FiniteProbabilitySimplex m) :
    Fin (m + 1) → ℝ :=
  fun i => if n = 0 then p.val i else
    (countLatticeCounts m n p.val i : ℝ) / (n : ℝ)

theorem countLatticeFrequencies_sum
    {m n : ℕ} (hn : 0 < n) (p : FiniteProbabilitySimplex m) :
    ∑ i, countLatticeFrequencies m n p i = 1 := by
  simpa [countLatticeFrequencies, hn.ne'] using
    (countLatticeApproximation hn p).1

theorem countLatticeFrequencies_nonneg
    {m n : ℕ} (hn : 0 < n) (p : FiniteProbabilitySimplex m) (i : Fin (m + 1)) :
    0 ≤ countLatticeFrequencies m n p i := by
  rw [countLatticeFrequencies, if_neg hn.ne']
  exact div_nonneg (by positivity) (by positivity)

theorem countLatticeFrequencies_coordinate_tendsto
    (m : ℕ) (p : FiniteProbabilitySimplex m) (i : Fin (m + 1)) :
    Tendsto (fun n => countLatticeFrequencies m n p i) atTop (𝓝 (p.val i)) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrate : Tendsto (fun n : ℕ => (m : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (m : ℝ))).mul hinv
  have herror : Tendsto
      (fun n : ℕ => countLatticeFrequencies m n p i - p.val i) atTop (𝓝 0) := by
    apply squeeze_zero_norm (f := fun n : ℕ =>
      countLatticeFrequencies m n p i - p.val i)
      (a := fun n : ℕ => (m : ℝ) / (n : ℝ))
    · intro n
      by_cases hn : 0 < n
      · simpa [countLatticeFrequencies, hn.ne', Real.norm_eq_abs, abs_sub_comm] using
          (countLatticeApproximation hn p).2.2 i
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst n
        simp [countLatticeFrequencies]
    · exact hrate
  exact tendsto_sub_nhds_zero_iff.mp herror

theorem countLatticeFrequencies_tendsto
    (m : ℕ) (p : FiniteProbabilitySimplex m) :
    Tendsto (fun n => countLatticeFrequencies m n p) atTop (𝓝 p.val) := by
  rw [tendsto_pi_nhds]
  intro i
  exact countLatticeFrequencies_coordinate_tendsto m p i

/- The local categorical law may vary with the sample size.  This version
   keeps the coordinatewise local alternative explicit and upgrades the
   deterministic lattice bound to convergence of the complete frequency
   vector.  It is the finite-count input needed before a moving categorical
   CLT or a projective risk bridge; no uniform probabilistic limit is inferred. -/
theorem countLatticeFrequencies_tendsto_of_varying_target
    (m : ℕ) (p : ℕ → FiniteProbabilitySimplex m)
    {p₀ : FiniteProbabilitySimplex m}
    (hp : ∀ i : Fin (m + 1),
      Tendsto (fun n => (p n).val i) atTop (𝓝 (p₀.val i))) :
    Tendsto (fun n => countLatticeFrequencies m n (p n)) atTop (𝓝 p₀.val) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrate : Tendsto (fun n : ℕ => (m : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (m : ℝ))).mul hinv
  have hcoord (i : Fin (m + 1)) :
      Tendsto (fun n => countLatticeFrequencies m n (p n) i) atTop
        (𝓝 (p₀.val i)) := by
    have hpval_i : Tendsto (fun n => (p n).val i) atTop (𝓝 (p₀.val i)) :=
      hp i
    have herror : Tendsto
        (fun n => countLatticeFrequencies m n (p n) i - (p n).val i)
        atTop (𝓝 0) := by
      apply squeeze_zero_norm (f := fun n =>
        countLatticeFrequencies m n (p n) i - (p n).val i)
        (a := fun n => (m : ℝ) / (n : ℝ))
      intro n
      by_cases hn : 0 < n
      · simpa [countLatticeFrequencies, hn.ne', Real.norm_eq_abs, abs_sub_comm] using
          (countLatticeApproximation hn (p n)).2.2 i
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst n
        simp [countLatticeFrequencies]
      exact hrate
    have hsum := herror.add hpval_i
    simpa only [zero_add, sub_add_cancel] using hsum
  rw [tendsto_pi_nhds]
  intro i
  exact hcoord i

theorem countLatticeHalfL1Approximation_tendsto_zero
    (m : ℕ) (p : FiniteProbabilitySimplex m) :
    Tendsto (fun n => (1 / 2 : ℝ) * ∑ i : Fin (m + 1),
      |p.val i - countLatticeFrequencies m n p i|) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrate : Tendsto (fun n : ℕ => (m : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (m : ℝ))).mul hinv
  apply squeeze_zero (f := fun n : ℕ => (1 / 2 : ℝ) * ∑ i : Fin (m + 1),
      |p.val i - countLatticeFrequencies m n p i|)
    (g := fun n : ℕ => (m : ℝ) / (n : ℝ))
  · intro n
    positivity
  · intro n
    by_cases hn : 0 < n
    · simpa [countLatticeFrequencies, hn.ne'] using
        countLatticeHalfL1Approximation hn p
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      simp [countLatticeFrequencies]
  · exact hrate

/-! ## Categorical normalized count experiment -/

/-- The covariance operator of the nonbaseline categorical counts. -/
def categoricalCountCovarianceOperator (q : CategoricalParameter d) :
    E d →L[ℝ] E d :=
  (operatorMatrix d).symm (categoricalCovariance q.val)

/-- Centered categorical counts, normalized by the square root of the sample
size.  At `n = 0` the scale is zero by the inverse convention. -/
def normalizedCategoricalCountVector (q : CategoricalParameter d) (n : ℕ)
    (S : Dataset (Option (Fin d)) n) : E d :=
  (Real.sqrt (n : ℝ))⁻¹ •
    (categoricalCountVector S - (n : ℝ) • q.val)

/-- The law of the normalized centered categorical count vector. -/
def normalizedCategoricalCountLaw (q : CategoricalParameter d) (n : ℕ) :
    ProbabilityMeasure (E d) :=
  ⟨(iidLaw (categoricalLaw q) n).map (normalizedCategoricalCountVector q n),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

private theorem categoricalCenteredIndicator_secondMoment_operator
    (q : CategoricalParameter d) :
    secondMoment (categoricalCenteredIndicator q)
        (categoricalLaw_memLp q _ 2) = categoricalCountCovarianceOperator q := by
  apply (operatorMatrix d).injective
  rw [categoricalCenteredIndicator_secondMoment]
  change categoricalCovariance (q.val.ofLp) =
    (operatorMatrix d) ((operatorMatrix d).symm (categoricalCovariance q.val.ofLp))
  rw [(operatorMatrix d).apply_symm_apply]

private theorem categoricalCenteredIndicator_bound
    (q : CategoricalParameter d) (a : Option (Fin d)) :
    ‖categoricalCenteredIndicator q a‖ ≤ 1 + ‖q.val‖ := by
  unfold categoricalCenteredIndicator
  calc
    ‖categoricalIndicatorVector a - q.val‖ ≤
        ‖categoricalIndicatorVector a‖ + ‖q.val‖ := norm_sub_le _ _
    _ ≤ 1 + ‖q.val‖ := by
      gcongr
      exact categoricalIndicatorVector_norm_le_one a

/-- The nonbaseline coordinates of every categorical parameter lie in the
unit Euclidean ball, including the zero-dimensional case. -/
theorem categoricalParameter_norm_le_one (q : CategoricalParameter d) :
    ‖q.val‖ ≤ 1 := by
  have hcoord (i : Fin d) : q.val i ≤ 1 := by
    have hi : q.val i ≤ ∑ j, q.val j := by
      exact Finset.single_le_sum (fun j _ => (q.property.1 j).le)
        (Finset.mem_univ i)
    linarith [q.property.2]
  have hsum : ∑ i, (q.val i) ^ 2 ≤ ∑ i, q.val i := by
    exact Finset.sum_le_sum (fun i _ => by
      nlinarith [q.property.1 i, hcoord i])
  have hnormsq : ‖q.val‖ ^ 2 = ∑ i, (q.val i) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq q.val
  nlinarith [norm_nonneg q.val, q.property.2]

/-- Every centered categorical indicator is bounded by the dimension-free
constant `2`. -/
theorem categoricalCenteredIndicator_norm_le_two
    (q : CategoricalParameter d) (a : Option (Fin d)) :
    ‖categoricalCenteredIndicator q a‖ ≤ 2 := by
  calc
    ‖categoricalCenteredIndicator q a‖ ≤ 1 + ‖q.val‖ :=
      categoricalCenteredIndicator_bound q a
    _ ≤ 2 := by
      linarith [categoricalParameter_norm_le_one q]

private theorem inv_sqrt_nat_scale_tendsto_zero :
    Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem nat_inv_sqrt_sq_tendsto_one :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2) atTop (𝓝 1) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop (0 : ℕ)
  have heq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 := by
    filter_upwards [hpos] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hs : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg n)
    field_simp [hnR]
    exact hs.symm
  have heq' : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2) := by
    filter_upwards [heq] with n hn
    exact hn.symm
  exact Filter.Tendsto.congr' heq'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))

/-- The finite-alphabet multinomial CLT.  The covariance factor `A` is
supplied explicitly through its quadratic identity, so singular covariance
and dimension zero remain valid without choosing a matrix square root. -/
theorem normalizedCategoricalCountLaw_tendsto_gaussian
    (q : CategoricalParameter d) (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q t⟫) :
    Tendsto (fun n => normalizedCategoricalCountLaw q n) atTop
      (𝓝 (⟨(stdGaussian (E d)).map A,
        Measure.isProbabilityMeasure_map A.measurable.aemeasurable⟩ :
        ProbabilityMeasure (E d))) := by
  let f : Option (Fin d) → E d := categoricalCenteredIndicator q
  have hf : Measurable f := measurable_of_countable _
  have hbound : ∀ᵐ a ∂categoricalLaw q, ‖f a‖ ≤ 1 + ‖q.val‖ :=
    Filter.Eventually.of_forall (categoricalCenteredIndicator_bound q)
  have hmean : ∫ a, f a ∂categoricalLaw q = 0 :=
    categoricalCenteredIndicator_mean q
  have hscale : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    inv_sqrt_nat_scale_tendsto_zero
  have hvariance : Tendsto
      (fun n : ℕ => (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2) atTop (𝓝 1) :=
    nat_inv_sqrt_sq_tendsto_one
  have hdir : ∀ t : E d, Tendsto
      (fun n : ℕ => ∫ a, ⟪f a, t⟫ ^ 2 ∂categoricalLaw q) atTop
      (𝓝 (‖A.adjoint t‖ ^ 2)) := by
    intro t
    have hquad := secondMoment_quadratic f (categoricalLaw_memLp q _ 2) t
    rw [categoricalCenteredIndicator_secondMoment_operator] at hquad
    have heq : (∫ a, ⟪f a, t⟫ ^ 2 ∂categoricalLaw q) = ‖A.adjoint t‖ ^ 2 := by
      calc
        _ = ⟪t, categoricalCountCovarianceOperator q t⟫ := hquad.symm
        _ = ‖A.adjoint t‖ ^ 2 := (hA t).symm
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall (fun _ => heq.symm))
    exact (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => ‖A.adjoint t‖ ^ 2) atTop
        (𝓝 (‖A.adjoint t‖ ^ 2)))
  have hclt := vectorIIDSumLaw_tendsto_gaussian
    (P := fun _ : ℕ => categoricalLaw q) (X := fun _ => f)
    (hX := fun _ => hf) (hB := (by positivity : 0 ≤ 1 + ‖q.val‖))
    (hb := fun _ => hbound) (h0 := fun _ => hmean)
    (c := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹)
    hscale hvariance A hdir
  apply Filter.Tendsto.congr' ?_ hclt
  filter_upwards [] with n
  apply Subtype.ext
  change (iidLaw (categoricalLaw q) n).map
      (fun S => (Real.sqrt (n : ℝ))⁻¹ • ∑ i, f (S i)) =
    (iidLaw (categoricalLaw q) n).map
      (normalizedCategoricalCountVector q n)
  apply Measure.map_congr
  filter_upwards [] with S
  simp only [normalizedCategoricalCountVector, f]
  simp [categoricalCenteredIndicator,
    Finset.sum_sub_distrib, ← categoricalCountVector_sum, Nat.cast_smul_eq_nsmul]

/-! The abstract-factor statement above is useful when a downstream argument
already has a chosen covariance factor.  The following existence form supplies
one canonically up to the usual Gram-factor nonuniqueness. -/

theorem exists_normalizedCategoricalCountLaw_tendsto_gaussian
    (q : CategoricalParameter d) :
    ∃ A : E d →L[ℝ] E d,
      Tendsto (fun n => normalizedCategoricalCountLaw q n) atTop
        (𝓝 (⟨(stdGaussian (E d)).map A,
          Measure.isProbabilityMeasure_map A.measurable.aemeasurable⟩ :
          ProbabilityMeasure (E d))) := by
  have hpsd : PositiveSemidefinite (categoricalCountCovarianceOperator q) := by
    rw [← categoricalCenteredIndicator_secondMoment_operator]
    exact secondMoment_positiveSemidefinite _ _
  obtain ⟨B, hB⟩ := positiveSemidefinite_exists_gram hpsd
  refine ⟨B.adjoint, normalizedCategoricalCountLaw_tendsto_gaussian q B.adjoint ?_⟩
  intro t
  rw [← hB, gram_inner, real_inner_self_eq_norm_sq]
  simp only [ContinuousLinearMap.adjoint_adjoint]

/-- A covariance factor exists even in dimension zero or for a singular
categorical covariance. The adjoint is on the input test direction. -/
theorem categoricalCountCovarianceOperator_exists_factor (q : CategoricalParameter d) :
    ∃ A : E d →L[ℝ] E d,
      ∀ t, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q t⟫ := by
  have hpsd : PositiveSemidefinite (categoricalCountCovarianceOperator q) := by
    rw [← categoricalCenteredIndicator_secondMoment_operator]
    exact secondMoment_positiveSemidefinite _ _
  obtain ⟨B, hB⟩ := positiveSemidefinite_exists_gram hpsd
  refine ⟨B.adjoint, fun t => ?_⟩
  rw [← hB, gram_inner, real_inner_self_eq_norm_sq]
  simp only [ContinuousLinearMap.adjoint_adjoint]

/-- One fixed factor of the actual categorical covariance. -/
def categoricalCountCovarianceFactor (q : CategoricalParameter d) : E d →L[ℝ] E d :=
  Classical.choose (categoricalCountCovarianceOperator_exists_factor q)

theorem categoricalCountCovarianceFactor_spec (q : CategoricalParameter d) (t : E d) :
    ‖(categoricalCountCovarianceFactor q).adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q t⟫ :=
  Classical.choose_spec (categoricalCountCovarianceOperator_exists_factor q) t

end FormalDP


/-!
# Statistics / Models / Categorical / CountLimits

This module records the triangular-array categorical count CLT needed when
the categorical parameter varies with the sample size.  The covariance
convergence and the common boundedness envelope are explicit inputs; no
profile kernel or privacy attainment is inferred here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology RealInnerProductSpace

namespace FormalDP

variable {d : ℕ}

def normalizedCategoricalCountVectorVarying
    (q : ℕ → CategoricalParameter d) (n : ℕ)
    (S : Dataset (Option (Fin d)) n) : E d :=
  (Real.sqrt (n : ℝ))⁻¹ •
    (categoricalCountVector S - (n : ℝ) • (q n).val)

def normalizedCategoricalCountLawVarying
    (q : ℕ → CategoricalParameter d) (n : ℕ) : ProbabilityMeasure (E d) :=
  ⟨(iidLaw (categoricalLaw (q n)) n).map
      (normalizedCategoricalCountVectorVarying q n),
    Measure.isProbabilityMeasure_map
      (measurable_of_countable _).aemeasurable⟩

/-- Convergence of categorical parameters supplies the directional covariance
limit required by the moving triangular-array CLT. -/
theorem categoricalCountCovarianceOperator_quadratic_tendsto_of_parameter_tendsto
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀)) :
    ∀ t : E d, Tendsto
      (fun n => ⟪t, categoricalCountCovarianceOperator (q n) t⟫)
      atTop (𝓝 (⟪t, categoricalCountCovarianceOperator q₀ t⟫)) := by
  intro t
  have hcont : Continuous (fun q : CategoricalParameter d =>
      ⟪t, categoricalCountCovarianceOperator q t⟫) := by
    unfold categoricalCountCovarianceOperator categoricalCovariance
    fun_prop
  exact hcont.continuousAt.tendsto.comp hq

/-- A moving categorical row with any diverging sample size. Parameter
convergence supplies both the common envelope and all covariance limits. -/
theorem categoricalIIDSumLaw_tendsto_gaussian_of_rowSize
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    {v : ℝ} (hv : 0 ≤ v)
    (hvar : Tendsto (fun n => (m n : ℝ) * c n ^ 2) atTop (𝓝 v)) :
    Tendsto (fun n => vectorIIDSumLaw (categoricalLaw (q n))
      (categoricalCenteredIndicator (q n)) (measurable_of_countable _) (m n) (c n)) atTop
      (𝓝 (⟨(stdGaussian (E d)).map
        (fun z => Real.sqrt v • categoricalCountCovarianceFactor q₀ z),
        Measure.isProbabilityMeasure_map (by fun_prop)⟩ : ProbabilityMeasure (E d))) := by
  apply vectorIIDSumLaw_tendsto_scaled_gaussian_of_rowSize
    (fun n => categoricalLaw (q n)) (fun n => categoricalCenteredIndicator (q n))
    (fun _ => measurable_of_countable _) (by norm_num : (0 : ℝ) ≤ 2)
    (fun n => Eventually.of_forall (categoricalCenteredIndicator_norm_le_two (q n)))
    (fun n => categoricalCenteredIndicator_mean (q n)) m hm c hc hv hvar
  intro t
  have hlim := categoricalCountCovarianceOperator_quadratic_tendsto_of_parameter_tendsto
    q q₀ hq t
  rw [← categoricalCountCovarianceFactor_spec q₀ t] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have he := secondMoment_quadratic (categoricalCenteredIndicator (q n))
    (categoricalLaw_memLp (q n) _ 2) t
  rw [categoricalCenteredIndicator_secondMoment_operator] at he
  exact he

theorem normalizedCategoricalCountLawVarying_tendsto_gaussian
    (q : ℕ → CategoricalParameter d) (A : E d →L[ℝ] E d)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ a ∂categoricalLaw (q n),
      ‖categoricalCenteredIndicator (q n) a‖ ≤ B)
    (hcov : ∀ t : E d, Tendsto
      (fun n => ⟪t, categoricalCountCovarianceOperator (q n) t⟫)
      atTop (𝓝 (‖A.adjoint t‖ ^ 2))) :
    Tendsto (fun n => normalizedCategoricalCountLawVarying q n) atTop
      (𝓝 (⟨(stdGaussian (E d)).map A,
        Measure.isProbabilityMeasure_map A.measurable.aemeasurable⟩ :
          ProbabilityMeasure (E d))) := by
  let f : ℕ → Option (Fin d) → E d := fun n => categoricalCenteredIndicator (q n)
  have hf : ∀ n, Measurable (f n) := fun n => measurable_of_countable _
  have h0 : ∀ n, ∫ a, f n a ∂categoricalLaw (q n) = 0 := by
    intro n
    exact categoricalCenteredIndicator_mean (q n)
  have hdir : ∀ t : E d, Tendsto
      (fun n => ∫ a, ⟪f n a, t⟫ ^ 2 ∂categoricalLaw (q n)) atTop
      (𝓝 (‖A.adjoint t‖ ^ 2)) := by
    intro t
    have heq : ∀ n, (∫ a, ⟪f n a, t⟫ ^ 2 ∂categoricalLaw (q n)) =
        ⟪t, categoricalCountCovarianceOperator (q n) t⟫ := by
      intro n
      have hquad := secondMoment_quadratic (f n)
        (categoricalLaw_memLp (q n) _ 2) t
      have hsecond : secondMoment (f n) (categoricalLaw_memLp (q n) _ 2) =
          categoricalCountCovarianceOperator (q n) := by
        apply (operatorMatrix d).injective
        rw [categoricalCenteredIndicator_secondMoment]
        change categoricalCovariance (q n).val =
          (operatorMatrix d) ((operatorMatrix d).symm (categoricalCovariance (q n).val))
        rw [(operatorMatrix d).apply_symm_apply]
      rw [hsecond] at hquad
      exact hquad.symm
    apply (hcov t).congr'
    filter_upwards [] with n
    exact (heq n).symm
  have hclt := vectorIIDSumLaw_tendsto_gaussian
    (P := fun n : ℕ => categoricalLaw (q n)) (X := f)
    hf hB hbound h0
    (c := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹)
    (by
      apply tendsto_inv_atTop_zero.comp
      exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (by
      have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
      have heq : ∀ᶠ n : ℕ in atTop,
          (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 := by
        filter_upwards [hpos] with n hn
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp [hnR]
        exact (Real.sq_sqrt (Nat.cast_nonneg n)).symm
      have heq' : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop]
          (fun n : ℕ => (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2) := by
        filter_upwards [heq] with n hn
        exact hn.symm
      exact Filter.Tendsto.congr' heq'
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
    A hdir
  apply Filter.Tendsto.congr' ?_ hclt
  filter_upwards [] with n
  apply Subtype.ext
  change (iidLaw (categoricalLaw (q n)) n).map
      (fun S => (Real.sqrt (n : ℝ))⁻¹ • ∑ i, f n (S i)) =
    (iidLaw (categoricalLaw (q n)) n).map
      (normalizedCategoricalCountVectorVarying q n)
  apply Measure.map_congr
  filter_upwards [] with S
  simp only [normalizedCategoricalCountVectorVarying, f]
  simp [categoricalCenteredIndicator,
    Finset.sum_sub_distrib, ← categoricalCountVector_sum, Nat.cast_smul_eq_nsmul]

/-- Moving categorical CLT with the boundedness and covariance hypotheses
discharged from convergence of the categorical parameters. -/
theorem normalizedCategoricalCountLawVarying_tendsto_gaussian_of_parameter_tendsto
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫) :
    Tendsto (fun n => normalizedCategoricalCountLawVarying q n) atTop
      (𝓝 (⟨(stdGaussian (E d)).map A,
        Measure.isProbabilityMeasure_map A.measurable.aemeasurable⟩ :
        ProbabilityMeasure (E d))) := by
  apply normalizedCategoricalCountLawVarying_tendsto_gaussian q A 2 (by norm_num)
  · intro n
    exact Filter.Eventually.of_forall (categoricalCenteredIndicator_norm_le_two (q n))
  · intro t
    have hcov :=
      categoricalCountCovarianceOperator_quadratic_tendsto_of_parameter_tendsto q q₀ hq t
    simpa [hA t] using hcov

/-! ## Local alternatives as translated count states -/

/-- The normalized count state with a deterministic local mean shift.  The
shift is kept separate from the centered triangular-array law so that the
CLT assumptions and the local-alternative centering remain independently
visible. -/
def normalizedCategoricalCountLawVaryingShifted
    (q : ℕ → CategoricalParameter d) (μ : ℕ → E d) (n : ℕ) :
    ProbabilityMeasure (E d) :=
  ⟨(normalizedCategoricalCountLawVarying q n : Measure (E d)).map (μ n + ·),
    Measure.isProbabilityMeasure_map
      (show Measurable (μ n + ·) by fun_prop).aemeasurable⟩

/-- The Gaussian state translated by a limiting deterministic local mean. -/
def translatedCategoricalGaussianLaw
    (A : E d →L[ℝ] E d) (μ : E d) : ProbabilityMeasure (E d) :=
  let G : ProbabilityMeasure (E d) :=
    ⟨(stdGaussian (E d)).map A,
      Measure.isProbabilityMeasure_map A.measurable.aemeasurable⟩
  ⟨(G : Measure (E d)).map (μ + ·),
    Measure.isProbabilityMeasure_map
      (show Measurable (μ + ·) by fun_prop).aemeasurable⟩

@[simp] theorem normalizedCategoricalCountLawVaryingShifted_coe
    (q : ℕ → CategoricalParameter d) (μ : ℕ → E d) (n : ℕ) :
    (normalizedCategoricalCountLawVaryingShifted q μ n : Measure (E d)) =
      (normalizedCategoricalCountLawVarying q n : Measure (E d)).map (μ n + ·) := rfl

@[simp] theorem translatedCategoricalGaussianLaw_coe
    (A : E d →L[ℝ] E d) (μ : E d) :
    (translatedCategoricalGaussianLaw A μ : Measure (E d)) =
      (((stdGaussian (E d)).map A : Measure (E d)).map (μ + ·)) := by
  rfl

/-- A zero covariance factor gives the point mass at the specified mean. -/
@[simp] theorem translatedCategoricalGaussianLaw_zero (b : E d) :
    translatedCategoricalGaussianLaw 0 b = ⟨Measure.dirac b, inferInstance⟩ := by
  apply Subtype.ext
  change ((stdGaussian (E d)).map (fun _ : E d => (0 : E d))).map (b + ·) = Measure.dirac b
  simp [Measure.map_const]

/-- The characteristic function of a scaled covariance factor and mean. -/
theorem charFun_translatedCategoricalGaussianLaw_scaled
    (A : E d →L[ℝ] E d) {v : ℝ} (hv : 0 ≤ v) (b t : E d) :
    charFun (translatedCategoricalGaussianLaw (Real.sqrt v • A) b : Measure (E d)) t =
      Complex.exp (-(v : ℂ) * (‖A.adjoint t‖ ^ 2 : ℝ) / 2) *
        Complex.exp ((⟪b, t⟫ : ℝ) * Complex.I) := by
  rw [translatedCategoricalGaussianLaw_coe, charFun_map_const_add]
  have he : charFun ((stdGaussian (E d)).map (Real.sqrt v • A)) t =
      charFun (stdGaussian (E d)) ((Real.sqrt v • A).adjoint t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp only [← ContinuousLinearMap.adjoint_inner_right]
  rw [he, charFun_stdGaussian]
  have hadj : (Real.sqrt v • A).adjoint = Real.sqrt v • A.adjoint :=
    map_smul (ContinuousLinearMap.adjoint (𝕜 := ℝ)) _ _
  rw [hadj]
  simp only [smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg v), mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hv]
  congr 2
  push_cast
  ring

/-- Independent Gaussian states with the same covariance shape add their
variance multipliers, even when that covariance is singular or zero. -/
theorem translatedCategoricalGaussianLaw_add
    (A : E d →L[ℝ] E d) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (b c : E d) :
    additiveOutputProbabilityMeasure
      (translatedCategoricalGaussianLaw (Real.sqrt v • A) b)
      (translatedCategoricalGaussianLaw (Real.sqrt w • A) c) =
      translatedCategoricalGaussianLaw (Real.sqrt (v + w) • A) (b + c) := by
  apply Subtype.ext
  change (additiveOutputProbabilityMeasure
      (translatedCategoricalGaussianLaw (Real.sqrt v • A) b)
      (translatedCategoricalGaussianLaw (Real.sqrt w • A) c) : Measure (E d)) =
    (translatedCategoricalGaussianLaw (Real.sqrt (v + w) • A) (b + c) : Measure (E d))
  apply Measure.ext_of_charFun
  funext t
  change charFun (((translatedCategoricalGaussianLaw (Real.sqrt v • A) b : Measure (E d)).prod
    (translatedCategoricalGaussianLaw (Real.sqrt w • A) c)).map (fun z => z.1 + z.2)) t = _
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply,
    charFun_translatedCategoricalGaussianLaw_scaled A hv,
    charFun_translatedCategoricalGaussianLaw_scaled A hw,
    charFun_translatedCategoricalGaussianLaw_scaled A (add_nonneg hv hw)]
  rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> simp only [inner_add_left, Complex.ofReal_add] <;> ring

/-- The canonical categorical Gaussian has the actual count covariance,
not its square: the map of the standard Gaussian uses a covariance factor. -/
theorem charFun_categoricalCountGaussian (q : CategoricalParameter d) (t : E d) :
    charFun (translatedCategoricalGaussianLaw (categoricalCountCovarianceFactor q) 0 :
      Measure (E d)) t = Complex.exp (- (⟪t, categoricalCountCovarianceOperator q t⟫ : ℝ) / 2) := by
  rw [translatedCategoricalGaussianLaw_coe]
  simp only [zero_add, Measure.map_id']
  have he : charFun ((stdGaussian (E d)).map (categoricalCountCovarianceFactor q)) t =
      charFun (stdGaussian (E d)) ((categoricalCountCovarianceFactor q).adjoint t) := by
    rw [charFun_apply, charFun_apply,
      integral_map (categoricalCountCovarianceFactor q).measurable.aemeasurable (by fun_prop)]
    simp only [← ContinuousLinearMap.adjoint_inner_right]
  rw [he, charFun_stdGaussian, ← Complex.ofReal_pow, categoricalCountCovarianceFactor_spec]

/- The state limit used in the transition-regime proof.  It is a genuine
   moving local-alternative bridge: only convergence of the deterministic
   shifts is added to the centered triangular-array CLT. -/
theorem normalizedCategoricalCountLawVaryingShifted_tendsto_gaussian
    (q : ℕ → CategoricalParameter d) (A : E d →L[ℝ] E d)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ a ∂categoricalLaw (q n),
      ‖categoricalCenteredIndicator (q n) a‖ ≤ B)
    (hcov : ∀ t : E d, Tendsto
      (fun n => ⟪t, categoricalCountCovarianceOperator (q n) t⟫)
      atTop (𝓝 (‖A.adjoint t‖ ^ 2)))
    (μ : ℕ → E d) (μ_lim : E d)
    (hμ : Tendsto μ atTop (𝓝 μ_lim)) :
    Tendsto (fun n => normalizedCategoricalCountLawVaryingShifted q μ n) atTop
      (𝓝 (translatedCategoricalGaussianLaw A μ_lim)) := by
  have hclt := normalizedCategoricalCountLawVarying_tendsto_gaussian
    q A B hB hbound hcov
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have hbase := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hclt t
  have hphase : Tendsto
      (fun n => Complex.exp ((⟪μ n, t⟫ : ℝ) * Complex.I)) atTop
      (𝓝 (Complex.exp ((⟪μ_lim, t⟫ : ℝ) * Complex.I))) := by
    apply Complex.continuous_exp.tendsto _ |>.comp
    have hi_cont : Continuous (fun x : E d => ⟪x, t⟫) :=
      continuous_id.inner continuous_const
    have hi : Tendsto (fun n => ⟪μ n, t⟫) atTop (𝓝 ⟪μ_lim, t⟫) :=
      hi_cont.continuousAt.tendsto.comp hμ
    exact ((Complex.continuous_ofReal.tendsto _).comp hi).mul_const Complex.I
  have hprod := hbase.mul hphase
  have hleft :
      (fun n => charFun
        (normalizedCategoricalCountLawVaryingShifted q μ n : Measure (E d)) t) =
        (fun n => charFun
          (normalizedCategoricalCountLawVarying q n : Measure (E d)) t *
            Complex.exp ((⟪μ n, t⟫ : ℝ) * Complex.I)) := by
    funext n
    rw [normalizedCategoricalCountLawVaryingShifted_coe,
      charFun_map_const_add]
  have hright :
      charFun (translatedCategoricalGaussianLaw A μ_lim : Measure (E d)) t =
        charFun ((stdGaussian (E d)).map A) t *
          Complex.exp ((⟪μ_lim, t⟫ : ℝ) * Complex.I) := by
    rw [translatedCategoricalGaussianLaw_coe, charFun_map_const_add]
  rw [hleft, hright]
  exact hprod

/-- Shifted moving categorical CLT with the boundedness and covariance
hypotheses discharged from convergence of the categorical parameters. -/
theorem normalizedCategoricalCountLawVaryingShifted_tendsto_gaussian_of_parameter_tendsto
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (μ : ℕ → E d) (μ_lim : E d)
    (hμ : Tendsto μ atTop (𝓝 μ_lim)) :
    Tendsto (fun n => normalizedCategoricalCountLawVaryingShifted q μ n) atTop
      (𝓝 (translatedCategoricalGaussianLaw A μ_lim)) := by
  apply normalizedCategoricalCountLawVaryingShifted_tendsto_gaussian
    q A 2 (by norm_num) (μ := μ) (μ_lim := μ_lim)
  · intro n
    exact Filter.Eventually.of_forall (categoricalCenteredIndicator_norm_le_two (q n))
  · intro t
    have hcov :=
      categoricalCountCovarianceOperator_quadratic_tendsto_of_parameter_tendsto q q₀ hq t
    simpa [hA t] using hcov
  · exact hμ

end FormalDP
