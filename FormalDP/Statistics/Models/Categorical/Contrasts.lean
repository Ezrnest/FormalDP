import FormalDP.Statistics.Models.Categorical.Model

/-! Scalar coefficient contrasts in the actual categorical model.
The affine target, its score calibration, unique centered statistic, variance
and full-space normalization are independent of privacy. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP
variable {d : ℕ}

/-- Full categorical coefficient target, with `none` the baseline category. -/
def categoricalContrast (c : Option (Fin d) → ℝ) (q : E d) : ℝ :=
  ∑ j, categoricalWeight q j * c j

/-- The derivative in free coordinates retains every category coefficient. -/
def categoricalContrastDerivative (c : Option (Fin d) → ℝ) : E d →L[ℝ] ℝ :=
  ∑ j, c j • categoricalWeightDerivative j

theorem categoricalContrastDerivative_apply (c : Option (Fin d) → ℝ) (h : E d) :
    categoricalContrastDerivative c h = ∑ i, (c (some i) - c none) * h i := by
  simp [categoricalContrastDerivative, categoricalWeightDerivative,
    Fintype.sum_option, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

theorem categoricalContrast_affine (c : Option (Fin d) → ℝ) (q : E d) :
    categoricalContrast c q = c none + categoricalContrastDerivative c q := by
  rw [categoricalContrastDerivative_apply]
  simp [categoricalContrast, categoricalWeight, Fintype.sum_option,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_comm]
  ring

theorem categoricalContrast_hasFDerivAt (c : Option (Fin d) → ℝ) (q : E d) :
    HasFDerivAt (categoricalContrast c) (categoricalContrastDerivative c) q := by
  have h : HasFDerivAt (fun x : E d => c none + categoricalContrastDerivative c x)
      (categoricalContrastDerivative c) q :=
    (categoricalContrastDerivative c).hasFDerivAt.const_add (c none)
  convert h using 1
  funext x
  exact categoricalContrast_affine c x

theorem categoricalContrast_mean (c : Option (Fin d) → ℝ) (q : CategoricalParameter d) :
    (∫ j, c j ∂categoricalLaw q) = categoricalContrast c q.val := by
  rw [categoricalLaw_integral]
  rfl

/-- The actual score pairing of any statistic is its coefficient contrast. -/
theorem categoricalContrast_score_pairing (c : Option (Fin d) → ℝ)
    (q : CategoricalParameter d) (h : E d) :
    (∫ j, ⟪categoricalScoreVector q j, h⟫ * c j ∂categoricalLaw q) =
      categoricalContrastDerivative c h := by
  rw [categoricalLaw_integral]
  simp only [categoricalContrastDerivative, sum_apply,
    smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [categoricalWeightDerivative_score]
  ring

theorem categoricalContrastDerivative_basis (c : Option (Fin d) → ℝ) (i : Fin d) :
    categoricalContrastDerivative c (EuclideanSpace.basisFun (Fin d) ℝ i) =
      c (some i) - c none := by
  simp [categoricalContrastDerivative_apply, EuclideanSpace.basisFun_apply]

/-- In the saturated categorical model, centered all-direction calibration
uniquely determines the statistic, including its values at every category. -/
theorem categoricalContrast_centered_unique (c g : Option (Fin d) → ℝ)
    (q : CategoricalParameter d) (hmean : (∫ j, g j ∂categoricalLaw q) = 0)
    (hcal : ∀ h : E d, (∫ j, ⟪categoricalScoreVector q j, h⟫ * g j ∂categoricalLaw q) =
      categoricalContrastDerivative c h) :
    g = fun j => c j - categoricalContrast c q.val := by
  have hdiff (i : Fin d) : g (some i) - g none = c (some i) - c none := by
    have h := hcal (EuclideanSpace.basisFun (Fin d) ℝ i)
    simpa only [categoricalContrast_score_pairing, categoricalContrastDerivative_basis] using h
  have hg (j : Option (Fin d)) : g j = c j + (g none - c none) := by
    cases j with
    | none => ring
    | some i => linarith [hdiff i]
  have hconst : categoricalContrast c q.val + (g none - c none) = 0 := by
    rw [show g = fun j => c j + (g none - c none) from funext hg,
      integral_add ((categoricalLaw_memLp q c 1).integrable le_rfl) (integrable_const _),
      categoricalContrast_mean] at hmean
    simpa using hmean
  funext j
  rw [hg]
  linarith

/-- The globally centered contrast is the actual zero-mean calibrated statistic. -/
theorem categoricalContrast_centered_calibration (c : Option (Fin d) → ℝ)
    (q : CategoricalParameter d) :
    (∫ j, (c j - categoricalContrast c q.val) ∂categoricalLaw q) = 0 ∧
    ∀ h : E d, (∫ j, ⟪categoricalScoreVector q j, h⟫ *
      (c j - categoricalContrast c q.val) ∂categoricalLaw q) = categoricalContrastDerivative c h := by
  constructor
  · rw [integral_sub ((categoricalLaw_memLp q c 1).integrable le_rfl) (integrable_const _),
      categoricalContrast_mean]
    simp
  · intro h
    rw [categoricalContrast_score_pairing]
    simp only [categoricalContrastDerivative_apply]
    congr 1
    funext i
    ring

/-- Exact coefficient variance, at the actual categorical probability law. -/
theorem categoricalContrast_variance (c : Option (Fin d) → ℝ) (q : CategoricalParameter d) :
    variance c (categoricalLaw q) =
      ∑ j, categoricalWeight q.val j * (c j - categoricalContrast c q.val) ^ 2 := by
  rw [variance_eq_integral ((categoricalLaw_memLp q c 2).aestronglyMeasurable.aemeasurable),
    categoricalContrast_mean, categoricalLaw_integral]
  rfl


/-- Centering changes no global range width. -/
theorem categoricalContrast_centered_oscillation (c : Option (Fin d) → ℝ) (m : ℝ) :
    scalarOscillation (fun j => c j - m) = scalarOscillation c := by
  have hc := diameterLE_scalarOscillation c (Set.finite_range c).bddAbove (Set.finite_range c).bddBelow
  let g := fun j => c j - m
  have hg := diameterLE_scalarOscillation g (Set.finite_range g).bddAbove (Set.finite_range g).bddBelow
  apply le_antisymm
  · apply scalarOscillation_le_of_diameterLE
    intro j k
    simpa only [sub_sub_sub_cancel_right] using hc j k
  · apply scalarOscillation_le_of_diameterLE
    intro j k
    simpa only [g, sub_sub_sub_cancel_right] using hg j k

theorem categoricalContrast_oscillation_nonneg (c : Option (Fin d) → ℝ) :
    0 ≤ scalarOscillation c :=
  scalarOscillation_nonneg c (Set.finite_range c).bddAbove (Set.finite_range c).bddBelow

/-- Zero width means that the target is known, including a one-category model. -/
theorem categoricalContrast_oscillation_eq_zero_iff (c : Option (Fin d) → ℝ) :
    scalarOscillation c = 0 ↔ ∀ j, c j = c none := by
  constructor
  · intro hz j
    have h := diameterLE_scalarOscillation c (Set.finite_range c).bddAbove
      (Set.finite_range c).bddBelow j none
    rw [hz, Real.norm_eq_abs] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  · intro h
    have he : c = fun _ => c none := funext h
    rw [he]
    simp [scalarOscillation]

theorem categoricalContrastDerivative_eq_zero_iff (c : Option (Fin d) → ℝ) :
    categoricalContrastDerivative c = 0 ↔ ∀ j, c j = c none := by
  constructor
  · intro hz j
    cases j with
    | none => rfl
    | some i =>
      have h := categoricalContrastDerivative_basis c i
      rw [hz, zero_apply] at h
      linarith
  · intro h
    ext x
    simp [categoricalContrastDerivative_apply, h]


/-- A deterministic range center, independent of the population parameter. -/
def categoricalContrastMidpoint (c : Option (Fin d) → ℝ) : ℝ :=
  (sSup (range c) + sInf (range c)) / 2

/-- Normalize coefficients to a globally half-bounded statistic. A zero
width is totalized by zero and will restore the known constant target. -/
def categoricalContrastNormalized (c : Option (Fin d) → ℝ) (j : Option (Fin d)) : ℝ :=
  (c j - categoricalContrastMidpoint c) / scalarOscillation c

theorem categoricalContrastNormalized_abs_le (c : Option (Fin d) → ℝ) (j : Option (Fin d)) :
    |categoricalContrastNormalized c j| ≤ 1 / 2 := by
  by_cases hz : scalarOscillation c = 0
  · simp [categoricalContrastNormalized, hz]
  have hD : 0 < scalarOscillation c := lt_of_le_of_ne (categoricalContrast_oscillation_nonneg c) (Ne.symm hz)
  have hu := le_csSup (Set.finite_range c).bddAbove (Set.mem_range_self j)
  have hl := csInf_le (Set.finite_range c).bddBelow (Set.mem_range_self j)
  rw [categoricalContrastNormalized, abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
  dsimp [categoricalContrastMidpoint, scalarOscillation]
  constructor <;> linarith

theorem categoricalContrastNormalized_restore (c : Option (Fin d) → ℝ) (j : Option (Fin d)) :
    categoricalContrastMidpoint c + scalarOscillation c * categoricalContrastNormalized c j = c j := by
  by_cases hz : scalarOscillation c = 0
  · have hc := (categoricalContrast_oscillation_eq_zero_iff c).mp hz
    have he : c = fun _ => c none := funext hc
    rw [hz, zero_mul, add_zero]
    rw [he]
    simp [categoricalContrastMidpoint]
  · unfold categoricalContrastNormalized
    field_simp
    ring

theorem categoricalContrastNormalized_mean (c : Option (Fin d) → ℝ) (q : CategoricalParameter d) :
    categoricalContrastMidpoint c + scalarOscillation c *
      (∫ j, categoricalContrastNormalized c j ∂categoricalLaw q) = categoricalContrast c q.val := by
  rw [← categoricalContrast_mean]
  have hfi := (categoricalLaw_memLp q (categoricalContrastNormalized c) 1).integrable le_rfl
  calc
    _ = ∫ j, (categoricalContrastMidpoint c + scalarOscillation c * categoricalContrastNormalized c j)
        ∂categoricalLaw q := by
      rw [integral_add (integrable_const _) (hfi.const_mul _), integral_const_mul]
      simp
    _ = _ := integral_congr_ae (ae_of_all _ (categoricalContrastNormalized_restore c))

theorem categoricalContrastNormalized_score_pairing (c : Option (Fin d) → ℝ)
    (q : CategoricalParameter d) (h : E d) :
    (∫ j, ⟪categoricalScoreVector q j, h⟫ * categoricalContrastNormalized c j ∂categoricalLaw q) =
      categoricalContrastDerivative c h / scalarOscillation c := by
  rw [categoricalContrast_score_pairing, categoricalContrastDerivative_apply,
    categoricalContrastDerivative_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [categoricalContrastNormalized]
  ring


/-- Attained global endpoints compute the range width without essential bounds. -/
theorem categoricalContrast_oscillation_of_endpoints (c : Option (Fin d) → ℝ)
    (l r : ℝ) (hb : ∀ j, l ≤ c j ∧ c j ≤ r)
    (hl : ∃ j, c j = l) (hr : ∃ j, c j = r) : scalarOscillation c = r - l := by
  have hu : sSup (range c) = r := le_antisymm
    (csSup_le (range_nonempty c) (by rintro _ ⟨j, rfl⟩; exact (hb j).2))
    (le_csSup (Set.finite_range c).bddAbove hr)
  have hd : sInf (range c) = l := le_antisymm
    (csInf_le (Set.finite_range c).bddBelow hl)
    (le_csInf (range_nonempty c) (by rintro _ ⟨j, rfl⟩; exact (hb j).1))
  simp only [scalarOscillation, hu, hd]

/-- A nonempty proper subset probability has unit coefficient width. -/
theorem categoricalContrast_indicator_oscillation (S : Finset (Option (Fin d)))
    (hS : S.Nonempty) (hSc : ∃ j, j ∉ S) :
    scalarOscillation (fun j => if j ∈ S then (1 : ℝ) else 0) = 1 := by
  obtain ⟨i, hi⟩ := hS
  obtain ⟨j, hj⟩ := hSc
  simpa using categoricalContrast_oscillation_of_endpoints
    (fun j => if j ∈ S then (1 : ℝ) else 0) 0 1
    (by intro k; split_ifs <;> norm_num) ⟨j, by simp [hj]⟩ ⟨i, by simp [hi]⟩

/-- A difference between two distinct category probabilities has width two. -/
theorem categoricalContrast_difference_oscillation (i j : Option (Fin d)) (hij : i ≠ j) :
    scalarOscillation (fun k => (if k = i then (1 : ℝ) else 0) -
      (if k = j then 1 else 0)) = 2 := by
  simpa only [show (1 : ℝ) - -1 = 2 by norm_num] using categoricalContrast_oscillation_of_endpoints
    (fun k => (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)) (-1) 1
    (by intro k; split_ifs <;> norm_num)
    ⟨j, by simp [hij.symm]⟩ ⟨i, by simp [hij]⟩

end FormalDP
