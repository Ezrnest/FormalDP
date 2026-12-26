import FormalDP.Statistics.Models.StratifiedBinary
import FormalDP.Statistics.Models.Categorical.Regularity

/-!
# Exact categorical coordinates for stratified binary observations

The bijection retains all protected `(stratum, outcome)` records. Closed-cube
laws and interior differentiability are separate: total categorical coordinates
use a fixed fallback only outside the open parameter domain.
Source: the finite-alphabet reduction in Section S9 of the DP supplement.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Matrix Topology
namespace FormalDP

def stratifiedBinaryDomain (m : ℕ) : Set (E m) := {θ | ∀ i, θ i ∈ Set.Ioo (0 : ℝ) 1}

theorem stratifiedBinaryDomain_isOpen (m : ℕ) : IsOpen (stratifiedBinaryDomain m) := by
  have he : stratifiedBinaryDomain m = ⋂ i : Fin m, (fun θ : E m => θ i) ⁻¹' Set.Ioo 0 1 := by
    ext θ
    simp [stratifiedBinaryDomain]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (by fun_prop))

/-- The actual closed-cube parameter associated with an interior vector. -/
def stratifiedBinaryInteriorParameter {m : ℕ} (θ : stratifiedBinaryDomain m) :
    StratifiedBinaryParameter m := fun i => ⟨θ.val i, (θ.property i).1.le, (θ.property i).2.le⟩

def stratifiedBinaryParameterVector {m : ℕ} (θ : StratifiedBinaryParameter m) : E m :=
  WithLp.toLp 2 (fun i => (θ i).val)

/-- The balanced center, as an actual interior parameter. -/
def stratifiedBinaryInteriorCenter (m : ℕ) : stratifiedBinaryDomain m :=
  ⟨WithLp.toLp 2 (fun _ => 1/2), fun _ => by constructor <;> norm_num⟩

theorem stratifiedBinaryInteriorParameter_center (m : ℕ) :
    stratifiedBinaryInteriorParameter (stratifiedBinaryInteriorCenter m) =
      stratifiedBinaryCenter m := rfl

theorem stratifiedBinaryParameterVector_interior {m : ℕ} (θ : stratifiedBinaryDomain m) :
    stratifiedBinaryParameterVector (stratifiedBinaryInteriorParameter θ) = θ.val := rfl

namespace StratifiedBinaryDesign
variable {m d : ℕ} (D : StratifiedBinaryDesign m)

include D in
theorem dimension_pos : 0 < m := by
  by_contra hn
  have hm : m = 0 := Nat.eq_zero_of_not_pos hn
  subst m
  have h := D.sum_one
  simp at h

/-- A full bijection to the baseline-category representation used by the
finite-alphabet limit library; the omitted coordinate is restored explicitly. -/
def recordEquiv : StratifiedBinaryRecord m ≃ Option (Fin (2*m-1)) :=
  Fintype.equivOfCardEq (by
    have hm := D.dimension_pos
    simp only [StratifiedBinaryRecord, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_option]
    omega)

/-- Affine category masses extended to the ambient parameter vector space. -/
def affineMass (θ : E m) (x : StratifiedBinaryRecord m) : ℝ :=
  D.weight x.1 * if x.2 then θ x.1 else 1 - θ x.1

theorem affineMass_sum (θ : E m) : ∑ x, D.affineMass θ x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [affineMass, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  convert D.sum_one using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem affineMass_interior (θ : stratifiedBinaryDomain m) (x : StratifiedBinaryRecord m) :
    D.affineMass θ.val x = D.recordWeight (stratifiedBinaryInteriorParameter θ) x := rfl

theorem affineMass_pos {θ : E m} (hθ : θ ∈ stratifiedBinaryDomain m)
    (x : StratifiedBinaryRecord m) : 0 < D.affineMass θ x := by
  apply mul_pos (D.positive _)
  change 0 < if x.2 then θ x.1 else 1 - θ x.1
  split
  · exact (hθ _).1
  · exact sub_pos.mpr (hθ _).2

variable (e : StratifiedBinaryRecord m ≃ Option (Fin d))

/-- All nonbaseline masses, in the same order as the encoded records. -/
def categoricalCoordinates (θ : E m) : E d :=
  WithLp.toLp 2 (fun i => D.affineMass θ (e.symm (some i)))

theorem categoricalCoordinates_weight (θ : E m) (a : Option (Fin d)) :
    categoricalWeight (D.categoricalCoordinates e θ) a = D.affineMass θ (e.symm a) := by
  cases a with
  | some i => rfl
  | none =>
    have hs := (e.symm.sum_comp (D.affineMass θ)).trans (D.affineMass_sum θ)
    rw [Fintype.sum_option] at hs
    change 1 - ∑ i, D.affineMass θ (e.symm (some i)) = D.affineMass θ (e.symm none)
    linarith

theorem categoricalCoordinates_mem {θ : E m} (hθ : θ ∈ stratifiedBinaryDomain m) :
    D.categoricalCoordinates e θ ∈ openCategoricalSimplex d := by
  constructor
  · intro i
    exact D.affineMass_pos hθ (e.symm (some i))
  · have hb := D.categoricalCoordinates_weight e θ none
    have hp := D.affineMass_pos hθ (e.symm none)
    change 1 - ∑ i, D.categoricalCoordinates e θ i = _ at hb
    linarith

/-- The full closed cube is encoded without replacing boundary probabilities. -/
def closedCategoricalParameter (θ : StratifiedBinaryParameter m) : ClosedCategoricalParameter d := by
  refine ⟨D.categoricalCoordinates e (stratifiedBinaryParameterVector θ), ?_, ?_⟩
  · intro i
    exact D.recordWeight_nonneg θ (e.symm (some i))
  · have hb := D.categoricalCoordinates_weight e (stratifiedBinaryParameterVector θ) none
    have hp := D.recordWeight_nonneg θ (e.symm none)
    change 1 - ∑ i, D.categoricalCoordinates e (stratifiedBinaryParameterVector θ) i =
      D.recordWeight θ (e.symm none) at hb
    linarith

theorem closedCategoricalParameter_weight (θ : StratifiedBinaryParameter m) (a : Option (Fin d)) :
    categoricalWeight (D.closedCategoricalParameter e θ).val a = D.recordWeight θ (e.symm a) :=
  D.categoricalCoordinates_weight e (stratifiedBinaryParameterVector θ) a

theorem closedCategoricalParameter_law (θ : StratifiedBinaryParameter m) :
    (D.law θ).map e = closedCategoricalLaw (D.closedCategoricalParameter e θ) := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have he : e ⁻¹' {a} = {e.symm a} := by
    ext x
    exact e.apply_eq_iff_eq_symm_apply
  rw [he, D.law_singleton, closedCategoricalLaw_singleton, D.closedCategoricalParameter_weight]

theorem closedCategoricalParameter_law_decode (θ : StratifiedBinaryParameter m) :
    (closedCategoricalLaw (D.closedCategoricalParameter e θ)).map e.symm = D.law θ := by
  rw [← D.closedCategoricalParameter_law, Measure.map_map (measurable_of_finite _)
    (measurable_of_finite _)]
  have he : e.symm ∘ e = id := funext e.symm_apply_apply
  rw [he, Measure.map_id]

/-- The encoding preserves the full closed-cube iid experiment, including
zero-probability categories and the empty sample. -/
theorem closedCategoricalParameter_iidLaw (θ : StratifiedBinaryParameter m) (n : ℕ) :
    (iidLaw (D.law θ) n).map (fun S i => e (S i)) =
      iidLaw (closedCategoricalLaw (D.closedCategoricalParameter e θ)) n := by
  rw [iidLaw_map _ _ e (measurable_of_finite _), D.closedCategoricalParameter_law]

theorem closedCategoricalParameter_iidLaw_decode (θ : StratifiedBinaryParameter m) (n : ℕ) :
    (iidLaw (closedCategoricalLaw (D.closedCategoricalParameter e θ)) n).map
        (fun S i => e.symm (S i)) = iidLaw (D.law θ) n := by
  rw [iidLaw_map _ _ e.symm (measurable_of_finite _), D.closedCategoricalParameter_law_decode]

/-- The exact constant derivative of the nonbaseline mass map. -/
def categoricalDerivative : E m →L[ℝ] E d :=
  (Matrix.toEuclideanLin (fun i j => D.massDerivativeMatrix (e.symm (some i)) j)).toContinuousLinearMap

theorem categoricalDerivative_apply (h : E m) (i : Fin d) :
    D.categoricalDerivative e h i =
      if (e.symm (some i)).2 then D.weight (e.symm (some i)).1 * h (e.symm (some i)).1
      else -(D.weight (e.symm (some i)).1 * h (e.symm (some i)).1) := by
  change (D.massDerivativeMatrix *ᵥ h) (e.symm (some i)) = _
  exact D.massDerivativeMatrix_mulVec h (e.symm (some i))

/-- Restoring the baseline recovers every original mass-derivative coordinate. -/
theorem categoricalDerivative_full (h : E m) (a : Option (Fin d)) :
    (categoricalBaselineMatrix d *ᵥ (D.categoricalDerivative e h)) a =
      (D.massDerivativeMatrix *ᵥ h) (e.symm a) := by
  have hsome (i : Fin d) : D.categoricalDerivative e h i =
      (D.massDerivativeMatrix *ᵥ h) (e.symm (some i)) := rfl
  rw [categoricalBaselineMatrix_mulVec]
  cases a with
  | some i => exact hsome i
  | none =>
    have hz : ∑ x, (D.massDerivativeMatrix *ᵥ h) x = 0 := by
      simp only [D.massDerivativeMatrix_mulVec, Fintype.sum_prod_type,
        Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, add_neg_cancel, Finset.sum_const_zero]
    have hs := (e.symm.sum_comp (fun x => (D.massDerivativeMatrix *ᵥ h) x)).trans hz
    rw [Fintype.sum_option] at hs
    change -(∑ i, D.categoricalDerivative e h i) = _
    simp_rw [hsome]
    linarith

theorem categoricalDerivative_fullMatrix :
    categoricalBaselineMatrix d * rectangularOperatorMatrix (D.categoricalDerivative e) =
      fun a j => D.massDerivativeMatrix (e.symm a) j := by
  apply Matrix.ext_iff_mulVec.mpr
  intro h
  rw [← Matrix.mulVec_mulVec]
  have he : rectangularOperatorMatrix (D.categoricalDerivative e) *ᵥ h =
      WithLp.ofLp (D.categoricalDerivative e (WithLp.toLp 2 h)) :=
    rectangularOperatorMatrix_mulVec _ (WithLp.toLp 2 h)
  rw [he]
  funext a
  exact D.categoricalDerivative_full e (WithLp.toLp 2 h) a

theorem categoricalDerivative_injective : Function.Injective (D.categoricalDerivative e) := by
  intro h k hhk
  have hb : D.massDerivativeMatrix *ᵥ WithLp.ofLp h =
      D.massDerivativeMatrix *ᵥ WithLp.ofLp k := by
    funext x
    simpa only [D.categoricalDerivative_full, e.symm_apply_apply] using
      congrArg (fun z : E d => (categoricalBaselineMatrix d *ᵥ WithLp.ofLp z) (e x)) hhk
  have ht := congrArg (fun z => D.signedReadoutMatrix *ᵥ z) hb
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, D.signedReadoutMatrix_massDerivative,
    Matrix.one_mulVec, Matrix.one_mulVec] at ht
  exact WithLp.ofLp_injective 2 ht

theorem categoricalCoordinates_affine (θ : E m) :
    D.categoricalCoordinates e θ = D.categoricalCoordinates e 0 + D.categoricalDerivative e θ := by
  ext i
  simp only [PiLp.add_apply]
  rw [categoricalDerivative_apply]
  change D.affineMass θ (e.symm (some i)) = D.affineMass 0 (e.symm (some i)) + _
  simp only [affineMass, PiLp.zero_apply]
  split <;> ring

theorem categoricalCoordinates_hasFDerivAt (θ : E m) :
    HasFDerivAt (D.categoricalCoordinates e) (D.categoricalDerivative e) θ := by
  have he : D.categoricalCoordinates e = fun t => D.categoricalCoordinates e 0 + D.categoricalDerivative e t :=
    funext (D.categoricalCoordinates_affine e)
  rw [he]
  exact (D.categoricalDerivative e).hasFDerivAt.const_add _

theorem categoricalCoordinates_contDiff (r : WithTop ℕ∞) :
    ContDiff ℝ r (D.categoricalCoordinates e) := by
  have he : D.categoricalCoordinates e = fun t => D.categoricalCoordinates e 0 + D.categoricalDerivative e t :=
    funext (D.categoricalCoordinates_affine e)
  rw [he]
  fun_prop

/-- A total interior categorical chart, with a fixed fallback outside the domain. -/
def categoricalParameter (θ : E m) : CategoricalParameter d :=
  categoricalParameterAt (D.categoricalCoordinates e θ)

theorem categoricalParameter_val {θ : E m} (hθ : θ ∈ stratifiedBinaryDomain m) :
    (D.categoricalParameter e θ).val = D.categoricalCoordinates e θ := by
  simp [categoricalParameter, categoricalParameterAt, D.categoricalCoordinates_mem e hθ]

theorem categoricalParameter_hasFDerivAt {θ : E m} (hθ : θ ∈ stratifiedBinaryDomain m) :
    HasFDerivAt (fun t => (D.categoricalParameter e t).val) (D.categoricalDerivative e) θ := by
  apply (D.categoricalCoordinates_hasFDerivAt e θ).congr_of_eventuallyEq
  filter_upwards [(stratifiedBinaryDomain_isOpen m).mem_nhds hθ] with t ht
  exact D.categoricalParameter_val e ht

theorem categoricalParameter_fderiv {θ : E m} (hθ : θ ∈ stratifiedBinaryDomain m) :
    fderiv ℝ (fun t => (D.categoricalParameter e t).val) θ = D.categoricalDerivative e :=
  (D.categoricalParameter_hasFDerivAt e hθ).fderiv

theorem categoricalParameter_contDiff (r : WithTop ℕ∞) :
    ContDiffOn ℝ r (fun t => (D.categoricalParameter e t).val) (stratifiedBinaryDomain m) :=
  (D.categoricalCoordinates_contDiff e r).contDiffOn.congr
    (fun _ ht => D.categoricalParameter_val e ht)

theorem categoricalParameter_weight (θ : stratifiedBinaryDomain m) (a : Option (Fin d)) :
    categoricalWeight (D.categoricalParameter e θ.val).val a =
      D.recordWeight (stratifiedBinaryInteriorParameter θ) (e.symm a) := by
  rw [D.categoricalParameter_val e θ.property, D.categoricalCoordinates_weight]
  rfl

/-- Exact one-record law under the full bijection, not a coarsening. -/
theorem categoricalParameter_law (θ : stratifiedBinaryDomain m) :
    (D.law (stratifiedBinaryInteriorParameter θ)).map e =
      categoricalLaw (D.categoricalParameter e θ.val) := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have he : e ⁻¹' {a} = {e.symm a} := by
    ext x
    exact e.apply_eq_iff_eq_symm_apply
  rw [he, D.law_singleton, categoricalLaw_singleton, D.categoricalParameter_weight]

/-- The actual interior DQM model in the same categorical coordinates as the
count lower-bound theorem. No score, moment, or risk certificate is supplied. -/
def categoricalDQM : DQMDensityModel (Measure.count : Measure (Option (Fin d)))
    (stratifiedBinaryDomain m) :=
  categoricalSubmodelDQM (D.categoricalParameter e) (stratifiedBinaryDomain_isOpen m)
    (D.categoricalParameter_contDiff e 1)

theorem categoricalDQM_law (θ : stratifiedBinaryDomain m) :
    Measure.count.withDensity (fun a => (D.categoricalDQM e).density θ.val a) =
      (D.law (stratifiedBinaryInteriorParameter θ)).map e := by
  rw [D.categoricalParameter_law]
  rfl

theorem categoricalDQM_densityL1_contDiff :
    ContDiffOn ℝ 1 (D.categoricalDQM e).densityL1Map (stratifiedBinaryDomain m) :=
  categoricalSubmodelDQM_densityL1_contDiff _ _ _

theorem categoricalDQM_fisher_posDef (θ : stratifiedBinaryDomain m) :
    PositiveDefinite (fisherInformation ((D.categoricalDQM e).score θ)) := by
  apply categoricalSubmodelDQM_fisher_posDef
  rw [D.categoricalParameter_fderiv e θ.property]
  exact D.categoricalDerivative_injective e

/-- The original full-category probability information is diagonal. -/
theorem massInformation_matrix (θ : stratifiedBinaryDomain m) :
    finiteProbabilityInformation (D.recordWeight (stratifiedBinaryInteriorParameter θ))
      D.massDerivativeMatrix =
      Matrix.diagonal (fun i => D.weight i / (θ.val i * (1-θ.val i))) := by
  ext i j
  rw [finiteProbabilityInformation, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, massDerivativeMatrix, recordWeight,
    stratifiedBinaryInteriorParameter, Bool.false_eq_true, ↓reduceIte]
  by_cases hij : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Matrix.diagonal_apply_eq]
      have hp := (θ.property i).1.ne'
      have hq := (sub_pos.mpr (θ.property i).2).ne'
      field_simp [(D.positive i).ne', hp, hq]
      ring
    · intro k _ hki
      simp [hki]
    · simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · subst k
      simp [hij]
    · simp [hki]

/-- Actual DQM Fisher information, retaining the known stratum probabilities. -/
theorem categoricalDQM_fisher (θ : stratifiedBinaryDomain m) :
    operatorMatrix m (fisherInformation ((D.categoricalDQM e).score θ)) =
      Matrix.diagonal (fun i => D.weight i / (θ.val i * (1-θ.val i))) := by
  rw [categoricalDQM, categoricalSubmodelDQM_fisher,
    D.categoricalParameter_fderiv e θ.property, D.categoricalDerivative_fullMatrix,
    ← D.massInformation_matrix θ]
  ext i j
  simp only [finiteProbabilityInformation]
  conv_lhs => erw [Matrix.mul_apply]
  conv_rhs => erw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, D.categoricalParameter_weight]
  exact e.symm.sum_comp (fun x =>
    D.massDerivativeMatrix x i * (D.recordWeight (stratifiedBinaryInteriorParameter θ) x)⁻¹ *
      D.massDerivativeMatrix x j)

/-- The information is continuous throughout the original open cube. -/
theorem categoricalDQM_fisher_continuous :
    Continuous (fun θ : stratifiedBinaryDomain m =>
      operatorMatrix m (fisherInformation ((D.categoricalDQM e).score θ))) := by
  simp_rw [D.categoricalDQM_fisher]
  apply continuous_matrix
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    apply Continuous.div continuous_const
      ((by fun_prop : Continuous (fun θ : stratifiedBinaryDomain m => θ.val i)).mul
        (by fun_prop))
    intro θ
    exact mul_ne_zero (θ.property i).1.ne' (sub_pos.mpr (θ.property i).2).ne'
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact continuous_const

/-- The actual inverse Fisher matrix; no information identity is an input. -/
theorem categoricalDQM_fisher_inv (θ : stratifiedBinaryDomain m) :
    (operatorMatrix m (fisherInformation ((D.categoricalDQM e).score θ)))⁻¹ =
      Matrix.diagonal (fun i => θ.val i * (1-θ.val i) / D.weight i) := by
  rw [D.categoricalDQM_fisher]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  have he : (fun i => D.weight i / (θ.val i * (1-θ.val i)) *
      (θ.val i * (1-θ.val i) / D.weight i)) = fun _ => (1 : ℝ) := by
    funext i
    field_simp [(D.positive i).ne', (θ.property i).1.ne',
      (sub_pos.mpr (θ.property i).2).ne']
  rw [he, Matrix.diagonal_one]

theorem categoricalDQM_fisher_center :
    operatorMatrix m (fisherInformation
      ((D.categoricalDQM e).score (stratifiedBinaryInteriorCenter m))) =
      Matrix.diagonal (fun i => 4 * D.weight i) := by
  rw [D.categoricalDQM_fisher]
  congr 1
  funext i
  change D.weight i / ((1/2) * (1 - 1/2)) = _
  ring

/-- The efficient covariance at the balanced center is exactly the covariance
of the signed readout already used in the full-count Gaussian experiment. -/
theorem categoricalDQM_fisher_inv_center :
    (operatorMatrix m (fisherInformation
      ((D.categoricalDQM e).score (stratifiedBinaryInteriorCenter m))))⁻¹ =
      D.centerReadoutCovariance := by
  rw [D.categoricalDQM_fisher_inv]
  unfold centerReadoutCovariance
  congr 1
  funext i
  change ((1/2) * (1 - 1/2)) / D.weight i = _
  ring

/-- The ordinary sampling benchmark at every interior point. -/
theorem categoricalDQM_inverse_trace (θ : stratifiedBinaryDomain m) (w : Fin m → ℝ) :
    Matrix.trace (Matrix.diagonal w *
      (operatorMatrix m (fisherInformation ((D.categoricalDQM e).score θ)))⁻¹) =
      ∑ i, w i * θ.val i * (1-θ.val i) / D.weight i := by
  rw [D.categoricalDQM_fisher_inv]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The `A_{π,W}` coefficient in the sampling endpoint of the original theorem. -/
theorem categoricalDQM_inverse_trace_center (w : Fin m → ℝ) :
    Matrix.trace (Matrix.diagonal w *
      (operatorMatrix m (fisherInformation
        ((D.categoricalDQM e).score (stratifiedBinaryInteriorCenter m))))⁻¹) =
      ∑ i, w i / (4 * D.weight i) := by
  rw [D.categoricalDQM_inverse_trace]
  apply Finset.sum_congr rfl
  intro i _
  change w i * (1/2) * (1 - 1/2) / D.weight i = _
  ring

/-- The iid law is transported by encoding every record, for every sample size. -/
theorem categoricalParameter_iidLaw (θ : stratifiedBinaryDomain m) (n : ℕ) :
    (iidLaw (D.law (stratifiedBinaryInteriorParameter θ)) n).map (fun S i => e (S i)) =
      iidLaw (categoricalLaw (D.categoricalParameter e θ.val)) n := by
  rw [iidLaw_map _ _ e (measurable_of_finite _), D.categoricalParameter_law]

theorem categoricalParameter_law_decode (θ : stratifiedBinaryDomain m) :
    (categoricalLaw (D.categoricalParameter e θ.val)).map e.symm =
      D.law (stratifiedBinaryInteriorParameter θ) := by
  rw [← D.categoricalParameter_law, Measure.map_map (measurable_of_finite _)
    (measurable_of_finite _)]
  have he : e.symm ∘ e = id := funext e.symm_apply_apply
  rw [he, Measure.map_id]

theorem categoricalParameter_iidLaw_decode (θ : stratifiedBinaryDomain m) (n : ℕ) :
    (iidLaw (categoricalLaw (D.categoricalParameter e θ.val)) n).map
        (fun S i => e.symm (S i)) =
      iidLaw (D.law (stratifiedBinaryInteriorParameter θ)) n := by
  rw [iidLaw_map _ _ e.symm (measurable_of_finite _), D.categoricalParameter_law_decode]

end StratifiedBinaryDesign
end FormalDP
