import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Semicontinuity.Basic

/-!
# LinearAlgebra / InverseLoss

Trace inequalities and regularization give lower semicontinuity of weighted inverse loss.
-/

section

/-! Real positive-matrix trace pairing and inverse order for M2.
Order hypotheses are explicit positive-semidefinite differences. -/
noncomputable section
open scoped Matrix MatrixOrder
namespace FormalDP
variable {p : ℕ}

theorem trace_mul_nonneg {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosSemidef) : 0 ≤ Matrix.trace (W * J) := by
  let R := CFC.sqrt W
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)
  have hs : R * R = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
  have ht := (hJ.conjTranspose_mul_mul_same R).trace_nonneg
  rw [hR.isHermitian.eq, Matrix.trace_mul_cycle, hs] at ht
  exact ht

theorem trace_mul_mono_right {W A B : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hAB : (B - A).PosSemidef) :
    Matrix.trace (W * A) ≤ Matrix.trace (W * B) := by
  have ht := trace_mul_nonneg hW hAB
  rw [mul_sub, Matrix.trace_sub] at ht
  exact sub_nonneg.mp ht

/-- An exact noncommutative identity behind the inverse order inequality. -/
theorem inverse_difference_decomposition {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    A⁻¹ - B⁻¹ = (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) + B⁻¹ * (B - A) * B⁻¹ := by
  letI := hA.isUnit.invertible
  letI := hB.isUnit.invertible
  simp [sub_mul, mul_sub, Matrix.mul_assoc]

theorem inverse_antitone {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hD : (A⁻¹ - B⁻¹).IsHermitian := hA.inv.isHermitian.sub hB.inv.isHermitian
  have h₁ := hA.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹)
  have h₂ := hAB.conjTranspose_mul_mul_same B⁻¹
  rw [hD.eq] at h₁
  rw [hB.inv.isHermitian.eq] at h₂
  rw [inverse_difference_decomposition hA hB]
  exact h₁.add h₂
end FormalDP
end

end

section

/-! The finite inverse-information loss and its positive regularizations (M2).
The singular extended loss is not defined by the total matrix inverse. -/
noncomputable section
namespace FormalDP
variable {p : ℕ}

/-- The finite formula `Tr(W J⁻¹)`, used for positive-definite information.
This total real-valued expression is not the extended loss at singular J. -/
def finiteInverseLoss (W J : Matrix (Fin p) (Fin p) ℝ) : ℝ := Matrix.trace (W * J⁻¹)

theorem finiteInverseLoss_nonneg {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosDef) : 0 ≤ finiteInverseLoss W J :=
  trace_mul_nonneg hW hJ.inv.posSemidef

theorem finiteInverseLoss_zero_weight (J : Matrix (Fin p) (Fin p) ℝ) :
    finiteInverseLoss 0 J = 0 := by simp [finiteInverseLoss]

theorem finiteInverseLoss_add_weight (W V J : Matrix (Fin p) (Fin p) ℝ) :
    finiteInverseLoss (W + V) J = finiteInverseLoss W J + finiteInverseLoss V J := by
  simp [finiteInverseLoss, add_mul, Matrix.trace_add]

theorem finiteInverseLoss_smul_weight (a : ℝ) (W J : Matrix (Fin p) (Fin p) ℝ) :
    finiteInverseLoss (a • W) J = a * finiteInverseLoss W J := by
  simp [finiteInverseLoss, Matrix.trace_smul]

theorem finiteInverseLoss_antitone {W A B : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    finiteInverseLoss W B ≤ finiteInverseLoss W A :=
  trace_mul_mono_right hW (inverse_antitone hA hB hAB)

theorem finiteInverseLoss_weight_mono {W V J : Matrix (Fin p) (Fin p) ℝ}
    (hWV : (V - W).PosSemidef) (hJ : J.PosDef) :
    finiteInverseLoss W J ≤ finiteInverseLoss V J := by
  unfold finiteInverseLoss
  rw [Matrix.trace_mul_comm W, Matrix.trace_mul_comm V]
  exact trace_mul_mono_right hJ.inv.posSemidef hWV

/-- Positive regularization of a positive-semidefinite information matrix. -/
def regularizedInformation (J : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    Matrix (Fin p) (Fin p) ℝ := J + t • 1

theorem regularizedInformation_posDef {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.PosSemidef) {t : ℝ} (ht : 0 < t) : (regularizedInformation J t).PosDef :=
  Matrix.PosDef.posSemidef_add hJ (Matrix.PosDef.one.smul ht)

theorem regularizedInformation_mono {J : Matrix (Fin p) (Fin p) ℝ}
    {t u : ℝ} (htu : t ≤ u) :
    (regularizedInformation J u - regularizedInformation J t).PosSemidef := by
  have heq : regularizedInformation J u - regularizedInformation J t = (u - t) • 1 := by
    simp [regularizedInformation, ← sub_smul]
  rw [heq]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr htu)

def regularizedInverseLoss (W J : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) : ℝ :=
  finiteInverseLoss W (regularizedInformation J t)

theorem regularizedInverseLoss_nonneg {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosSemidef) {t : ℝ} (ht : 0 < t) :
    0 ≤ regularizedInverseLoss W J t :=
  finiteInverseLoss_nonneg hW (regularizedInformation_posDef hJ ht)

/-- Regularized losses increase as the positive regularization tends down to zero. -/
theorem regularizedInverseLoss_antitone {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosSemidef) :
    AntitoneOn (regularizedInverseLoss W J) (Set.Ioi 0) := by
  intro t ht u hu htu
  exact finiteInverseLoss_antitone hW (regularizedInformation_posDef hJ ht)
    (regularizedInformation_posDef hJ hu) (regularizedInformation_mono htu)

theorem regularizedInverseLoss_le_finite {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosDef) {t : ℝ} (ht : 0 < t) :
    regularizedInverseLoss W J t ≤ finiteInverseLoss W J := by
  apply finiteInverseLoss_antitone hW hJ (regularizedInformation_posDef hJ.posSemidef ht)
  simpa [regularizedInformation] using (Matrix.PosSemidef.one (n := Fin p) (R := ℝ)).smul ht.le

/-- Ordinary matrix inversion is continuous at positive-definite real matrices. -/
theorem posDef_inverse_continuousAt {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.PosDef) :
    ContinuousAt (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹) J :=
  continuousAt_matrix_inv J (by
    have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [heq]
    exact continuousAt_inv₀ hJ.det_pos.ne')

/-- Continuity is asserted at positive-definite information, not at singular matrices. -/
theorem finiteInverseLoss_continuousAt (W : Matrix (Fin p) (Fin p) ℝ)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.PosDef) :
    ContinuousAt (finiteInverseLoss W) J := by
  have hInv : ContinuousAt (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹) J :=
    posDef_inverse_continuousAt hJ
  have hTr : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => Matrix.trace (W * A)) := by
    fun_prop
  exact hTr.continuousAt.comp hInv

/-- The regularized finite loss has the correct nonsingular limit. -/
theorem regularizedInverseLoss_tendsto_zero (W : Matrix (Fin p) (Fin p) ℝ)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.PosDef) :
    Filter.Tendsto (regularizedInverseLoss W J) (nhds 0) (nhds (finiteInverseLoss W J)) := by
  have hReg : Continuous (regularizedInformation J) := by
    unfold regularizedInformation
    fun_prop
  have ht : Filter.Tendsto (regularizedInformation J) (nhds 0) (nhds J) := by
    simpa [regularizedInformation] using (hReg.continuousAt (x := 0)).tendsto
  exact (finiteInverseLoss_continuousAt W hJ).tendsto.comp ht
open scoped Matrix.Norms.Elementwise in
/-- Inversion is uniformly stable near a compact set of positive-definite matrices.
The perturbed matrix need not belong to that compact set. -/
theorem compact_posDef_inverse_stability
    (K : Set (Matrix (Fin p) (Fin p) ℝ)) (hK : IsCompact K)
    (hpos : ∀ A ∈ K, A.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A ∈ K, ∀ B : Matrix (Fin p) (Fin p) ℝ,
      ‖B - A‖ < δ → IsUnit B ∧ ‖B⁻¹ - A⁻¹‖ < ε := by
  have hu := hK.uniformContinuousAt_of_continuousAt
    (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹)
    (fun A hA => posDef_inverse_continuousAt (hpos A hA))
    (Metric.uniformity_basis_dist.mem_of_mem hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  have ho : IsOpen {B : Matrix (Fin p) (Fin p) ℝ | B.det ≠ 0} :=
    isOpen_ne.preimage continuous_id.matrix_det
  obtain ⟨η, hη, hh⟩ := hK.exists_thickening_subset_open ho
    (fun A hA => (hpos A hA).det_pos.ne')
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro A hA B hB
  constructor
  · apply (Matrix.isUnit_iff_isUnit_det B).mpr
    apply isUnit_iff_ne_zero.mpr
    exact hh (Metric.mem_thickening_iff.mpr
      ⟨A, hA, by simpa only [dist_eq_norm] using lt_of_lt_of_le hB (min_le_right δ η)⟩)
  have h := hd (show (A, B) ∈ {z | dist z.1 z.2 < δ} by
    simpa only [Set.mem_ofPred_eq, dist_eq_norm, norm_sub_rev] using lt_of_lt_of_le hB (min_le_left δ η)) hA
  simpa only [Set.mem_ofPred_eq, dist_eq_norm, norm_sub_rev] using h

end FormalDP
end

end

section

/-! Extended inverse-information loss, from the paragraph preceding
`def:diameter-score-constant`. The supremum agrees with the right limit on PSD inputs. -/
noncomputable section
open scoped ENNReal
namespace FormalDP
variable {p : ℕ}

/-- Nonnegative extended inverse loss. Its manuscript interpretation uses PSD W and J. -/
def extendedInverseLoss (W J : Matrix (Fin p) (Fin p) ℝ) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, ENNReal.ofReal (regularizedInverseLoss W J t)

theorem regularizedInverseLoss_le_extended (W J : Matrix (Fin p) (Fin p) ℝ)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (regularizedInverseLoss W J t) ≤ extendedInverseLoss W J :=
  le_iSup (fun u : {t : ℝ // 0 < t} =>
    ENNReal.ofReal (regularizedInverseLoss W J u)) ⟨t, ht⟩

theorem extendedInverseLoss_zero_weight (J : Matrix (Fin p) (Fin p) ℝ) :
    extendedInverseLoss 0 J = 0 := by
  simp [extendedInverseLoss, regularizedInverseLoss, finiteInverseLoss_zero_weight]

theorem extendedInverseLoss_antitone {W A B : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : (B - A).PosSemidef) : extendedInverseLoss W B ≤ extendedInverseLoss W A := by
  apply iSup_mono
  intro t
  apply ENNReal.ofReal_le_ofReal
  apply finiteInverseLoss_antitone hW (regularizedInformation_posDef hA t.property)
    (regularizedInformation_posDef hB t.property)
  simpa [regularizedInformation] using hAB

theorem extendedInverseLoss_weight_mono {W V J : Matrix (Fin p) (Fin p) ℝ}
    (hWV : (V - W).PosSemidef) (hJ : J.PosSemidef) :
    extendedInverseLoss W J ≤ extendedInverseLoss V J := by
  apply iSup_mono
  intro t
  exact ENNReal.ofReal_le_ofReal
    (finiteInverseLoss_weight_mono hWV (regularizedInformation_posDef hJ t.property))

/-- The supremum definition realizes the manuscript's positive right limit, including infinity. -/
theorem regularizedInverseLoss_tendsto_extended {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosSemidef) :
    Filter.Tendsto (fun t => ENNReal.ofReal (regularizedInverseLoss W J t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (extendedInverseLoss W J)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t, ht⟩ := lt_iSup_iff.mp ha
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds t.property).filter_mono nhdsWithin_le_nhds] with u hu hut
    exact ht.trans_le (ENNReal.ofReal_le_ofReal
      (regularizedInverseLoss_antitone hW hJ hu t.property hut.le))
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (regularizedInverseLoss_le_extended W J ht).trans_lt ha

/-- At positive-definite information the extended loss equals the ordinary finite formula. -/
theorem extendedInverseLoss_eq_finite {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosDef) :
    extendedInverseLoss W J = ENNReal.ofReal (finiteInverseLoss W J) := by
  apply tendsto_nhds_unique (regularizedInverseLoss_tendsto_extended hW hJ.posSemidef)
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    ((regularizedInverseLoss_tendsto_zero W hJ).mono_left nhdsWithin_le_nhds)

theorem extendedInverseLoss_ne_top {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosDef) : extendedInverseLoss W J ≠ ⊤ := by
  rw [extendedInverseLoss_eq_finite hW hJ]
  exact ENNReal.ofReal_ne_top

/-- Every fixed positive regularization is continuous on the PSD cone. -/
theorem regularizedInverseLoss_continuousOn (W : Matrix (Fin p) (Fin p) ℝ)
    {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun J => regularizedInverseLoss W J t) {J | J.PosSemidef} := by
  intro J hJ
  have hReg : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ =>
      regularizedInformation A t) := by
    unfold regularizedInformation
    fun_prop
  have hc : ContinuousAt (fun A => finiteInverseLoss W (regularizedInformation A t)) J :=
    (finiteInverseLoss_continuousAt W (regularizedInformation_posDef hJ ht)).comp
      (f := fun A => regularizedInformation A t) (hReg.continuousAt (x := J))
  exact hc.continuousWithinAt

/-- Supremum of the continuous positive regularizations, including singular information. -/
theorem extendedInverseLoss_lowerSemicontinuousOn (W : Matrix (Fin p) (Fin p) ℝ) :
    LowerSemicontinuousOn (extendedInverseLoss W) {J | J.PosSemidef} := by
  apply lowerSemicontinuousOn_iSup
  intro t
  exact (ENNReal.continuous_ofReal.comp_continuousOn
    (regularizedInverseLoss_continuousOn W t.property)).lowerSemicontinuousOn

/-- A nonempty compact PSD feasible set admits an extended-loss minimizer. -/
theorem extendedInverseLoss_exists_min (W : Matrix (Fin p) (Fin p) ℝ)
    {K : Set (Matrix (Fin p) (Fin p) ℝ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hPSD : ∀ J ∈ K, J.PosSemidef) :
    ∃ J ∈ K, IsMinOn (extendedInverseLoss W) K J := by
  exact LowerSemicontinuousOn.exists_isMinOn hne hK
    ((extendedInverseLoss_lowerSemicontinuousOn W).mono hPSD)

end FormalDP
end

end

section

/-! Strict positivity of weighted inverse loss for nonzero PSD weights, including
singular weights. This supplies the positive denominator in compact risk ratios. -/
noncomputable section
open scoped Matrix MatrixOrder
namespace FormalDP
variable {p : ℕ}

/-- Pairing a nonzero PSD weight with a positive definite matrix is strictly positive. -/
theorem trace_mul_pos_of_posDef {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hW0 : W ≠ 0) (hJ : J.PosDef) :
    0 < Matrix.trace (W * J) := by
  let R := CFC.sqrt J
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)
  have hs : R * R = J := CFC.sqrt_mul_sqrt_self J hJ.posSemidef.nonneg
  have hd : R.det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hs
    rw [Matrix.det_mul, hz, zero_mul] at hh
    exact hJ.det_pos.ne' hh.symm
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr hd
  have hP := hW.conjTranspose_mul_mul_same R
  have he : (R.conjTranspose * W * R).trace = (W * J).trace := by
    rw [hR.isHermitian.eq, Matrix.trace_mul_cycle, hs, Matrix.trace_mul_comm]
  apply lt_of_le_of_ne (trace_mul_nonneg hW hJ.posSemidef)
  intro hz
  have hp0 : R.conjTranspose * W * R = 0 := hP.trace_eq_zero_iff.mp (he.trans hz.symm)
  rw [hR.isHermitian.eq] at hp0
  have hh := congrArg (fun A => R⁻¹ * A * R⁻¹) hp0
  have hi : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hu
  have hi' : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hw : W = 0 := by
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc R⁻¹ R W, hi, one_mul,
      hi', mul_one, mul_zero, zero_mul] using hh
  exact hW0 hw

/-- A PSD weight need not be invertible for its inverse-information risk to be positive. -/
theorem finiteInverseLoss_pos {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hW0 : W ≠ 0) (hJ : J.PosDef) :
    0 < finiteInverseLoss W J := trace_mul_pos_of_posDef hW hW0 hJ.inv
end FormalDP
end

end

section

/-! Positive information scaling for the extended loss, used in the privacy
constant identity in `eq:unified-regime-identities`. -/
noncomputable section
open scoped ENNReal
namespace FormalDP
variable {p : ℕ}

theorem finiteInverseLoss_smul_information (W : Matrix (Fin p) (Fin p) ℝ)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.PosDef) {c : ℝ} (hc : 0 < c) :
    finiteInverseLoss W (c • J) = c⁻¹ * finiteInverseLoss W J := by
  letI := hJ.isUnit.invertible
  have hinv : (c • J)⁻¹ = c⁻¹ • J⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp [hc.ne']
  simp [finiteInverseLoss, hinv, Matrix.trace_smul]

theorem regularizedInformation_smul (J : Matrix (Fin p) (Fin p) ℝ)
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    regularizedInformation (c • J) t = c • regularizedInformation J (t / c) := by
  have hs : c * (t / c) = t := by field_simp
  simp [regularizedInformation, smul_add, smul_smul, hs]

theorem regularizedInverseLoss_smul_information (W : Matrix (Fin p) (Fin p) ℝ)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.PosSemidef) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    regularizedInverseLoss W (c • J) t = c⁻¹ * regularizedInverseLoss W J (t / c) := by
  unfold regularizedInverseLoss
  rw [regularizedInformation_smul J hc t,
    finiteInverseLoss_smul_information W (regularizedInformation_posDef hJ (div_pos ht hc)) hc]

/-- Positive information scaling preserves infinity and divides the extended loss by the scale. -/
theorem extendedInverseLoss_smul_information (W : Matrix (Fin p) (Fin p) ℝ)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.PosSemidef) {c : ℝ} (hc : 0 < c) :
    extendedInverseLoss W (c • J) = ENNReal.ofReal c⁻¹ * extendedInverseLoss W J := by
  apply le_antisymm
  · apply iSup_le
    intro t
    rw [regularizedInverseLoss_smul_information W hJ hc t.property,
      ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    exact mul_le_mul' le_rfl (regularizedInverseLoss_le_extended W J (div_pos t.property hc))
  · rw [extendedInverseLoss, ENNReal.mul_iSup]
    apply iSup_le
    intro t
    have heq := regularizedInverseLoss_smul_information W hJ hc (mul_pos hc t.property)
    have heq' : ENNReal.ofReal (regularizedInverseLoss W (c • J) (c * t)) =
        ENNReal.ofReal c⁻¹ * ENNReal.ofReal (regularizedInverseLoss W J t) := by
      rw [heq, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      congr 2
      field_simp
    rw [← heq']
    exact regularizedInverseLoss_le_extended W (c • J) (mul_pos hc t.property)

/-- Nonnegative weight scaling includes c=0, even when the unscaled loss is infinite. -/
theorem extendedInverseLoss_smul_weight (W J : Matrix (Fin p) (Fin p) ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    extendedInverseLoss (c • W) J = ENNReal.ofReal c * extendedInverseLoss W J := by
  simp only [extendedInverseLoss, regularizedInverseLoss, finiteInverseLoss_smul_weight,
    ENNReal.ofReal_mul hc, ENNReal.mul_iSup]

/-- Positive scaling carries minimizers on a PSD set to minimizers on its scaled image. -/
theorem extendedInverseLoss_isMinOn_smul (W : Matrix (Fin p) (Fin p) ℝ)
    {K : Set (Matrix (Fin p) (Fin p) ℝ)} (hK : ∀ J ∈ K, J.PosSemidef)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J ∈ K)
    (hm : IsMinOn (extendedInverseLoss W) K J) {c : ℝ} (hc : 0 < c) :
    IsMinOn (extendedInverseLoss W) ((fun A => c • A) '' K) (c • J) := by
  rw [isMinOn_iff]
  rintro _ ⟨A, hA, rfl⟩
  rw [extendedInverseLoss_smul_information W (hK J hJ) hc,
    extendedInverseLoss_smul_information W (hK A hA) hc]
  exact mul_le_mul' le_rfl (isMinOn_iff.mp hm A hA)
end FormalDP
end

end

noncomputable section
namespace FormalDP

/-- In one dimension the ordinary inverse loss is the scalar weight-to-information ratio. -/
theorem finiteInverseLoss_fin_one (W J : Matrix (Fin 1) (Fin 1) ℝ) :
    finiteInverseLoss W J = W 0 0 / J 0 0 := by
  simp [finiteInverseLoss, Matrix.inv_subsingleton, Matrix.trace, Matrix.mul_apply,
    Ring.inverse_eq_inv, div_eq_mul_inv]

end FormalDP
end

noncomputable section
namespace FormalDP
variable {p : ℕ}

/-- The inverse loss is jointly continuous in weight and positive-definite
information, allowing the weight itself to be singular. -/
theorem finiteInverseLoss_joint_continuousAt
    (W : Matrix (Fin p) (Fin p) ℝ) {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.PosDef) :
    ContinuousAt (fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      finiteInverseLoss z.1 z.2) (W,J) := by
  have hInv : ContinuousAt (fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ => z.2⁻¹) (W,J) :=
    (posDef_inverse_continuousAt hJ).comp (f := Prod.snd) continuousAt_snd
  have hTr : Continuous (fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      Matrix.trace (z.1*z.2)) := by fun_prop
  convert! hTr.continuousAt.comp (f := fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ => (z.1,z.2⁻¹))
    (continuousAt_fst.prodMk hInv) using 1

/-- Each positive regularization is jointly continuous on the information PSD cone. -/
theorem regularizedInverseLoss_joint_continuousOn {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      regularizedInverseLoss z.1 z.2 t) {z | z.2.PosSemidef} := by
  intro z hz
  have hr : Continuous (fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      (z.1, regularizedInformation z.2 t)) := by
    unfold regularizedInformation
    fun_prop
  have hh := finiteInverseLoss_joint_continuousAt z.1 (regularizedInformation_posDef hz ht)
  convert! (hh.comp (f := fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
    (z.1, regularizedInformation z.2 t)) (hr.continuousAt (x := z))).continuousWithinAt using 1

/-- Joint lower semicontinuity retains singular information and varying weights. -/
theorem extendedInverseLoss_joint_lowerSemicontinuousOn :
    LowerSemicontinuousOn (fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      extendedInverseLoss z.1 z.2) {z | z.2.PosSemidef} := by
  apply lowerSemicontinuousOn_iSup
  intro t
  exact (ENNReal.continuous_ofReal.comp_continuousOn
    (regularizedInverseLoss_joint_continuousOn t.property)).lowerSemicontinuousOn

end FormalDP
end

open Filter
open scoped Topology ENNReal NNReal
namespace FormalDP
variable {p : ℕ}
theorem extendedInverseLoss_add_weight {W V J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hV : V.PosSemidef) (hJ : J.PosSemidef) :
    extendedInverseLoss (W + V) J = extendedInverseLoss W J + extendedInverseLoss V J := by
  apply tendsto_nhds_unique (regularizedInverseLoss_tendsto_extended (hW.add hV) hJ)
  apply ((regularizedInverseLoss_tendsto_extended hW hJ).add
    (regularizedInverseLoss_tendsto_extended hV hJ)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [regularizedInverseLoss, finiteInverseLoss_add_weight]
  exact (ENNReal.ofReal_add (regularizedInverseLoss_nonneg hW hJ ht)
      (regularizedInverseLoss_nonneg hV hJ ht)).symm
end FormalDP
