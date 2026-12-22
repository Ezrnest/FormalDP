import FormalDP.LinearAlgebra.GeneralizedInverse
import FormalDP.LinearAlgebra.InverseGeometry
import FormalDP.LinearAlgebra.InverseLoss
import Mathlib.Topology.Instances.Matrix

/-!
# Papers / PreciseEfficiency / Geometry / MatrixInformation

Weighted covariances yield matrix formulas for information and the associated inverse loss.
-/

section

/-! Matrix interface for `eq:weighted-variance` and the generators in `def:unified-info`.
The statistical covariance and score-statistic bridges are separate. -/
noncomputable section
namespace FormalDP
variable {p d : ℕ}

/-- Sampling covariance plus isotropic privacy covariance on the common scale. -/
def mixedCovariance (V : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := β • V + ((1 - β) / 2) • 1

theorem mixedCovariance_posSemidef {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosSemidef) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (mixedCovariance V β).PosSemidef :=
  (hV.smul hβ.1).add (Matrix.PosSemidef.one.smul (by linarith [hβ.2]))

theorem mixedCovariance_posDef {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosSemidef) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    (mixedCovariance V β).PosDef :=
  Matrix.PosDef.posSemidef_add (hV.smul hβ)
    (Matrix.PosDef.one.smul (by linarith))

theorem mixedCovariance_zero (V : Matrix (Fin d) (Fin d) ℝ) :
    mixedCovariance V 0 = (1 / 2 : ℝ) • 1 := by simp [mixedCovariance]

theorem mixedCovariance_one (V : Matrix (Fin d) (Fin d) ℝ) :
    mixedCovariance V 1 = V := by simp [mixedCovariance]

theorem mixedCovariance_continuous (V : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (mixedCovariance V) := by unfold mixedCovariance; fun_prop

/-- Algebraic generator; A has statistic dimension d and parameter dimension p. -/
def unifiedMatrixInformation (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) : Matrix (Fin p) (Fin p) ℝ :=
  A.conjTranspose * rangeInverse (mixedCovariance_posSemidef hV hβ).isHermitian * A

theorem unifiedMatrixInformation_posSemidef (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedMatrixInformation A hV hβ).PosSemidef :=
  (rangeInverse_posSemidef (mixedCovariance_posSemidef hV hβ)).conjTranspose_mul_mul_same A

theorem unifiedMatrixInformation_zero_map {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosSemidef) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedMatrixInformation (0 : Matrix (Fin d) (Fin p) ℝ) hV hβ = 0 := by
  simp [unifiedMatrixInformation]

/-- Below the pure-sampling endpoint the ordinary positive-definite inverse suffices. -/
theorem unifiedMatrixInformation_eq_inverse (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hβ1 : β < 1) :
    unifiedMatrixInformation A hV hβ = A.conjTranspose * (mixedCovariance V β)⁻¹ * A := by
  unfold unifiedMatrixInformation
  rw [rangeInverse_eq_inv (mixedCovariance_posDef hV hβ.1 hβ1)]

/-- At β=0 the generator is twice the private Gram matrix. -/
theorem unifiedMatrixInformation_zero (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef) :
    unifiedMatrixInformation A hV (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1) =
      (2 : ℝ) • (A.conjTranspose * A) := by
  rw [unifiedMatrixInformation_eq_inverse A hV _ (by norm_num), mixedCovariance_zero]
  have hinv : ((1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (2 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    simp
  rw [hinv]
  simp

/-- At β=1 the covariance range inverse is retained, including singular covariance. -/
theorem unifiedMatrixInformation_one (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef) :
    unifiedMatrixInformation A hV (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      A.conjTranspose * rangeInverse hV.isHermitian * A := by
  unfold unifiedMatrixInformation
  rw [rangeInverse_congr _ hV.isHermitian (mixedCovariance_one V)]
/-- Sampling share when T denotes the privacy information τ², not τ. -/
def samplingShare (n T : ℝ) : ℝ := T / (n + T)

/-- The common variance scale σ²; T denotes τ². -/
def commonVarianceScale (n T : ℝ) : ℝ := n⁻¹ + T⁻¹

theorem samplingShare_mem_Ioo {n T : ℝ} (hn : 0 < n) (hT : 0 < T) :
    samplingShare n T ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · exact div_pos hT (add_pos hn hT)
  · exact (div_lt_one (add_pos hn hT)).mpr (by linarith)

/-- β=λ/(1+λ) with λ=T/n, matching `eq:unified-effective-info-scale`. -/
theorem samplingShare_eq_ratio {n T : ℝ} (hn : 0 < n) (hT : 0 < T) :
    samplingShare n T = (T / n) / (1 + T / n) := by
  unfold samplingShare
  have hd : 1 + T / n ≠ 0 := ne_of_gt (by positivity)
  field_simp

theorem commonVarianceScale_pos {n T : ℝ} (hn : 0 < n) (hT : 0 < T) :
    0 < commonVarianceScale n T := add_pos (inv_pos.mpr hn) (inv_pos.mpr hT)

theorem commonVarianceScale_mul_samplingShare {n T : ℝ} (hn : 0 < n) (hT : 0 < T) :
    commonVarianceScale n T * samplingShare n T = n⁻¹ := by
  unfold commonVarianceScale samplingShare
  field_simp
  ring

theorem commonVarianceScale_mul_privacyShare {n T : ℝ} (hn : 0 < n) (hT : 0 < T) :
    commonVarianceScale n T * ((1 - samplingShare n T) / 2) = (2 * T)⁻¹ := by
  unfold commonVarianceScale samplingShare
  field_simp
  ring

/-- Exact covariance normalization: σ²Σ = V/n + I/(2τ²). -/
theorem mixedCovariance_normalization (V : Matrix (Fin d) (Fin d) ℝ)
    {n T : ℝ} (hn : 0 < n) (hT : 0 < T) :
    commonVarianceScale n T • mixedCovariance V (samplingShare n T) =
      n⁻¹ • V + (2 * T)⁻¹ • 1 := by
  simp only [mixedCovariance, smul_add, smul_smul,
    commonVarianceScale_mul_samplingShare hn hT, commonVarianceScale_mul_privacyShare hn hT]
/-- Gaussian information at a positive finite transition budget is β times the
unified generator, with β = λ/(1+λ). Singular statistic covariances are allowed. -/
theorem gaussianInformation_eq_scaled_unified (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef) {lam β : ℝ}
    (hlam : 0 < lam) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (he : β = lam / (1 + lam)) :
    A.transpose * (V + (2 * lam)⁻¹ • 1)⁻¹ * A =
      β • unifiedMatrixInformation A hV hβ := by
  have hb : 0 < β := by rw [he]; positivity
  have hb1 : β < 1 := by rw [he]; apply (div_lt_one (by positivity)).mpr; linarith
  have hc : (1 - β) / 2 = β * (2 * lam)⁻¹ := by
    rw [he]
    field_simp
    ring
  have hm : mixedCovariance V β = β • (V + (2 * lam)⁻¹ • 1) := by
    simp only [mixedCovariance, smul_add, smul_smul, hc]
  have hB : (V + (2 * lam)⁻¹ • 1).PosDef :=
    Matrix.PosDef.posSemidef_add hV (Matrix.PosDef.one.smul (by positivity))
  letI : Invertible β := invertibleOfNonzero hb.ne'
  rw [unifiedMatrixInformation_eq_inverse A hV hβ hb1, hm,
    Matrix.inv_smul (A := V + (2 * lam)⁻¹ • 1) β ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit), invOf_eq_inv,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, mul_inv_cancel₀ hb.ne', one_smul]

end FormalDP
end

end

section

/-! Positive unified information for a square score map forces ordinary invertibility,
including the pure sampling endpoint; range inverses cannot hide rank deficiency. -/
noncomputable section
namespace FormalDP
variable {p : ℕ}

/-- A positive unified generator in parameter dimension has invertible score and covariance
matrices, and its inverse is the actual inverse-map covariance. -/
theorem unifiedMatrixInformation_posDef_inversion
    (A : Matrix (Fin p) (Fin p) ℝ) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hH : (unifiedMatrixInformation A hV hβ).PosDef) :
    A.det ≠ 0 ∧ (mixedCovariance V β).PosDef ∧
      A⁻¹ * mixedCovariance V β * A⁻¹.conjTranspose =
        (unifiedMatrixInformation A hV hβ)⁻¹ := by
  have hA : A.det ≠ 0 := by
    intro hz
    have hh := hH.det_pos
    simp [unifiedMatrixInformation, Matrix.det_mul, hz] at hh
  have hR : (rangeInverse (mixedCovariance_posSemidef hV hβ).isHermitian).det ≠ 0 := by
    intro hz
    have hh := hH.det_pos
    simp [unifiedMatrixInformation, Matrix.det_mul, hz] at hh
  have hCov : (mixedCovariance V β).PosDef := by
    apply (mixedCovariance_posSemidef hV hβ).posDef_iff_det_ne_zero.mpr
    intro hz
    have hh := congrArg Matrix.det
      (rangeInverse_mul_self_mul_rangeInverse (mixedCovariance_posSemidef hV hβ).isHermitian)
    simp only [Matrix.det_mul, hz, mul_zero, zero_mul] at hh
    exact hR hh.symm
  refine ⟨hA, hCov, ?_⟩
  letI := hCov.isUnit.invertible
  simp only [unifiedMatrixInformation, rangeInverse_eq_inv hCov, Matrix.mul_inv_rev,
    Matrix.inv_inv_of_invertible, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]
end FormalDP
end

end

section

/-! Rectangular full-column-rank configuration information, with the range inverse
retained at the pure-sampling endpoint. Manuscript: `lem:trans-config-linear`. -/
noncomputable section
open scoped Matrix
namespace FormalDP
variable {p r : ℕ}

/-- Covariance identities transport the range-inverse information without changing its score map. -/
theorem unifiedMatrixInformation_congr_covariance
    (A : Matrix (Fin r) (Fin p) ℝ) {V T : Matrix (Fin r) (Fin r) ℝ}
    (hV : V.PosSemidef) (hT : T.PosSemidef) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (he : V = T) : unifiedMatrixInformation A hV hβ = unifiedMatrixInformation A hT hβ := by
  subst T
  rfl

/-- Every solution of the matrix normal equation gives the same information pairing. -/
theorem matrixRangeInverse_pairing_of_solve
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.IsHermitian)
    (A R : Matrix (Fin r) (Fin p) ℝ) (hR : S * R = A) :
    A.transpose * rangeInverse hS * A = A.transpose * R := by
  have hs : S.transpose = S := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq
  calc
    _ = R.transpose * (S * rangeInverse hS * S) * R := by
      rw [← hR, Matrix.transpose_mul, hs]
      simp only [Matrix.mul_assoc]
    _ = R.transpose * S * R := by rw [self_mul_rangeInverse_mul_self hS]
    _ = _ := by rw [← hR, Matrix.transpose_mul, hs]

/-- The inverse-information candidate remains positive at both beta endpoints. -/
theorem configurationInverseCovariance_posDef
    {V J : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosDef) (hJ : J.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (β • V + ((1 - β) / 2) • J⁻¹).PosDef := by
  have hp := posDef_convexCombination hV (hJ.inv.smul (by norm_num : (0 : ℝ) < 1 / 2))
    hβ.1 (sub_nonneg.mpr hβ.2) (by ring : β + (1 - β) = 1)
  simpa only [smul_smul, div_eq_mul_inv, one_mul] using hp

/-- Exact rectangular unified information, including singular sampling covariance
in the observation space. Only the column Gram must be positive definite. -/
theorem rectangularConfiguration_information
    (A : Matrix (Fin r) (Fin p) ℝ) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosDef) (hJ : (A.transpose * A).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedMatrixInformation A
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hV.posSemidef.mul_mul_conjTranspose_same A) hβ =
      (β • V + ((1 - β) / 2) • (A.transpose * A)⁻¹)⁻¹ := by
  let J := A.transpose * A
  let B := β • V + ((1 - β) / 2) • J⁻¹
  have hB : B.PosDef := configurationInverseCovariance_posDef hV hJ hβ
  letI := hJ.isUnit.invertible
  letI := hB.isUnit.invertible
  let R := A * J⁻¹ * B⁻¹
  have he : mixedCovariance (A * V * A.transpose) β * (A * J⁻¹) = A * B := by
    simp only [mixedCovariance, B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
    have hc : A.transpose * (A * J⁻¹) = 1 := by
      rw [← Matrix.mul_assoc]
      change J * J⁻¹ = 1
      exact Matrix.mul_inv_of_invertible J
    rw [hc, Matrix.mul_one]
  have hr : mixedCovariance (A * V * A.transpose) β * R = A := by
    change _ * (A * J⁻¹ * B⁻¹) = A
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  simp only [unifiedMatrixInformation, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [matrixRangeInverse_pairing_of_solve _ A R hr]
  dsimp only [R]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  change J * J⁻¹ * B⁻¹ = B⁻¹
  rw [Matrix.mul_inv_of_invertible, Matrix.one_mul]

/-- The rectangular formula in the inverse form stated in the manuscript. -/
theorem rectangularConfiguration_information_inv
    (A : Matrix (Fin r) (Fin p) ℝ) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosDef) (hJ : (A.transpose * A).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedMatrixInformation A
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hV.posSemidef.mul_mul_conjTranspose_same A) hβ)⁻¹ =
      β • V + ((1 - β) / 2) • (A.transpose * A)⁻¹ := by
  rw [rectangularConfiguration_information A hV hJ hβ]
  letI := (configurationInverseCovariance_posDef hV hJ hβ).isUnit.invertible
  simp only [Matrix.inv_inv_of_invertible]

end FormalDP
end

end

section

/-! Covariance comparison for `prop:unified-region-geometry` and pointwise
beta monotonicity for `lem:unified-beta-monotonicity`. -/
noncomputable section
namespace FormalDP
variable {d p : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}

/-- Sharp comparison supplied by a diameter-one statistic's covariance bound. -/
theorem mixedCovariance_ge_scaled_covariance
    (hV : ((1 / 4 : ℝ) • 1 - V).PosSemidef) {β : ℝ} (hβ : β ≤ 1) :
    (mixedCovariance V β - (2 - β) • V).PosSemidef := by
  have heq : mixedCovariance V β - (2 - β) • V =
      (2 * (1 - β)) • ((1 / 4 : ℝ) • 1 - V) := by
    unfold mixedCovariance
    module
  rw [heq]
  exact hV.smul (by linarith)

/-- Increasing the sampling share decreases the mixed covariance. -/
theorem mixedCovariance_antitone
    (hV : ((1 / 4 : ℝ) • 1 - V).PosSemidef) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    (mixedCovariance V β₁ - mixedCovariance V β₂).PosSemidef := by
  have hh : ((1 / 2 : ℝ) • 1 - V).PosSemidef := by
    have heq : (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - V =
        ((1 / 4 : ℝ) • 1 - V) + (1 / 4 : ℝ) • 1 := by module
    rw [heq]
    exact hV.add (Matrix.PosSemidef.one.smul (by norm_num))
  have heq : mixedCovariance V β₁ - mixedCovariance V β₂ =
      (β₂ - β₁) • ((1 / 2 : ℝ) • 1 - V) := by
    unfold mixedCovariance
    module
  rw [heq]
  exact hh.smul (sub_nonneg.mpr hβ)

/-- Pointwise generator monotonicity below the singular sampling endpoint.
Region inclusion additionally requires downward closure. -/
theorem unifiedMatrixInformation_mono (A : Matrix (Fin d) (Fin p) ℝ)
    (hV : V.PosSemidef) (hb : ((1 / 4 : ℝ) • 1 - V).PosSemidef)
    {β₁ β₂ : ℝ} (h₁ : β₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : β₂ ∈ Set.Icc (0 : ℝ) 1) (hβ : β₁ ≤ β₂) (hlt : β₂ < 1) :
    (unifiedMatrixInformation A hV h₂ - unifiedMatrixInformation A hV h₁).PosSemidef := by
  rw [unifiedMatrixInformation_eq_inverse A hV h₂ hlt,
    unifiedMatrixInformation_eq_inverse A hV h₁ (lt_of_le_of_lt hβ hlt)]
  have hi := inverse_antitone (mixedCovariance_posDef hV h₂.1 hlt)
    (mixedCovariance_posDef hV h₁.1 (lt_of_le_of_lt hβ hlt))
    (mixedCovariance_antitone hb hβ)
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using hi.conjTranspose_mul_mul_same A
end FormalDP
end

end

section

/-! Fixed-matrix continuity used in `lem:unified-beta-monotonicity`.
The sampling endpoint requires nonsingular covariance; no singular continuity is claimed. -/
noncomputable section
namespace FormalDP
variable {d p : ℕ}

def ordinaryInformationPath (A : Matrix (Fin d) (Fin p) ℝ)
    (V : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  A.conjTranspose * (mixedCovariance V β)⁻¹ * A

theorem ordinaryInformationPath_continuousAt (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} {β : ℝ} (hS : (mixedCovariance V β).PosDef) :
    ContinuousAt (ordinaryInformationPath A V) β := by
  have hc : Continuous (fun R : Matrix (Fin d) (Fin d) ℝ => A.conjTranspose * R * A) := by
    fun_prop
  exact hc.continuousAt.comp ((posDef_inverse_continuousAt hS).comp
    (mixedCovariance_continuous V).continuousAt)

theorem mixedCovariance_posDef_of_posDef {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (mixedCovariance V β).PosDef := by
  rcases lt_or_eq_of_le hβ.2 with hi | he
  · exact mixedCovariance_posDef hV.posSemidef hβ.1 hi
  · simpa only [he, mixedCovariance_one] using hV

def unifiedMatrixPath (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef)
    (β : Set.Icc (0 : ℝ) 1) : Matrix (Fin p) (Fin p) ℝ :=
  unifiedMatrixInformation A hV β.property

theorem unifiedMatrixPath_continuousAt_interior (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef)
    (β : Set.Icc (0 : ℝ) 1) (hβ : (β : ℝ) < 1) :
    ContinuousAt (unifiedMatrixPath A hV) β := by
  have hc := (ordinaryInformationPath_continuousAt A
    (mixedCovariance_posDef hV β.property.1 hβ)).comp continuousAt_subtype_val
  apply hc.congr_of_eventuallyEq
  filter_upwards [(continuous_subtype_val.tendsto β).eventually (eventually_lt_nhds hβ)] with b hb
  exact unifiedMatrixInformation_eq_inverse A hV b.property hb

/-- Positive covariance gives continuity on the entire closed beta interval. -/
theorem unifiedMatrixPath_continuous_of_posDef (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Continuous (unifiedMatrixPath A hV.posSemidef) := by
  apply continuous_iff_continuousAt.mpr
  intro β
  have hc := (ordinaryInformationPath_continuousAt A
    (mixedCovariance_posDef_of_posDef hV β.property)).comp continuousAt_subtype_val
  have he : unifiedMatrixPath A hV.posSemidef =
      fun b : Set.Icc (0 : ℝ) 1 => ordinaryInformationPath A V b := by
    funext b
    unfold unifiedMatrixPath unifiedMatrixInformation ordinaryInformationPath
    rw [rangeInverse_eq_inv (mixedCovariance_posDef_of_posDef hV b.property)]
  rw [he]
  exact hc
end FormalDP
end

end

section

/-! The interior contraction construction in `prop:unified-region-geometry` (iv).
This module realizes positive-definite inverse targets; singular targets need approximation. -/
noncomputable section
namespace FormalDP
variable {d p : ℕ} {V R : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}

/-- Gram matrix of the statistic contraction associated with an inverse target R. -/
def inverseTargetContractionGram (V : Matrix (Fin d) (Fin d) ℝ) (β : ℝ)
    (R : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 - β) / 2) • (R⁻¹ - β • V)⁻¹

/-- Inverse order supplies the positive isotropic margin needed by the construction. -/
theorem inverseTarget_residual_ge_noise (hV : V.PosSemidef)
    (hR : R.PosDef) (hβ : 0 ≤ β) (hlt : β < 1)
    (hRS : ((mixedCovariance V β)⁻¹ - R).PosSemidef) :
    (R⁻¹ - β • V - ((1 - β) / 2) • 1).PosSemidef := by
  letI := (mixedCovariance_posDef hV hβ hlt).isUnit.invertible
  have hi := inverse_antitone hR (mixedCovariance_posDef hV hβ hlt).inv hRS
  rw [Matrix.inv_inv_of_invertible] at hi
  convert hi using 1
  simp only [mixedCovariance]
  module

/-- The residual inverted to form the contraction is strictly positive. -/
theorem inverseTarget_residual_posDef (hV : V.PosSemidef)
    (hR : R.PosDef) (hβ : 0 ≤ β) (hlt : β < 1)
    (hRS : ((mixedCovariance V β)⁻¹ - R).PosSemidef) : (R⁻¹ - β • V).PosDef := by
  have hp : (((1 - β) / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by linarith)
  have ht := hp.posSemidef_add (inverseTarget_residual_ge_noise hV hR hβ hlt hRS)
  simpa only [sub_add_cancel] using ht

theorem inverseTargetContractionGram_posDef (hV : V.PosSemidef)
    (hR : R.PosDef) (hβ : 0 ≤ β) (hlt : β < 1)
    (hRS : ((mixedCovariance V β)⁻¹ - R).PosSemidef) :
    (inverseTargetContractionGram V β R).PosDef :=
  (inverseTarget_residual_posDef hV hR hβ hlt hRS).inv.smul (by linarith)

/-- Its Gram matrix is bounded by identity, so its positive square root is a contraction. -/
theorem inverseTargetContractionGram_le_one (hV : V.PosSemidef)
    (hR : R.PosDef) (hβ : 0 ≤ β) (hlt : β < 1)
    (hRS : ((mixedCovariance V β)⁻¹ - R).PosSemidef) :
    (1 - inverseTargetContractionGram V β R).PosSemidef := by
  let c := (1 - β) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hi := inverse_antitone (Matrix.PosDef.one.smul hc)
    (inverseTarget_residual_posDef hV hR hβ hlt hRS)
    (inverseTarget_residual_ge_noise hV hR hβ hlt hRS)
  have hinv : (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    simp [hc.ne']
  have hs := hi.smul hc.le
  rw [hinv] at hs
  simpa only [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
    inverseTargetContractionGram] using hs

/-- Exact noncommutative identity behind the change of statistic. -/
theorem inverseTarget_congruence_identity (hV : V.PosSemidef)
    (hR : R.PosDef) (hβ : 0 ≤ β) (hlt : β < 1)
    (hRS : ((mixedCovariance V β)⁻¹ - R).PosSemidef)
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.PosDef)
    (hTT : T * T = inverseTargetContractionGram V β R) :
    T * (mixedCovariance (T * V * T) β)⁻¹ * T = R := by
  let L := R⁻¹ - β • V
  let c := (1 - β) / 2
  have hL : L.PosDef := inverseTarget_residual_posDef hV hR hβ hlt hRS
  letI := hL.isUnit.invertible
  letI := hT.isUnit.invertible
  letI := hR.isUnit.invertible
  have hGL : inverseTargetContractionGram V β R * L = c • 1 := by
    change (c • L⁻¹) * L = c • 1
    simp
  have hTLT : T * L * T = c • 1 := by
    calc
      _ = T⁻¹ * (T * T * L) * T := by simp [Matrix.mul_assoc]
      _ = T⁻¹ * (c • 1) * T := by rw [hTT, hGL]
      _ = c • 1 := by simp
  have hcov : T * R⁻¹ * T = mixedCovariance (T * V * T) β := by
    have heq : R⁻¹ = L + β • V := by dsimp [L]; module
    rw [heq, mul_add, add_mul, hTLT]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mixedCovariance]
    exact add_comm _ _
  have hinv : (T * R⁻¹ * T)⁻¹ = T⁻¹ * R * T⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp [Matrix.mul_assoc]
  rw [← hcov, hinv]
  simp [Matrix.mul_assoc]

open scoped MatrixOrder in
/-- A positive square root realizes the inverse target with a genuine matrix contraction. -/
theorem exists_inverseTarget_contraction (hV : V.PosSemidef)
    (hR : R.PosDef) (hβ : 0 ≤ β) (hlt : β < 1)
    (hRS : ((mixedCovariance V β)⁻¹ - R).PosSemidef) :
    ∃ T : Matrix (Fin d) (Fin d) ℝ, T.PosDef ∧ (1 - T.conjTranspose * T).PosSemidef ∧
      T * (mixedCovariance (T * V * T) β)⁻¹ * T = R := by
  let G := inverseTargetContractionGram V β R
  have hG : G.PosDef := inverseTargetContractionGram_posDef hV hR hβ hlt hRS
  let T := CFC.sqrt G
  have hTPSD : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hTT : T * T = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hT : T.PosDef := by
    apply hTPSD.posDef_iff_det_ne_zero.mpr
    intro hz
    have hd := congrArg Matrix.det hTT
    rw [Matrix.det_mul, hz, zero_mul] at hd
    exact hG.det_pos.ne' hd.symm
  refine ⟨T, hT, ?_, inverseTarget_congruence_identity hV hR hβ hlt hRS hT hTT⟩
  rw [hTPSD.isHermitian.eq, hTT]
  exact inverseTargetContractionGram_le_one hV hR hβ hlt hRS
end FormalDP
end

end

section

/-! Positive-definite inverse targets approximate singular targets for
`prop:unified-region-geometry` (iv). -/
noncomputable section
namespace FormalDP
variable {d : ℕ} {V R : Matrix (Fin d) (Fin d) ℝ} {β ε : ℝ}

/-- Mix a possibly singular target with the full mixed-covariance inverse. -/
def interiorInverseTarget (V : Matrix (Fin d) (Fin d) ℝ) (β : ℝ)
    (R : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - ε) • R + ε • (mixedCovariance V β)⁻¹

theorem interiorInverseTarget_posDef (hV : V.PosSemidef) (hR : R.PosSemidef)
    (hβ : 0 ≤ β) (hlt : β < 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (interiorInverseTarget V β R ε).PosDef :=
  Matrix.PosDef.posSemidef_add (hR.smul (by linarith))
    ((mixedCovariance_posDef hV hβ hlt).inv.smul hε)

theorem interiorInverseTarget_le_inverse
    (hRS : ((mixedCovariance V β)⁻¹ - R).PosSemidef) (hε1 : ε ≤ 1) :
    ((mixedCovariance V β)⁻¹ - interiorInverseTarget V β R ε).PosSemidef := by
  have heq : (mixedCovariance V β)⁻¹ - interiorInverseTarget V β R ε =
      (1 - ε) • ((mixedCovariance V β)⁻¹ - R) := by
    unfold interiorInverseTarget
    module
  rw [heq]
  exact hRS.smul (by linarith)

/-- The affine approximation has the original target as its limit at zero. -/
theorem interiorInverseTarget_tendsto (V R : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    Filter.Tendsto (interiorInverseTarget V β R) (nhds 0) (nhds R) := by
  have hc : Continuous (interiorInverseTarget V β R) := by
    unfold interiorInverseTarget
    fun_prop
  simpa only [interiorInverseTarget, sub_zero, one_smul, zero_smul, add_zero] using hc.tendsto 0

/-- Each positive regularization is realized by a positive-definite contraction. -/
theorem exists_interiorInverseTarget_contraction (hV : V.PosSemidef) (hR : R.PosSemidef)
    (hβ : 0 ≤ β) (hlt : β < 1)
    (hRS : ((mixedCovariance V β)⁻¹ - R).PosSemidef) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : Matrix (Fin d) (Fin d) ℝ, T.PosDef ∧ (1 - T.conjTranspose * T).PosSemidef ∧
      T * (mixedCovariance (T * V * T) β)⁻¹ * T = interiorInverseTarget V β R ε :=
  exists_inverseTarget_contraction hV (interiorInverseTarget_posDef hV hR hβ hlt hε hε1)
    hβ hlt (interiorInverseTarget_le_inverse hRS hε1)
end FormalDP
end

end

noncomputable section
namespace FormalDP
variable {p : ℕ}

/-- Isotropic score maps and positive isotropic covariance admit one formula
throughout the closed beta interval, including the sampling endpoint. -/
theorem unifiedMatrixInformation_scalar (a : ℝ) {v : ℝ} (hv : 0 < v)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedMatrixInformation (a • (1 : Matrix (Fin p) (Fin p) ℝ))
      (Matrix.PosSemidef.one.smul hv.le) hβ =
        (a^2 / (β * v + (1 - β) / 2)) • 1 := by
  have hd : 0 < β * v + (1 - β) / 2 := by
    rcases eq_or_lt_of_le hβ.1 with he | hp
    · rw [← he]; norm_num
    · have hm := mul_pos hp hv
      have hn : 0 ≤ (1 - β) / 2 := by linarith [hβ.2]
      linarith
  have he : mixedCovariance (v • (1 : Matrix (Fin p) (Fin p) ℝ)) β =
      (β * v + (1 - β) / 2) • 1 := by simp [mixedCovariance, smul_smul, add_smul]
  have hi : (mixedCovariance (v • (1 : Matrix (Fin p) (Fin p) ℝ)) β)⁻¹ =
      (β * v + (1 - β) / 2)⁻¹ • 1 := by
    rw [he]
    apply Matrix.inv_eq_right_inv
    simp [hd.ne']
  unfold unifiedMatrixInformation
  rw [rangeInverse_eq_inv (mixedCovariance_posDef_of_posDef (Matrix.PosDef.one.smul hv) hβ), hi]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
    Matrix.mul_smul, mul_one, smul_smul]
  congr 1
  ring

end FormalDP
end

noncomputable section
namespace FormalDP
variable {p : ℕ}

theorem unifiedMatrixInformation_posDef_of_invertible
    {A V : Matrix (Fin p) (Fin p) ℝ} (hA : A.det ≠ 0) (hV : V.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedMatrixInformation A hV.posSemidef hβ).PosDef := by
  unfold unifiedMatrixInformation
  rw [rangeInverse_eq_inv (mixedCovariance_posDef_of_posDef hV hβ)]
  exact (mixedCovariance_posDef_of_posDef hV hβ).inv.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)))

/-- For one invertible square score map, inverse loss interpolates exactly
between the two endpoints. The covariance and statistic are held fixed. -/
theorem unifiedMatrixInformation_loss_interpolation
    {A V : Matrix (Fin p) (Fin p) ℝ} (hA : A.det ≠ 0) (hV : V.PosDef)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    finiteInverseLoss W (unifiedMatrixInformation A hV.posSemidef hβ) =
      β * finiteInverseLoss W (unifiedMatrixInformation A hV.posSemidef
        (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) +
      (1 - β) * finiteInverseLoss W (unifiedMatrixInformation A hV.posSemidef
        (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) := by
  have hi {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :=
    (unifiedMatrixInformation_posDef_inversion A hV.posSemidef hb
      (unifiedMatrixInformation_posDef_of_invertible hA hV hb)).2.2
  unfold finiteInverseLoss
  rw [← hi hβ, ← hi (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1),
    ← hi (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1)]
  simp only [mixedCovariance,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

end FormalDP
end
