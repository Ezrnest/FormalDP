import FormalDP.Probability.BoundedStatistics
import FormalDP.LinearAlgebra.InverseLoss
import FormalDP.Statistics.Experiments.FinitePartition
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization

/-!
# Regular-simplex score coordinates and finite configurations

Matrix portion of manuscript `prop:simplex-score-reduction`. The identities
hold for every orthonormal coordinate matrix of the zero-sum tangent space.
Actual score operators, full information regions, and the private efficiency
constant are identified directly from finite score values.
-/
open scoped RealInnerProductSpace
namespace FormalDP
variable {k p d : ℕ}
/-- The matrix of orthogonal projection onto the zero-sum coordinates. -/
noncomputable def centeringMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  1 - (k : ℝ)⁻¹ • Matrix.of (fun _ _ => 1)

/-- Trace energy is invariant under any isometric coordinates on the zero-sum
subspace, for every centered output configuration. -/
theorem simplexFrame_trace (H : Matrix (Fin k) (Fin p) ℝ)
    (hH : H * H.transpose = centeringMatrix k) (U : Matrix (Fin d) (Fin k) ℝ)
    (hU : ∀ a, ∑ j, U a j = 0) :
    Matrix.trace ((U * H).transpose * (U * H)) = Matrix.trace (U.transpose * U) := by
  have hz : U * Matrix.of (fun _ _ : Fin k => (1 : ℝ)) = 0 := by
    ext a b
    simpa [Matrix.mul_apply] using hU a
  have he : U * centeringMatrix k = U := by
    rw [centeringMatrix, Matrix.mul_sub, Matrix.mul_smul, hz]
    simp
  rw [Matrix.transpose_mul, Matrix.trace_mul_cycle, Matrix.mul_assoc U H H.transpose, hH,
    he, Matrix.trace_mul_comm]

/-- Uniform simplex score values k Hᵀe_j cancel the 1/k observation weights. -/
theorem simplexFrame_scoreMatrix (H : Matrix (Fin k) (Fin p) ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (hk : 0 < k) :
    (k : ℝ)⁻¹ • (U * ((k : ℝ) • H)) = U * H := by
  rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.ne_of_gt hk), one_smul]

/-- The normalized simplex statistic has exactly half-identity information in
any orthonormal tangent coordinates. -/
theorem simplexFrame_simplex_information (H : Matrix (Fin k) (Fin p) ℝ)
    (hH : H.transpose * H = 1) :
    let A := ((Real.sqrt 2)⁻¹ • H.transpose) * H
    A.transpose * A = (1 / 2 : ℝ) • 1 := by
  dsimp only
  rw [Matrix.smul_mul, hH]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul]
  congr 1
  rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
end FormalDP
namespace FormalDP
variable {k p d : ℕ}
theorem simplexFrame_trace_configuration (H : Matrix (Fin k) (Fin p) ℝ)
    (hH : H * H.transpose = centeringMatrix k) (v : Fin k → E d)
    (hv : ∑ i, v i = 0) :
    let U := Matrix.of (fun a i => v i a)
    Matrix.trace ((U * H).transpose * (U * H)) = ∑ i, ‖v i‖^2 := by
  dsimp only
  rw [simplexFrame_trace H hH _ (fun a => by
    simpa using congrArg (fun x : E d => x a) hv)]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.norm_eq_abs, pow_two]

theorem simplexFrame_trace_le (H : Matrix (Fin k) (Fin p) ℝ)
    (hH : H * H.transpose = centeringMatrix k) (v : Fin k → E d)
    (hk : 0 < k) (hv : ∑ i, v i = 0) (hd : ∀ i j, ‖v i - v j‖ ≤ 1) :
    let U := Matrix.of (fun a i => v i a)
    Matrix.trace ((U * H).transpose * (U * H)) ≤ ((k : ℝ) - 1) / 2 := by
  dsimp only
  rw [simplexFrame_trace_configuration H hH v hv]
  exact centeredConfiguration_energy_le v hk hv hd
end FormalDP
namespace FormalDP
open scoped RealInnerProductSpace
variable {k p : ℕ}
noncomputable def simplexFrameVertex (H : Matrix (Fin k) (Fin p) ℝ) (i : Fin k) : E p :=
  (Real.sqrt 2)⁻¹ • WithLp.toLp 2 (fun a => H i a)

theorem simplexFrameVertex_dist_sq (H : Matrix (Fin k) (Fin p) ℝ)
    (hH : H * H.transpose = centeringMatrix k) (i j : Fin k) :
    ‖simplexFrameVertex H i - simplexFrameVertex H j‖^2 = if i = j then 0 else 1 := by
  by_cases he : i = j
  · subst j; simp
  · let u : Fin k → E p := fun i => WithLp.toLp 2 (fun a => H i a)
    have hi (i j : Fin k) : ⟪u i, u j⟫ = (H * H.transpose) i j := by
      simp [u, PiLp.inner_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hn : ‖u i - u j‖^2 = 2 := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hi, hi, hi, hH]
      simp [centeringMatrix, he]
      ring
    change ‖(Real.sqrt 2)⁻¹ • u i - (Real.sqrt 2)⁻¹ • u j‖^2 = _
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hn, ite_eq_right he]
    norm_num

theorem simplexFrameVertex_diameter (H : Matrix (Fin k) (Fin p) ℝ)
    (hH : H * H.transpose = centeringMatrix k) (i j : Fin k) :
    ‖simplexFrameVertex H i - simplexFrameVertex H j‖ ≤ 1 := by
  have hh := simplexFrameVertex_dist_sq H hH i j
  split_ifs at hh <;> nlinarith [norm_nonneg (simplexFrameVertex H i - simplexFrameVertex H j)]

theorem simplexFrameVertex_sum (H : Matrix (Fin k) (Fin p) ℝ)
    (hH : ∀ a, ∑ i, H i a = 0) : ∑ i, simplexFrameVertex H i = 0 := by
  ext a
  simp [simplexFrameVertex, ← Finset.mul_sum, hH]

theorem simplexFrameVertex_matrix (H : Matrix (Fin k) (Fin p) ℝ) :
    Matrix.of (fun a i => simplexFrameVertex H i a) = (Real.sqrt 2)⁻¹ • H.transpose := by
  ext a i
  simp [simplexFrameVertex]
end FormalDP
namespace FormalDP
variable {k p d : ℕ}
theorem simplexFrame_column_sum (H : Matrix (Fin k) (Fin p) ℝ) (hk : 0 < k)
    (hleft : H.transpose * H = 1) (hright : H * H.transpose = centeringMatrix k) :
    ∀ a, ∑ i, H i a = 0 := by
  let O : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun _ _ => 1)
  have hOO : O * O = (k : ℝ) • O := by ext i j; simp [O, Matrix.mul_apply]
  have hPO : centeringMatrix k * O = 0 := by
    rw [centeringMatrix, Matrix.sub_mul, Matrix.smul_mul]
    change 1 * O - (k : ℝ)⁻¹ • (O * O) = 0
    rw [hOO, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.ne_of_gt hk)]
    simp
  have hz : H.transpose * O = 0 := by
    calc
      _ = H.transpose * (H * H.transpose) * O := by rw [← Matrix.mul_assoc H.transpose, hleft, Matrix.one_mul]
      _ = H.transpose * (centeringMatrix k * O) := by rw [hright, Matrix.mul_assoc]
      _ = 0 := by rw [hPO, Matrix.mul_zero]
  intro a
  let i : Fin k := ⟨0, hk⟩
  have hh := congrArg (fun A : Matrix (Fin p) (Fin k) ℝ => A a i) hz
  simpa [O, Matrix.mul_apply] using hh

theorem simplexFrame_center_score (H : Matrix (Fin k) (Fin p) ℝ)
    (hH : ∀ a, ∑ i, H i a = 0) (v : Fin k → E d) :
    Matrix.of (fun a i => centerConfiguration v i a) * H =
      Matrix.of (fun a i => v i a) * H := by
  ext a b
  simp [Matrix.mul_apply, centerConfiguration, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hH]

theorem simplexFrame_trace_le_diameter (H : Matrix (Fin k) (Fin p) ℝ) (hk : 0 < k)
    (hleft : H.transpose * H = 1) (hright : H * H.transpose = centeringMatrix k)
    (v : Fin k → E d) (hd : ∀ i j, ‖v i - v j‖ ≤ 1) :
    let U := Matrix.of (fun a i => v i a)
    Matrix.trace ((U * H).transpose * (U * H)) ≤ ((k : ℝ) - 1) / 2 := by
  have hh := simplexFrame_trace_le H hright (centerConfiguration v) hk
    (centerConfiguration_sum v hk) (by simpa only [centerConfiguration_sub] using hd)
  dsimp only at hh ⊢
  rw [simplexFrame_center_score H (simplexFrame_column_sum H hk hleft hright) v] at hh
  exact hh
end FormalDP

namespace FormalDP
variable {k p : ℕ}
theorem simplexFrame_dimension (H : Matrix (Fin k) (Fin p) ℝ) (hk : 0 < k)
    (hleft : H.transpose * H = 1) (hright : H * H.transpose = centeringMatrix k) :
    (p : ℝ) = (k : ℝ) - 1 := by
  have hh := congrArg Matrix.trace hright
  rw [Matrix.trace_mul_comm, hleft, Matrix.trace_one, Fintype.card_fin] at hh
  simpa [centeringMatrix, Matrix.trace, Matrix.diag_apply,
    mul_inv_cancel₀ (by exact_mod_cast Nat.ne_of_gt hk : (k : ℝ) ≠ 0)] using hh

theorem simplexFrame_optimal_trace (H : Matrix (Fin k) (Fin p) ℝ) (hk : 0 < k)
    (hleft : H.transpose * H = 1) (hright : H * H.transpose = centeringMatrix k) :
    let U := Matrix.of (fun a i => simplexFrameVertex H i a)
    Matrix.trace ((U * H).transpose * (U * H)) = ((k : ℝ) - 1) / 2 := by
  dsimp only
  rw [simplexFrameVertex_matrix, simplexFrame_simplex_information H hleft,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    simplexFrame_dimension H hk hleft hright]
  simp only [smul_eq_mul]
  ring
end FormalDP

open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {k p d : ℕ}
theorem simplexFrame_scoreOperator_matrix (P : Measure X) [IsProbabilityMeasure P]
    (f : X → Fin k) (hf : Measurable f) (hk : 0 < k)
    (hp : ∀ i, P.real (f ⁻¹' {i}) = (k : ℝ)⁻¹)
    (H : Matrix (Fin k) (Fin p) ℝ) (s : Score P p)
    (hs : ∀ᵐ x ∂P, s.toFun x = (k : ℝ) • WithLp.toLp 2 (H (f x)))
    (Φ : UnitDiameterStatistic X (E d)) :
    rectangularOperatorMatrix (scoreOperator s Φ.toFun (Φ.memLp P 2)) =
      Matrix.of (fun a i => finiteCellMean P f Φ.toFun i a) * H := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hpos (i : Fin k) : P (f ⁻¹' {i}) ≠ 0 := by
    intro hz
    have hh := hp i
    simp [Measure.real, hz] at hh
    exact hk0 hh.symm
  ext a b
  simp only [rectangularOperatorMatrix, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]
  change (scoreOperator s Φ.toFun (Φ.memLp P 2)
    (EuclideanSpace.basisFun (Fin p) ℝ b)) a = _
  rw [scoreOperator_finiteCellMean P f hf hpos s (fun i => (k : ℝ) • WithLp.toLp 2 (H i)) hs]
  simp [hp, inner_smul_left,
    EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, Matrix.mul_apply, hk0,
    ← mul_assoc]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
end FormalDP
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {k p d : ℕ}
theorem simplexFrame_scoreOperator_trace_le (P : Measure X) [IsProbabilityMeasure P]
    (f : X → Fin k) (hf : Measurable f) (hk : 0 < k)
    (hp : ∀ i, P.real (f ⁻¹' {i}) = (k : ℝ)⁻¹)
    (H : Matrix (Fin k) (Fin p) ℝ) (hleft : H.transpose * H = 1)
    (hright : H * H.transpose = centeringMatrix k) (s : Score P p)
    (hs : ∀ᵐ x ∂P, s.toFun x = (k : ℝ) • WithLp.toLp 2 (H (f x)))
    (Φ : UnitDiameterStatistic X (E d)) :
    let A := rectangularOperatorMatrix (scoreOperator s Φ.toFun (Φ.memLp P 2))
    Matrix.trace (A.transpose * A) ≤ ((k : ℝ) - 1) / 2 := by
  dsimp only
  rw [simplexFrame_scoreOperator_matrix P f hf hk hp H s hs Φ]
  apply simplexFrame_trace_le_diameter H hk hleft hright
  apply finiteCellMean_diameter
  intro i hz
  have hh := hp i
  simp [Measure.real, hz] at hh
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk) : (k : ℝ) ≠ 0) hh.symm

noncomputable def simplexFrameStatistic (f : X → Fin k) (hf : Measurable f)
    (H : Matrix (Fin k) (Fin p) ℝ) (hright : H * H.transpose = centeringMatrix k) :
    UnitDiameterStatistic X (E p) where
  toFun := simplexFrameVertex H ∘ f
  measurable_toFun := (measurable_of_finite _).comp hf
  diameter_le x y := simplexFrameVertex_diameter H hright (f x) (f y)

theorem simplexFrameStatistic_information (P : Measure X) [IsProbabilityMeasure P]
    (f : X → Fin k) (hf : Measurable f) (hk : 0 < k)
    (hp : ∀ i, P.real (f ⁻¹' {i}) = (k : ℝ)⁻¹)
    (H : Matrix (Fin k) (Fin p) ℝ) (hleft : H.transpose * H = 1)
    (hright : H * H.transpose = centeringMatrix k) (s : Score P p)
    (hs : ∀ᵐ x ∂P, s.toFun x = (k : ℝ) • WithLp.toLp 2 (H (f x))) :
    let Φ := simplexFrameStatistic f hf H hright
    let A := rectangularOperatorMatrix (scoreOperator s Φ.toFun (Φ.memLp P 2))
    A.transpose * A = (1 / 2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  dsimp only
  rw [simplexFrame_scoreOperator_matrix P f hf hk hp H s hs]
  have hm : finiteCellMean P f (simplexFrameStatistic f hf H hright).toFun =
      simplexFrameVertex H := by
    funext i
    apply finiteCellMean_comp P f hf (simplexFrameVertex H) i
    intro hz
    have hh := hp i
    simp [Measure.real, hz] at hh
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk) : (k : ℝ) ≠ 0) hh.symm
  rw [hm, simplexFrameVertex_matrix]
  exact simplexFrame_simplex_information H hleft
end FormalDP
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {k p : ℕ}
theorem simplexFrame_information_mem (P : Measure X) [IsProbabilityMeasure P]
    (f : X → Fin k) (hf : Measurable f) (hk : 0 < k)
    (hp : ∀ i, P.real (f ⁻¹' {i}) = (k : ℝ)⁻¹)
    (H : Matrix (Fin k) (Fin p) ℝ) (hleft : H.transpose * H = 1)
    (hright : H * H.transpose = centeringMatrix k) (s : Score P p)
    (hs : ∀ᵐ x ∂P, s.toFun x = (k : ℝ) • WithLp.toLp 2 (H (f x))) :
    (1 / 2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) ∈ diameterMatrixInformationRegion s := by
  apply subset_closure
  let Φ := simplexFrameStatistic f hf H hright
  refine ⟨gram (scoreOperator s Φ.toFun (Φ.memLp P 2)), ⟨p, Φ, rfl⟩, ?_⟩
  rw [operatorMatrix_rectangular_gram]
  exact simplexFrameStatistic_information P f hf hk hp H hleft hright s hs

theorem simplexFrame_informationCoefficient (P : Measure X) [IsProbabilityMeasure P]
    (f : X → Fin k) (hf : Measurable f) (hk : 0 < k)
    (hp : ∀ i, P.real (f ⁻¹' {i}) = (k : ℝ)⁻¹)
    (H : Matrix (Fin k) (Fin p) ℝ) (hleft : H.transpose * H = 1)
    (hright : H * H.transpose = centeringMatrix k) (s : Score P p)
    (hs : ∀ᵐ x ∂P, s.toFun x = (k : ℝ) • WithLp.toLp 2 (H (f x))) :
    informationCoefficient s = ENNReal.ofReal (((k : ℝ) - 1) / 2) := by
  apply le_antisymm
  · apply informationCoefficient_le
    intro d Φ
    rw [← trace_operatorMatrix_gram, operatorMatrix_rectangular_gram]
    exact simplexFrame_scoreOperator_trace_le P f hf hk hp H hleft hright s hs Φ
  · let Φ := simplexFrameStatistic f hf H hright
    have he : Matrix.trace (operatorMatrix p (gram (scoreOperator s Φ.toFun (Φ.memLp P 2)))) =
        ((k : ℝ) - 1) / 2 := by
      rw [operatorMatrix_rectangular_gram, simplexFrameStatistic_information P f hf hk hp H hleft hright s hs,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, simplexFrame_dimension H hk hleft hright]
      simp only [smul_eq_mul]
      ring
    rw [← he]
    exact le_iSup_of_le ⟨_, subset_closure ⟨p, Φ, rfl⟩⟩ le_rfl
end FormalDP

open scoped ENNReal

namespace FormalDP
variable {k p : ℕ}
theorem simplexFrame_score_injective (H : Matrix (Fin k) (Fin p) ℝ) (hk : 0 < k)
    (hright : H * H.transpose = centeringMatrix k) :
    Function.Injective (fun i => (k : ℝ) • WithLp.toLp 2 (H i)) := by
  intro i j hij
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have he : WithLp.toLp 2 (H i) = WithLp.toLp 2 (H j) :=
    (smul_right_injective _ hk0) hij
  have hv : simplexFrameVertex H i = simplexFrameVertex H j := by
    unfold simplexFrameVertex
    exact congrArg (fun x : E p => (Real.sqrt 2)⁻¹ • x) he
  by_contra hn
  have hd := simplexFrameVertex_dist_sq H hright i j
  simp [hv, hn] at hd

variable {X : Type*} [MeasurableSpace X]
theorem simplexScore_information (P : Measure X) [IsProbabilityMeasure P]
    (H : Matrix (Fin k) (Fin p) ℝ) (hk : 0 < k)
    (hleft : H.transpose * H = 1) (hright : H * H.transpose = centeringMatrix k)
    (s : Score P p)
    (hs : ∀ᵐ x ∂P, s.toFun x ∈ Set.range (fun i => (k : ℝ) • WithLp.toLp 2 (H i)))
    (hp : ∀ i, P.real (s.toFun ⁻¹' {(k : ℝ) • WithLp.toLp 2 (H i)}) = (k : ℝ)⁻¹) :
    informationCoefficient s = ENNReal.ofReal (((k : ℝ) - 1) / 2) ∧
      (1 / 2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) ∈ diameterMatrixInformationRegion s := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨f, hf, hval, hmass⟩ := s.exists_finite_label P _
    (simplexFrame_score_injective H hk hright) hs
  have hprob : ∀ i, P.real (f ⁻¹' {i}) = (k : ℝ)⁻¹ := by
    intro i
    simpa only [Measure.real, hmass i] using hp i
  exact ⟨simplexFrame_informationCoefficient P f hf hk hprob H hleft hright s hval,
    simplexFrame_information_mem P f hf hk hprob H hleft hright s hval⟩
end FormalDP
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {k p : ℕ}
theorem simplexScore_privateEfficiencyConstant (P : Measure X) [IsProbabilityMeasure P]
    (H : Matrix (Fin k) (Fin p) ℝ) (hk : 0 < k)
    (hleft : H.transpose * H = 1) (hright : H * H.transpose = centeringMatrix k)
    (s : Score P p)
    (hs : ∀ᵐ x ∂P, s.toFun x ∈ Set.range (fun i => (k : ℝ) • WithLp.toLp 2 (H i)))
    (hp : ∀ i, P.real (s.toFun ⁻¹' {(k : ℝ) • WithLp.toLp 2 (H i)}) = (k : ℝ)⁻¹) :
    privateEfficiencyConstant s 1 = ENNReal.ofReal ((k : ℝ) - 1) := by
  have hdim := simplexFrame_dimension H hk hleft hright
  obtain ⟨hΓ, hmem⟩ := simplexScore_information P H hk hleft hright s hs hp
  have henv : traceInformationEnvelope s = (p : ℝ) / 2 := by
    rw [← informationCoefficient_toReal_eq_traceEnvelope, hΓ, ← hdim,
      ENNReal.toReal_ofReal (by positivity)]
  by_cases hp0 : p = 0
  · subst p
    have hz : (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Subsingleton.elim _ _
    rw [hz, privateEfficiencyConstant_zero_weight, ← hdim]
    norm_num
  have hpp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  apply le_antisymm
  · have hle : privateEfficiencyConstant s 1 ≤ (2 : ℝ≥0∞)⁻¹ *
        extendedInverseLoss 1 ((1 / 2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
      unfold privateEfficiencyConstant
      exact mul_le_mul_right (iInf_le (fun J : diameterMatrixInformationRegion s =>
        extendedInverseLoss 1 J.val) ⟨_, hmem⟩) _
    have hpd : ((1 / 2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by norm_num)
    rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hpd] at hle
    have hv : finiteInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ) ((1 / 2 : ℝ) • 1) = 2 * p := by
      simp [finiteInverseLoss, Matrix.inv_smul, Matrix.trace_smul]
    rw [hv] at hle
    have he : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * p) = ENNReal.ofReal (p : ℝ) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      rw [ENNReal.ofReal_ofNat, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [he, hdim] at hle
    exact hle
  · have hle := privateEfficiencyConstant_one_lower_of_trace s (by rw [henv]; positivity)
    rw [henv] at hle
    have he : (p : ℝ)^2 / (2 * ((p : ℝ) / 2)) = p := by field_simp
    rw [he, hdim] at hle
    exact hle
end FormalDP

namespace FormalDP
variable {k p : ℕ}
theorem simplexIsometry_matrix (L : E p →ₗᵢ[ℝ] E k) (hk : 0 < k)
    (hrange : ∀ y : E k, (∑ i, y i) = 0 ↔ ∃ x, L x = y) :
    let H := rectangularOperatorMatrix L.toContinuousLinearMap
    H.transpose * H = 1 ∧ H * H.transpose = centeringMatrix k := by
  let A := L.toContinuousLinearMap
  let H := rectangularOperatorMatrix A
  have hleft : H.transpose * H = 1 := by
    rw [← operatorMatrix_rectangular_gram]
    have he : gram A = ContinuousLinearMap.id ℝ (E p) := L.adjoint_comp_self
    rw [he]
    exact LinearMap.toMatrix_id _
  have hsum (x : E p) : ∑ i, (L x) i = 0 := (hrange (L x)).mpr ⟨x, rfl⟩
  let u : E k := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hu : A.adjoint u = 0 := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [A, u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum]
  have hproj (y : E k) : A (A.adjoint y) = y - ((k : ℝ)⁻¹ * ∑ i, y i) • u := by
    let z := y - ((k : ℝ)⁻¹ * ∑ i, y i) • u
    have hz : ∑ i, z i = 0 := by
      simp [z, u, Finset.sum_sub_distrib, ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast Nat.ne_of_gt hk : (k : ℝ) ≠ 0)]
    obtain ⟨x, hx⟩ := (hrange z).mp hz
    have ha : A.adjoint z = A.adjoint y := by simp [z, map_sub, map_smul, hu]
    rw [← ha, ← hx]
    have hi : A.adjoint (A x) = x := congrArg (fun B : E p →L[ℝ] E p => B x) L.adjoint_comp_self
    change A (A.adjoint (A x)) = z
    rw [hi]
    exact hx
  refine ⟨hleft, ?_⟩
  have hm : operatorMatrix k (A.comp A.adjoint) = H * H.transpose := by
    have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
    simpa only [ContinuousLinearMap.id_comp, hid, Matrix.mul_one]
      using operatorMatrix_rectangular_covariance A (ContinuousLinearMap.id ℝ (E p))
  rw [← hm]
  ext i j
  rw [operatorMatrix_apply]
  change ⟪EuclideanSpace.basisFun (Fin k) ℝ i, A (A.adjoint _)⟫ = _
  rw [hproj]
  simp [centeringMatrix, u, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, Matrix.one_apply]
end FormalDP

namespace FormalDP
variable {k p : ℕ}
theorem simplexIsometry_adjoint_basis (L : E p →ₗᵢ[ℝ] E k) (i : Fin k) :
    L.toContinuousLinearMap.adjoint (EuclideanSpace.basisFun (Fin k) ℝ i) =
      WithLp.toLp 2 (rectangularOperatorMatrix L.toContinuousLinearMap i) := by
  ext a
  have hh := ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap
    (EuclideanSpace.basisFun (Fin p) ℝ a) (EuclideanSpace.basisFun (Fin k) ℝ i)
  simpa [rectangularOperatorMatrix, LinearMap.toMatrix_apply,
    OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using hh
end FormalDP

namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {k p : ℕ}
theorem simplexIsometry_information (P : Measure X) [IsProbabilityMeasure P]
    (L : E p →ₗᵢ[ℝ] E k) (hk : 0 < k)
    (hrange : ∀ y : E k, (∑ i, y i) = 0 ↔ ∃ x, L x = y)
    (s : Score P p)
    (hs : ∀ᵐ x ∂P, s.toFun x ∈ Set.range (fun i => (k : ℝ) •
      L.toContinuousLinearMap.adjoint (EuclideanSpace.basisFun (Fin k) ℝ i)))
    (hp : ∀ i, P.real (s.toFun ⁻¹' {(k : ℝ) •
      L.toContinuousLinearMap.adjoint (EuclideanSpace.basisFun (Fin k) ℝ i)}) = (k : ℝ)⁻¹) :
    informationCoefficient s = ENNReal.ofReal (((k : ℝ) - 1) / 2) ∧
      (1 / 2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) ∈ diameterMatrixInformationRegion s ∧
      privateEfficiencyConstant s 1 = ENNReal.ofReal ((k : ℝ) - 1) := by
  obtain ⟨hleft, hright⟩ := simplexIsometry_matrix L hk hrange
  simp_rw [simplexIsometry_adjoint_basis] at hs hp
  obtain ⟨hg, hm⟩ := simplexScore_information P _ hk hleft hright s hs hp
  exact ⟨hg, hm, simplexScore_privateEfficiencyConstant P _ hk hleft hright s hs hp⟩
end FormalDP

namespace FormalDP
variable {k p : ℕ}
/-- The centered formula in the manuscript equals the implemented simplex vertex. -/
theorem simplexIsometry_centered_vertex (L : E p →ₗᵢ[ℝ] E k)
    (hrange : ∀ y : E k, (∑ i, y i) = 0 ↔ ∃ x, L x = y) (j : Fin k) :
    (Real.sqrt 2)⁻¹ • L.toContinuousLinearMap.adjoint
      (EuclideanSpace.basisFun (Fin k) ℝ j - (k : ℝ)⁻¹ • WithLp.toLp 2 (fun _ => (1 : ℝ))) =
    simplexFrameVertex (rectangularOperatorMatrix L.toContinuousLinearMap) j := by
  have hsum (x : E p) : ∑ i, (L x) i = 0 := (hrange (L x)).mpr ⟨x, rfl⟩
  have hu : L.toContinuousLinearMap.adjoint (WithLp.toLp 2 (fun _ : Fin k => (1 : ℝ))) = 0 := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum]
  rw [map_sub, map_smul, hu, smul_zero, sub_zero, simplexIsometry_adjoint_basis]
  rfl
end FormalDP
