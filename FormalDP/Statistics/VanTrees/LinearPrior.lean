import FormalDP.Statistics.VanTrees.CompactDomain
import FormalDP.Statistics.VanTrees.CosineProduct
import FormalDP.LinearAlgebra.Factorization

/-!
# Compact priors under invertible changes of coordinates

Transporting a compact prior is useful when the target and the local
Fisher matrices are aligned with different subspaces. In particular
every positive definite matrix occurs as the Fisher information of a
compactly supported continuously differentiable probability density.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace FormalDP
namespace CompactPrior
variable {p : ℕ} {Θ : Set (E p)} (π : CompactPrior Θ) (B : E p ≃L[ℝ] E p)

def jacobian (B : E p ≃L[ℝ] E p) : ℝ≥0 :=
  ⟨|(LinearMap.det B.symm.toLinearEquiv.toLinearMap)⁻¹|, abs_nonneg _⟩

theorem jacobian_pos : 0 < (jacobian B : ℝ) :=
  abs_pos.mpr (inv_ne_zero B.symm.toLinearEquiv.isUnit_det'.ne_zero)

theorem volume_map_symm :
    volume.map B.symm = (jacobian B : ℝ≥0∞) • volume := by
  have he := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    B.symm.toLinearEquiv.isUnit_det'.ne_zero
  rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)] at he
  exact he

def linearDensity (x : E p) : ℝ≥0 := jacobian B * π.density (B x)

theorem linearDensity_smooth : ContDiff ℝ 1 (fun x => (π.linearDensity B x : ℝ)) :=
  contDiff_const.mul (π.smooth.comp B.contDiff)

theorem linearDensity_law : π.law.map B.symm =
    volume.withDensity (fun x => (π.linearDensity B x : ℝ≥0∞)) := by
  have hm := (measurable_coe_nnreal_real_iff.mp π.smooth.continuous.measurable).coe_nnreal_ennreal
  have h := map_withDensity_measurableEquiv B.symm.toHomeomorph.toMeasurableEquiv volume _ hm
  change π.law.map B.symm =
    (volume.map B.symm).withDensity (fun x => (π.density (B x) : ℝ≥0∞)) at h
  have hf : Measurable (fun x => (π.density (B x) : ℝ≥0∞)) := hm.comp B.continuous.measurable
  rw [h, volume_map_symm, withDensity_smul_measure, ← withDensity_smul _ hf]
  rfl

theorem linearDensity_score (x : E p) :
    priorLogScore (π.linearDensity B) x = B.toContinuousLinearMap.adjoint (π.score.toFun (B x)) := by
  let c : ℝ := jacobian B
  have hc : c ≠ 0 := (jacobian_pos B).ne'
  let u := gradient (fun z => (π.density z : ℝ)) (B x)
  have he : HasGradientAt (fun z => (π.linearDensity B z : ℝ))
      (c • B.toContinuousLinearMap.adjoint u) x := by
    have hu : HasGradientAt (fun z => (π.density z : ℝ)) u (B x) :=
      (π.smooth.differentiable (by norm_num) _).hasGradientAt
    have ha := (hu.hasFDerivAt.comp x B.hasFDerivAt).const_mul c
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmap : InnerProductSpace.toDual ℝ (E p) (c • B.toContinuousLinearMap.adjoint u) =
        c • ((InnerProductSpace.toDual ℝ (E p) u).comp B.toContinuousLinearMap) := by
      ext z
      simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial,
        ContinuousLinearMap.adjoint_inner_left, smul_apply,
        ContinuousLinearMap.comp_apply,smul_eq_mul]
    rw [hmap]
    exact ha
  change priorLogScore _ _ = B.toContinuousLinearMap.adjoint (priorLogScore π.density (B x))
  rw [priorLogScore, he.gradient, priorLogScore, map_smul, smul_smul]
  change ((c * (π.density (B x) : ℝ))⁻¹ * c) • _ = _
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]

theorem linearDensity_memLp :
    MemLp (priorLogScore (π.linearDensity B)) 2 (π.law.map B.symm) := by
  have hp : MeasurePreserving B (π.law.map B.symm) π.law := by
    refine ⟨B.continuous.measurable, ?_⟩
    rw [Measure.map_map B.continuous.measurable B.symm.continuous.measurable,
      show B ∘ B.symm = id from funext B.apply_symm_apply, Measure.map_id]
  rw [funext (π.linearDensity_score B)]
  exact (π.score.memLp.comp_measurePreserving hp).continuousLinearMap_comp _

theorem linearDensity_finite :
    FiniteFisher (volume.withDensity (fun x => (π.linearDensity B x : ℝ≥0∞)))
      (gradient (fun x => Real.log (π.linearDensity B x : ℝ))) := by
  have h := π.linearDensity_memLp B
  rw [π.linearDensity_law] at h
  have hc := π.linearDensity_smooth B
  have he := density_log_score_ae volume (fun _ => π.linearDensity B) id
    (measurable_coe_nnreal_real_iff.mp hc.continuous.measurable)
    (Filter.Eventually.of_forall (hc.differentiable (by norm_num)))
  intro i
  simpa only [EuclideanSpace.inner_basisFun_real,id_eq] using
    ((h.ae_eq he).inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ i)).integrable_sq

/-- The prior on the preimage of the original compact domain. -/
def linear : CompactPrior (B ⁻¹' Θ) where
  compact := B.toHomeomorph.isCompact_preimage.mpr π.compact
  density := π.linearDensity B
  smooth := π.linearDensity_smooth B
  probability := by
    rw [← π.linearDensity_law]
    exact (Measure.isProbabilityMeasure_map_iff B.symm.continuous.measurable.aemeasurable).mpr inferInstance
  concentrated := by
    rw [← π.linearDensity_law]
    change ∀ᵐ θ ∂π.law.map B.symm, B θ ∈ Θ
    rw [ae_map_iff B.symm.continuous.measurable.aemeasurable
      (B.continuous.measurable π.compact.measurableSet)]
    simp only [B.apply_symm_apply]
    exact π.concentrated
  finite := π.linearDensity_finite B

theorem linear_law : (π.linear B).law = π.law.map B.symm :=
  (π.linearDensity_law B).symm

theorem linear_score (x : E p) :
    (π.linear B).score.toFun x = B.toContinuousLinearMap.adjoint (π.score.toFun (B x)) :=
  π.linearDensity_score B x

/-- Fisher information of the transformed density is the congruence by B. -/
theorem linear_fisher :
    fisherInformation (π.linear B).score =
      pullbackWeight B.toContinuousLinearMap (fisherInformation π.score) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (pullbackWeight_positiveSemidefinite _ (fisherInformation_positiveSemidefinite π.score)).1
  intro v
  rw [pullbackWeight_quadratic, fisherInformation_quadratic, fisherInformation_quadratic]
  simp_rw [linear_score, ContinuousLinearMap.adjoint_inner_left]
  rw [linear_law]
  have he := integral_map_equiv B.symm.toHomeomorph.toMeasurableEquiv
    (μ := π.law) (fun x => ⟪π.score.toFun (B x),B v⟫ ^ 2)
  change (∫ x, ⟪π.score.toFun (B x),B v⟫ ^ 2 ∂π.law.map B.symm) =
    ∫ x, ⟪π.score.toFun (B (B.symm x)),B v⟫ ^ 2 ∂π.law at he
  simp only [B.apply_symm_apply] at he
  exact he

theorem linear_information :
    (π.linear B).information =
      (rectangularOperatorMatrix B.toContinuousLinearMap)ᵀ * π.information *
        rectangularOperatorMatrix B.toContinuousLinearMap := by
  rw [← fisher,linear_fisher,operatorMatrix_pullbackWeight,π.fisher]

open CosinePrior in
/-- The compact cosine prior as a density on its closed cube. -/
def cosine (p : ℕ) {a : ℝ} (ha : 0 < a) : CompactPrior (cube p a) where
  compact := cube_compact p a
  density := CosinePrior.density p a
  probability := CosinePrior.probability p ha
  concentrated := prior_ae_mem_of_tsupport_subset _ (measurable_density p ha)
    (CosinePrior.support p ha)
  smooth := density_c1 p ha
  finite := by
    have hc := density_c1 p ha
    have he := density_log_score_ae volume (fun _ => CosinePrior.density p a) id
      (measurable_density p ha) (Filter.Eventually.of_forall (hc.differentiable (by norm_num)))
    have hh := (vectorScore_memLp p ha).ae_eq (priorLogScore_eq p ha).symm
    intro i
    simpa only [EuclideanSpace.inner_basisFun_real,id_eq] using
      ((hh.ae_eq he).inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ i)).integrable_sq

theorem cosine_information (p : ℕ) {a : ℝ} (ha : 0 < a) :
    (cosine p ha).information = CosinePrior.information a •
      (1 : Matrix (Fin p) (Fin p) ℝ) := by
  let : IsProbabilityMeasure (CosinePrior.prior p a) := CosinePrior.probability p ha
  rw [← fisher]
  exact CosinePrior.fisher p ha

/-- Trace of the product cosine prior on a cube of half-width a. -/
theorem cosine_trace (p : ℕ) {a : ℝ} (ha : 0 < a) :
    (cosine p ha).information.trace = Real.pi ^ 2 / a ^ 2 * p := by
  rw [cosine_information, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, CosinePrior.information]

/-- Every positive definite matrix is realized by a product of
cosine densities in suitable linear coordinates. The domain is
explicitly a parallelepiped, including the zero-dimensional case. -/
theorem exists_linear_cosine {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.PosDef) :
    ∃ B : E p ≃L[ℝ] E p, ((cosine p Real.pi_pos).linear B).information = J := by
  let W := (operatorMatrix p).symm J
  have he : operatorMatrix p W = J := (operatorMatrix p).apply_symm_apply J
  have hw : PositiveDefinite W := (operatorMatrix_posDef_iff W).mp (he.symm ▸ hJ)
  obtain ⟨B,hB⟩ := positiveDefinite_exists_linearEquiv_norm_sq hw
  have hg : gram B.toContinuousLinearMap = W := by
    refine selfAdjoint_eq_of_quadratic_eq (gram_selfAdjoint _) hw.1 (fun v => ?_)
    rw [gram_inner,real_inner_self_eq_norm_sq]
    exact hB v
  refine ⟨B,?_⟩
  rw [linear_information,cosine_information,CosinePrior.information,
    div_self (pow_ne_zero 2 Real.pi_ne_zero), one_smul,Matrix.mul_one,
    ← operatorMatrix_rectangular_gram,hg,he]

/-- Characterization of the prior matrices allowed by Assumption 1(iv)–(vi). -/
theorem exists_information_iff (J : Matrix (Fin p) (Fin p) ℝ) :
    (∃ (Θ : Set (E p)) (π : CompactPrior Θ), π.information = J) ↔ J.PosDef := by
  constructor
  · rintro ⟨Θ,π,rfl⟩
    exact π.posDef
  · intro h
    obtain ⟨B,hB⟩ := exists_linear_cosine h
    exact ⟨_,_,hB⟩

end CompactPrior
end FormalDP
end
