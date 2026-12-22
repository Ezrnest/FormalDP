import FormalDP.Papers.FederatedVanTrees.BayesianRisk.Rates
import FormalDP.Papers.FederatedVanTrees.Allocation.ScalarFunctional

/-!
# Directional information bounds for rectangular targets

A one-column test in the scalar dual bounds the entire information
matrix of every allocation. The resulting Loewner bound need not be
attainable in every direction simultaneously.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate

variable {p d : ℕ} {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

namespace AllocationData
variable {Θ : Type*} [MeasurableSpace Θ] (D : AllocationData Θ ι p)

theorem total_le_scalarInformation (h₀ : D.J₀.PosDef)
    {B : Θ → ι → Mat} (hb : B ∈ D.feasible) :
    (D.scalarInformation - D.total B).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (D.scalarInformation_posDef h₀).isHermitian.sub (D.total_posDef h₀ hb).isHermitian
  intro v
  let X : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun i _ => v i
  have he (A : Mat) : traceQuadratic A X = v ⬝ᵥ A *ᵥ v := by
    rw [traceQuadratic, Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, X, Matrix.mulVec, dotProduct]
  have hu := (D.dual_spec 0 X hb).1
  rw [D.scalar_dual, traceReward, traceReward, sub_le_sub_iff_left, he, he] at hu
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  exact hu

theorem total_le_of_capped (h₀ : D.J₀.PosDef)
    {B : Θ → ι → Mat} (hb : B ∈ D.feasible) (A : ι → Mat)
    (hA : ∀ᵐ θ ∂D.prior, ∀ i, (A i - min 1 (D.budget i) • D.J θ i).PosSemidef) :
    (D.J₀ + ∑ i, A i - D.total B).PosSemidef := by
  letI := D.probability
  have hh := matrix_integral_posSemidef _
    ((integrable_const (∑ i, A i)).sub D.cappedField_integrable) (by
      filter_upwards [hA] with θ he
      simp only [Pi.sub_apply, cappedField, ← Finset.sum_sub_distrib]
      exact Matrix.posSemidef_sum _ fun i _ => he i)
  simp only [Pi.sub_apply] at hh
  erw [integral_sub (integrable_const (∑ i, A i)) D.cappedField_integrable, integral_const,
    probReal_univ, one_smul] at hh
  have ha := D.total_le_scalarInformation h₀ hb
  rw [scalarInformation] at ha
  convert! hh.add ha using 1
  abel

end AllocationData


theorem trace_inverse_lower {A H : Mat} (hA : A.PosDef) (hH : H.PosDef)
    {c : ℝ} (hc : 0 < c) (hle : (c • H - A).PosSemidef)
    (R : Matrix (Fin d) (Fin p) ℝ) :
    Matrix.trace (R * H⁻¹ * Rᵀ) / c ≤ Matrix.trace (R * A⁻¹ * Rᵀ) := by
  have hw : (Rᵀ * R).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hu := finiteInverseLoss_antitone hw hA (hH.smul hc) hle
  rw [finiteInverseLoss_smul_information _ hH hc] at hu
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle R A⁻¹, div_eq_inv_mul]
  exact hu

namespace FederatedSample
variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {U : Set (E p)} (F : FederatedSample U X n)

/-- An explicit information comparison for every linear target. The
budget factor multiplies the full site Fisher matrix, even at rank zero. -/
theorem envelope_minimax {a : ℝ} (ha : 0 < a) (hρ : ∀ i, 0 ≤ ρ i)
    (hi : ∀ i, Integrable (fun θ => F.info θ i) (prior p a))
    (hs : cube p a ⊆ U) (L : E p →L[ℝ] E d) (A : ι → Mat)
    (hA : ∀ θ ∈ cube p a, ∀ i, (A i - min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) •
      F.info θ i).PosSemidef)
    {H : Mat} (hH : H.PosDef) {c : ℝ} (hc : 0 < c)
    (hle : (c • H - (information a • (1 : Mat) + ∑ i, A i)).PosSemidef) :
    let R := rectangularOperatorMatrix L
    ENNReal.ofReal (Matrix.trace (R * H⁻¹ * Rᵀ) / c) ≤
      federatedMinimaxRisk n ρ U F.law L := by
  letI := probability p ha
  let D := F.cosineProblem ha hρ hi
  have h₀ : D.J₀.PosDef := fisher_posDef p ha
  refine le_trans ?_ (F.minimax ha hρ hi hs L)
  refine le_iInf fun B => le_iInf fun hb => ENNReal.ofReal_le_ofReal ?_
  apply trace_inverse_lower (D.total_posDef h₀ hb) hH hc
  have hu := D.total_le_of_capped h₀ hb A (by
    filter_upwards [prior_ae_mem_of_tsupport_subset (density p a)
      (measurable_density p ha) (support p ha)] with θ hθ
    exact hA θ hθ)
  rw [show D.J₀ = _ from F.cosine_prior_info ha hρ hi] at hu
  simpa only [sub_add_sub_cancel] using hle.add hu

end FederatedSample
end FormalDP
end
