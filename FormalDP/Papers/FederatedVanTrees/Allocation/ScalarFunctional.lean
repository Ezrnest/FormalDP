import FormalDP.Papers.FederatedVanTrees.Allocation.ExactDual

/-!
# Scalar targets

Rank one makes the fractional Ky Fan penalty a quadratic form in the
trial vector. This gives the closed form of `cor:scalar-functional-closed`
even for singular raw Fisher matrices.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise ENNReal
namespace FormalDP
variable {Θ ι : Type*} [MeasurableSpace Θ] {p : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => Θ → ι → Matrix (Fin p) (Fin p) ℝ

private theorem fractionalKyFan_full {C : Mat} (hC : C.PosSemidef) {t : ℝ}
    (ht : (C.rank : ℝ) ≤ t) : fractionalKyFan t hC = Matrix.trace C := by
  have hn := (Nat.cast_nonneg C.rank).trans ht
  obtain ⟨B,hb,hu,_,he⟩ := fractionalKyFan_exists hn hC
  apply le_antisymm
  · have h := trace_mul_mono_right hC hu
    rwa [mul_one, Matrix.trace_mul_comm, he] at h
  · have h := projection_bounds (informationProjection_hermitian hC)
      (informationProjection_idempotent _)
    have h' := (fractionalKyFan_optimal hn hC h.1 h.2
      ((informationProjection_trace hC).trans_le ht)).1
    rwa [informationProjection, self_mul_rangeInverse_mul_self] at h'

/-- The scalar target penalty in B.3, retaining both zero cases. -/
theorem fractionalKyFan_rank_one {C : Mat} (hC : C.PosSemidef) (hr : C.rank ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    fractionalKyFan t hC = min 1 t * Matrix.trace C := by
  have hu : (C.rank : ℝ) ≤ 1 := by exact_mod_cast hr
  rcases le_total 1 t with h | h
  · rw [min_eq_left h, one_mul, fractionalKyFan_full hC (hu.trans h)]
  rw [min_eq_right h, ← fractionalKyFan_full hC hu, fractionalKyFan, fractionalKyFan, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  congr 1
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · simp [fractionalWeight, hi, min_eq_left h, min_eq_right ht]
  · have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
    have hu' : t ≤ i.val := h.trans hi'
    rw [fractionalWeight, fractionalWeight, min_eq_left (show t ≤ (i : ℝ) + 1 by linarith),
      min_eq_left hu', min_eq_left (show 1 ≤ (i : ℝ) + 1 by linarith), min_eq_left hi',
      sub_self, sub_self, mul_zero]

namespace AllocationData
variable (D : AllocationData Θ ι p)

local notation "Column" => Matrix (Fin p) (Fin 1) ℝ
local notation "Row" => Matrix (Fin 1) (Fin p) ℝ

theorem supportTerm_scalar (X : Column) (θ : Θ) (i : ι) :
    D.supportTerm X θ i = min 1 (D.budget i) * traceQuadratic (D.J θ i) X := by
  have hr : (D.testMatrix X θ i).rank ≤ 1 := by
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_mul_le_left X Xᵀ).trans (X.rank_le_card_width.trans (Fintype.card_fin 1).le)))
  rw [supportTerm, fractionalKyFan_rank_one (D.testMatrix_psd X θ i) hr (D.budget_nonneg i),
    testMatrix, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self _ (D.psd θ i).nonneg,
    traceQuadratic, Matrix.trace_mul_cycle Xᵀ, Matrix.trace_mul_comm]

variable [Fintype ι]

def cappedField (θ : Θ) : Mat :=
  ∑ i, min 1 (D.budget i) • D.J θ i

/-- The matrix in brackets in `eq:scalar-functional-closed`. -/
def scalarInformation : Mat := D.J₀ + ∫ θ, D.cappedField θ ∂D.prior

theorem cappedField_integrable : Integrable D.cappedField D.prior := by
  apply Integrable.of_eval
  intro a
  apply Integrable.of_eval
  intro b
  simp only [cappedField, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply integrable_finsetSum
  intro i _
  have hi : Integrable (fun θ => D.J θ i) D.prior := by
    apply (D.integrable i).mono' (D.measurable i).aestronglyMeasurable
    exact Eventually.of_forall fun _ => le_rfl
  exact ((hi.eval a).eval b).const_mul _

theorem scalarInformation_posDef (h : D.J₀.PosDef) : D.scalarInformation.PosDef := by
  letI := D.probability
  exact h.add_posSemidef (matrix_integral_posSemidef _ D.cappedField_integrable
    (Eventually.of_forall fun θ => Matrix.posSemidef_sum _ fun i _ =>
      (D.psd θ i).smul (le_min zero_le_one (D.budget_nonneg i))))

theorem scalar_dual (L : Row) (X : Column) :
    D.dual L X = traceReward L D.scalarInformation X := by
  have he (θ : Θ) : ∑ i, D.supportTerm X θ i = quadraticMap X (D.cappedField θ) := by
    rw [cappedField, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [D.supportTerm_scalar, map_smul]
    rfl
  have hq : traceQuadratic D.scalarInformation X =
      traceQuadratic D.J₀ X + ∫ θ, ∑ i, D.supportTerm X θ i ∂D.prior := by
    simp_rw [he]
    exact (map_add (quadraticMap X) D.J₀ (∫ θ, D.cappedField θ ∂D.prior)).trans
      (congrArg (traceQuadratic D.J₀ X + ·)
        ((quadraticMap X).integral_comp_comm D.cappedField_integrable).symm)
  rw [dual, traceReward, traceReward, hq, sub_add_eq_sub_sub]

/-- The entire infimum in B.2 has a closed form in the scalar case. -/
theorem scalar_closed (h : D.J₀.PosDef) (L : Row) :
    (⨅ B, ⨅ _ : IsFeasibleAllocation D.psd D.n D.ρ B,
      ENNReal.ofReal (Matrix.trace (L * (allocationInformation D.prior D.J₀ D.J B)⁻¹ * Lᵀ))) =
      ENNReal.ofReal (Matrix.trace (L * D.scalarInformation⁻¹ * Lᵀ)) := by
  rw [D.functional_dual h L]
  have hs : IsGreatest (Set.range (D.dual L)) (Matrix.trace (L * D.scalarInformation⁻¹ * Lᵀ)) := by
    have hi := D.scalarInformation_posDef h
    refine ⟨⟨_, (D.scalar_dual L _).trans (traceReward_eq L hi)⟩, ?_⟩
    rintro _ ⟨X,rfl⟩
    exact (D.scalar_dual L X).trans_le (traceReward_le L hi X)
  exact congrArg ENNReal.ofReal hs.csSup_eq

end AllocationData

open ProbabilityTheory
open scoped NNReal RealInnerProductSpace
variable [Fintype ι]
namespace FederatedProtocol
variable {n : ι → ℕ} {ρ : ι → ℝ} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
    {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]
    [MeasurableSpace.CountableOrCountablyGenerated (E p) (PublicSeed × (ℕ → ι × Message))]
    (P : FederatedProtocol PublicSeed PrivateSeed X Message n)
    (μ : (i : ι) → Fin (n i) → Kernel (E p) (X i)) [∀ i j, IsMarkovKernel (μ i j)]
    (s : ∀ θ i j, Score (μ i j θ) p)
    (hs : ∀ i j, Measurable (fun z : E p × X i => (s z.1 i j).toFun z.2))
    (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsTranscriptZCDP ρ)

local notation "laws" => (fun θ i j => μ i j θ)
local notation "raw" => (fun θ => clientFisher (laws θ) (s θ))
local notation "G" => PublicSeed × (ℕ → ι × Message)
include hs hρ hP

variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (K : Kernel (E p) (PublicSeed × (ℕ → ι × Message))) [IsMarkovKernel K]
    (t : ∀ θ, Score (K θ) p)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))

/-- Raw experiment inputs to the dual with exactly the hypotheses of B.2. -/
def allocationProblem
    (hm₀ : ∀ i j, Measurable (fun z : E p × X i => (s z.1 i j).toFun z.2))
    (hρ₀ : ∀ i, 0 ≤ ρ i)
    (hi : ∀ i, Integrable (fun θ => ‖fisherInformation
      (independentScore (laws θ i) (s θ i))‖) πq)
    : AllocationData (E p) ι p where
  prior := πq
  probability := inferInstance
  J₀ := Jπ
  J := raw
  psd := fun θ => clientFisher_posSemidef (laws θ) (s θ)
  measurable := clientFisher_stronglyMeasurable μ s hm₀
  integrable := integrable_clientFisher μ s hm₀ πq hi
  n := n
  ρ := ρ
  nonneg := hρ₀

/-- The dual risk inequality in B.2 for the actual private experiment. -/
theorem functionalVanTrees_dual {ν : Measure G} [SFinite ν] {d : ℕ}
    (hi : ∀ i, Integrable (fun θ => ‖fisherInformation
      (independentScore (laws θ i) (s θ i))‖) πq)
    (ht : ∀ᵐ θ ∂πq, P.IsIndependentTranscriptScore (laws θ) (s θ) (t θ))
    (hm : Measurable (fun z : E p × G => (t z.1).toFun z.2))
    (f : E p → G → ℝ≥0) (hf : Measurable (fun z : E p × G => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport q, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(t θ).toFun y, b⟫) θ b)
    (hJπ : (Jπ).PosDef) (ψ : E p → E d) (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ)
    (hψm : Measurable ψ) (hD : Integrable (fderiv ℝ ψ) πq)
    (T : G → E d) (hT : Measurable T) :
    let D := allocationProblem μ s q hc hI hs hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    ENNReal.ofReal (⨆ Y, D.dual L Y) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - ψ θ‖^2) ∂K θ ∂πq := by
  intro D L
  rw [← D.functional_dual hJπ L]
  exact P.functionalVanTrees μ s hs hρ hP q hc hI K t hi ht hm f hf hl hd hJπ ψ hψ hψm hD T hT

/-- `cor:scalar-functional-closed` (B.3) with the scalar written in its
single Euclidean coordinate and the gradient as a row. -/
theorem scalarVanTrees {ν : Measure G} [SFinite ν]
    (hi : ∀ i, Integrable (fun θ => ‖fisherInformation
      (independentScore (laws θ i) (s θ i))‖) πq)
    (ht : ∀ᵐ θ ∂πq, P.IsIndependentTranscriptScore (laws θ) (s θ) (t θ))
    (hm : Measurable (fun z : E p × G => (t z.1).toFun z.2))
    (f : E p → G → ℝ≥0) (hf : Measurable (fun z : E p × G => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport q, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(t θ).toFun y, b⟫) θ b)
    (hJπ : (Jπ).PosDef) (ψ : E p → E 1) (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ)
    (hψm : Measurable ψ) (hD : Integrable (fderiv ℝ ψ) πq)
    (T : G → E 1) (hT : Measurable T) :
    let D := allocationProblem μ s q hc hI hs hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    ENNReal.ofReal (Matrix.trace (L * D.scalarInformation⁻¹ * Lᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal ((T y 0 - ψ θ 0)^2) ∂K θ ∂πq := by
  intro D L
  have he (θ : E p) (y : G) : ‖T y - ψ θ‖ ^ 2 = (T y 0 - ψ θ 0)^2 := by
    simp [EuclideanSpace.norm_sq_eq]
  rw [← D.scalar_closed hJπ L]
  simp_rw [← he]
  exact P.functionalVanTrees μ s hs hρ hP q hc hI K t hi ht hm f hf hl hd hJπ ψ hψ hψm hD T hT

end FederatedProtocol
end FormalDP
end
