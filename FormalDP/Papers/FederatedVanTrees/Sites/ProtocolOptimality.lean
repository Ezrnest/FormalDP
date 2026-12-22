import FormalDP.Papers.FederatedVanTrees.Sites.SiteRisk

/-!
# Consequences of attaining the federated matrix lower bound

The variational relaxation is attained by a measurable allocation.
This does not assert attainability by a private protocol. If a protocol
comes within ε of the dual bound, its information matrix and the sum of
the local spectral deficits obey an explicit inequality. At equality
the protocol allocation must obey III.6.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace SiteSample

variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : SiteSample Θ X n)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ
local notation "Trial" => Matrix (Fin p) (Fin d) ℝ
local notation "Target" => Matrix (Fin d) (Fin p) ℝ
variable [Fintype ι] (h : F.HasFiniteInformation) (π : CompactPrior Θ)
    (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law) (hρ : ∀ i, 0 ≤ ρ i)

def deficit (ρ : ι → ℝ) (Y : Trial) (B : Alloc) (θ : E p) :=
  ∑ i, (F.supportTerm ρ Y θ i - Matrix.trace (B θ i * F.testMatrix Y θ i))

include h hi hρ

theorem deficit_nonneg (Y : Trial) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    ∀ᵐ θ ∂π.law, 0 ≤ F.deficit ρ Y B θ := by
  let D := F.problem h π hi hρ
  have ha := (F.extend_allocation h π hi hρ hb).1
  filter_upwards [π.ae_interior] with θ hθ
  apply Finset.sum_nonneg
  intro i _
  have hx := D.trace_le_supportTerm ha Y θ i
  rw [Set.indicator_of_mem hθ, F.problem_testMatrix h π hi hρ _ hθ,
    F.problem_supportTerm h π hi hρ _ hθ] at hx
  exact sub_nonneg.mpr hx

theorem deficit_integrable (Y : Trial) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    Integrable (F.deficit ρ Y B) π.law := by
  let D := F.problem h π hi hρ
  have ha := (F.extend_allocation h π hi hρ hb).1
  refine ((D.support_integrable Y).sub (D.quadratic_total ha Y).1).congr ?_
  filter_upwards [π.ae_interior] with θ hθ
  simp only [Pi.sub_apply, deficit, Finset.sum_sub_distrib, Set.indicator_of_mem hθ]
  simp only [D, F.problem_testMatrix h π hi hρ _ hθ, F.problem_supportTerm h π hi hρ _ hθ]

variable {V : Type*} [MeasurableSpace V] [MeasurableSpace.CountablyGenerated V] [DecidableEq ι]
    (K : Kernel (∀ i, Dataset (X i) (n i)) V) [IsMarkovKernel K] (hK : IsPrivateTranscript K ρ)

include hK

/-- A finite upper bound within ε of any nonnegative dual certificate
controls both terms in the gap, including an approximate dual solution. -/
theorem allocation_stability (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) (Y : Trial) (ε : ℝ)
    (hval : 0 ≤ F.dual π ρ (rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)) Y + ε)
    (he : (∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
      ∂(Measure.pi (F.law θ)).bind K ∂π.law) ≤
      ENNReal.ofReal (F.dual π ρ (rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)) Y + ε)) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let B := F.allocation K h π
    let M := F.total π B
    0 ≤ traceQuadratic M (Y - M⁻¹ * Lᵀ) ∧
    0 ≤ (∫ θ, F.deficit ρ Y B θ ∂π.law) ∧
    traceQuadratic M (Y - M⁻¹ * Lᵀ) + (∫ θ, F.deficit ρ Y B θ ∂π.law) ≤ ε := by
  intro L B M
  have hb := F.allocation_feasible K h π hi hρ hK
  have hv := (ENNReal.ofReal_le_ofReal_iff hval).mp
    ((F.allocation_risk K h π hi hρ hK ψ hψ f hf).trans he)
  refine ⟨traceQuadratic_nonneg (F.total_posDef h π hi hρ hb).posSemidef _,
    integral_nonneg_of_ae (F.deficit_nonneg h π hi hρ Y hb),?_⟩
  rw [← show F.loss π L B - F.dual π ρ L Y =
      traceQuadratic M (Y - M⁻¹ * Lᵀ) + (∫ θ, F.deficit ρ Y B θ ∂π.law)
      from F.duality_gap h π hi hρ L hb Y]
  exact sub_le_iff_le_add'.mpr hv

/-- A functional estimator attaining B.2 must have an optimal
allocation for the averaged Jacobian, even with a singular target. -/
theorem functional_optimal_of_attained (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f)
    (he : let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
          (∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
            ∂(Measure.pi (F.law θ)).bind K ∂π.law) =
            ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ENNReal.ofReal (F.loss π L B)) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ∀ B, IsAllocationOn Θ F.info n ρ B →
      F.loss π L (F.allocation K h π) ≤ F.loss π L B := by
  intro L B hb
  have hn : 0 ≤ F.loss π L B := by
    simpa only [loss, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((F.total_posDef h π hi hρ hb).inv.posSemidef.mul_mul_conjTranspose_same L).trace_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  exact (F.allocation_risk K h π hi hρ hK ψ hψ f hf).trans (he.trans_le (iInf₂_le _ hb))

variable (f : V → E p) (hf : Measurable f)
    (he : (∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (F.law θ)).bind K ∂π.law) =
      ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B))

include hf he

/-- Attainment of III.4 forces optimality of the actual protocol allocation. -/
theorem optimal_of_attained :
    ∀ B, IsAllocationOn Θ F.info n ρ B →
      Matrix.trace (F.total π (F.allocation K h π))⁻¹ ≤ Matrix.trace (F.total π B)⁻¹ := by
  intro B hb
  have hp := F.total_posDef h π hi hρ hb
  have hv : ENNReal.ofReal (Matrix.trace (F.total π (F.allocation K h π))⁻¹) ≤
      extendedInverseLoss 1 (F.total π B) :=
    (F.allocation_identity K h π hi hρ hK f hf).trans (he.trans_le (iInf₂_le _ hb))
  rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hp] at hv
  apply (ENNReal.ofReal_le_ofReal_iff hp.inv.posSemidef.trace_nonneg).mp
  simpa only [finiteInverseLoss, Matrix.one_mul, Matrix.mul_one] using hv

/-- Attainment entails spectral maximization and full budget saturation
up to the rank at almost every parameter for each client. -/
theorem water_filling_of_attained :
    ∀ᵐ θ ∂π.law, ∀ i,
      let B := F.allocation K h π
      let Y := (F.total π B)⁻¹
      let C := CFC.sqrt (F.info θ i) * (Y ^ 2) * CFC.sqrt (F.info θ i)
      let t := (Real.exp (2 * ρ i) - 1) * (n i : ℝ)
      IsGreatest ((fun U => Matrix.trace (U * C)) '' spectralAllocations 1 t)
        (Matrix.trace (B θ i * C)) ∧
      Matrix.trace (B θ i) = min t (F.info θ i).rank ∧
      Matrix.trace (B θ i * C) = F.supportTerm ρ Y θ i :=
  F.matrix_water_filling h π hi hρ (F.allocation_feasible K h π hi hρ hK)
    (F.optimal_of_attained h π hi hρ K hK f hf he)

/-- With a supplied transcript score, every minimizing allocation has
the same matrix as the prior plus the actual average transcript Fisher. -/
theorem fisher_of_attained {t : E p → V → E p}
    (ht : ∀ᵐ θ ∂π.law, F.HasProjection K θ (t θ)) {A : Alloc}
    (ha : IsAllocationOn Θ F.info n ρ A)
    (ho : ∀ B, IsAllocationOn Θ F.info n ρ B →
      Matrix.trace (F.total π A)⁻¹ ≤ Matrix.trace (F.total π B)⁻¹) :
    F.total π A = π.information + ∫ θ, F.transcriptInformation K θ (t θ) ∂π.law :=
  (F.optimal_total_eq h π hi hρ ha (F.allocation_feasible K h π hi hρ hK) ho
    (F.optimal_of_attained h π hi hρ K hK f hf he)).trans
      (F.allocation_total K h π hi (u := t) ht hρ hK)

end SiteSample
end FormalDP
end
