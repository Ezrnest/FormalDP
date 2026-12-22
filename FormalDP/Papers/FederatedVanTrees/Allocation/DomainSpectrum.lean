import FormalDP.Papers.FederatedVanTrees.Allocation.DomainDual

/-!
# Spectral allocations on the parameter domain

Optimality is preserved by extension from the full-measure core.
The conditions are stated in terms of the raw information field and
allow singular matrices, zero budgets and repeated eigenvalues.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace AllocationDomain
variable {p d : ℕ} {Θ ι : Type*} [MeasurableSpace Θ] (F : AllocationDomain Θ ι p)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => Θ → ι → Matrix (Fin p) (Fin p) ℝ
local notation "Trial" => Matrix (Fin p) (Fin d) ℝ
local notation "Target" => Matrix (Fin d) (Fin p) ℝ
variable [Fintype ι]

theorem extend_allocation {B : Alloc} (hb : B ∈ F.feasible) :
    let D := F.data
    F.core.indicator B ∈ D.feasible ∧
      D.total (F.core.indicator B) = F.total B := by
  intro D
  refine ⟨D.feasible_of_domain F.included F.measurable F.agrees hb, ?_⟩
  unfold total
  rw [← F.fisher]
  exact D.total_domain_eq F.agrees F.full fun _ h => Set.indicator_of_mem h B

/-- An on-domain optimizer extends to an optimizer, and conversely.
This holds for every real loss depending on the total information. -/
theorem extend_optimal_iff {B : Alloc} (hb : B ∈ F.feasible)
    (ℓ : Mat → ℝ) :
    let D := F.data
    (∀ A ∈ F.feasible, ℓ (F.total B) ≤ ℓ (F.total A)) ↔
      (∀ A ∈ D.feasible, ℓ (D.total (F.core.indicator B)) ≤ ℓ (D.total A)) := by
  intro D
  rw [(F.extend_allocation hb).2]
  have he := F.totals
  constructor
  · intro hm A ha
    obtain ⟨A',ha',he'⟩ := he ▸ (show D.total A ∈ D.total '' D.feasible from ⟨A,ha,rfl⟩)
    rw [← he']
    exact hm A' ha'
  · intro hm A ha
    obtain ⟨A',ha',he'⟩ := he.symm ▸
      (show F.total A ∈ F.total '' F.feasible from ⟨A,ha,rfl⟩)
    rw [← he']
    exact hm A' ha'

theorem total_posDef {B : Alloc} (hb : B ∈ F.feasible) :
    (F.total B).PosDef := by
  obtain ⟨ha, he⟩ := F.extend_allocation hb
  rw [← he]
  exact F.data.total_posDef F.positive ha

/-- The optimality condition is necessary and sufficient on the raw
model and uses one full-measure set for all clients. -/
theorem optimal_iff (L : Target) {B : Alloc} (hb : B ∈ F.feasible) :
    (∀ A ∈ F.feasible, F.loss L B ≤ F.loss L A) ↔
      let Y := (F.total B)⁻¹ * Lᵀ
      ∀ᵐ θ ∂F.data.prior, ∀ i, Matrix.trace (B θ i * F.testMatrix Y θ i) = F.supportTerm Y θ i := by
  let D := F.data
  obtain ⟨ha, he⟩ := F.extend_allocation hb
  refine (F.extend_optimal_iff hb (fun J => Matrix.trace (L * J⁻¹ * Lᵀ))).trans ?_
  refine (D.optimal_iff F.positive L ha).trans ?_
  dsimp only
  rw [he]
  apply Filter.eventually_congr
  filter_upwards [F.full] with θ hθ
  apply forall_congr'
  intro i
  rw [Set.indicator_of_mem hθ, F.problem_testMatrix _ hθ,
    F.problem_supportTerm _ hθ]

/-- A tie-aware necessary and sufficient condition, simultaneously for
all sites. At the threshold the individual diagonal weights may differ.
Complementary slackness still accounts for their total mass. -/
theorem optimal_spectral_iff (L : Target) {B : Alloc} (hb : B ∈ F.feasible) :
    (∀ A ∈ F.feasible, F.loss L B ≤ F.loss L A) ↔
      let Y := (F.total B)⁻¹ * Lᵀ
      ∀ᵐ θ ∂F.data.prior, ∀ i,
        let hC := F.testMatrix_psd Y θ i
        let t := F.data.budget i
        let c := spectralPrice hC.isHermitian.eigenvalues₀ t
        c * (t - (B θ i).trace) = 0 ∧
          ∀ j, (c < hC.isHermitian.eigenvalues₀ j → spectralMass (B θ i) hC j = 1) ∧
            (hC.isHermitian.eigenvalues₀ j < c → spectralMass (B θ i) hC j = 0) := by
  refine (F.optimal_iff L hb).trans ?_
  let Y := (F.total B)⁻¹ * Lᵀ
  apply Filter.eventually_congr
  filter_upwards [F.full] with θ hθ
  apply forall_congr'
  intro i
  obtain ⟨ha,hu,_,hb'⟩ := (hb i).2 θ (F.included hθ)
  exact (fractionalKyFan_optimal (F.data.budget_nonneg i)
    (F.testMatrix_psd Y θ i) ha hu hb').2

/-- Every optimizer preserves a leading eigenspace and kills every
direction strictly below the threshold. Ties need not select a basis. -/
theorem optimal_eigenspaces (L : Target) {B : Alloc} (hb : B ∈ F.feasible)
    (ho : ∀ A ∈ F.feasible, F.loss L B ≤ F.loss L A) :
    let Y := (F.total B)⁻¹ * Lᵀ
    ∀ᵐ θ ∂F.data.prior, ∀ i,
      let C := F.testMatrix Y θ i
      let t := F.data.budget i
      let c := spectralPrice (F.testMatrix_psd Y θ i).isHermitian.eigenvalues₀ t
      Commute (B θ i) C ∧
        ∀ (μ : ℝ) (v : Fin p → ℝ), C *ᵥ v = μ • v →
          (c < μ → B θ i *ᵥ v = v) ∧ (μ < c → B θ i *ᵥ v = 0) := by
  intro Y
  filter_upwards [(F.optimal_iff L hb).mp ho, F.full] with θ he hθ i
  obtain ⟨ha,hu,_,hb'⟩ := (hb i).2 θ (F.included hθ)
  have ht := F.data.budget_nonneg i
  have hc := F.testMatrix_psd Y θ i
  exact ⟨fractionalKyFan_commute ht hc ⟨ha,hu,hb'⟩ (he i),
    fun _ _ hv => fractionalKyFan_eigenspaces ht hc ⟨ha,hu,hb'⟩ (he i) hv⟩

/-- III.6 on the parameter set. The maximum is valid even
against competitors without the range constraint. The optimizing
allocation itself satisfies the range constraint by feasibility. -/
theorem matrix_water_filling {B : Alloc} (hb : B ∈ F.feasible)
    (ho : ∀ A ∈ F.feasible,
      Matrix.trace (F.total B)⁻¹ ≤ Matrix.trace (F.total A)⁻¹) :
    ∀ᵐ θ ∂F.data.prior, ∀ i,
      let Y := (F.total B)⁻¹
      let C := CFC.sqrt (F.info θ i) * (Y ^ 2) * CFC.sqrt (F.info θ i)
      let t := F.data.budget i
      IsGreatest ((fun U => Matrix.trace (U * C)) '' spectralAllocations 1 t)
        (Matrix.trace (B θ i * C)) ∧
      Matrix.trace (B θ i) = min t (F.info θ i).rank ∧
      Matrix.trace (B θ i * C) = F.supportTerm Y θ i := by
  let D := F.data
  obtain ⟨ha, he⟩ := F.extend_allocation hb
  have hm := (F.extend_optimal_iff hb (fun J => Matrix.trace J⁻¹)).mp ho
  have hf := D.matrix_water_filling F.positive ha hm
  let Y := (F.total B)⁻¹
  have hy : Y.PosDef := (F.total_posDef hb).inv
  filter_upwards [hf, F.full] with θ hf' hθ i
  have hs := (hf' i).2
  dsimp only at hs ⊢
  rw [Set.indicator_of_mem hθ, he, F.agrees _ hθ,
    F.problem_supportTerm _ hθ] at hs
  refine ⟨?_, hs⟩
  obtain ⟨h₁,h₂,_,h₃⟩ := (hb i).2 θ (F.included hθ)
  refine ⟨⟨B θ i, ⟨h₁,h₂,h₃⟩, rfl⟩, ?_⟩
  rintro _ ⟨U,hu,rfl⟩
  have hC : CFC.sqrt (F.info θ i) * (Y ^ 2) * CFC.sqrt (F.info θ i) = F.testMatrix Y θ i := by
    rw [testMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial, hy.isHermitian.eq, pow_two]
  rw [hs.2, hC]
  exact (fractionalKyFan_optimal (D.budget_nonneg i) (F.testMatrix_psd Y θ i)
    hu.1 hu.2.1 hu.2.2).1

/-- The gap certificate only evaluates matrices on the parameter domain. -/
theorem duality_gap (L : Target) {B : Alloc} (hb : B ∈ F.feasible) (X : Trial) :
    F.loss L B - F.dual L X =
      traceQuadratic (F.total B) (X - (F.total B)⁻¹ * Lᵀ) +
        ∫ θ, ∑ i, (F.supportTerm X θ i -
          Matrix.trace (B θ i * F.testMatrix X θ i)) ∂F.data.prior := by
  obtain ⟨ha, he⟩ := F.extend_allocation hb
  have hg := F.data.duality_gap F.positive L ha X
  rw [AllocationData.loss, he, F.dual_eq] at hg
  refine hg.trans (congrArg (_ + ·) (integral_congr_ae ?_))
  filter_upwards [F.full] with θ hθ
  apply Finset.sum_congr rfl
  intro i _
  rw [Set.indicator_of_mem hθ, F.problem_testMatrix _ hθ, F.problem_supportTerm _ hθ]

theorem dual_maximizer_iff (L : Target) {B : Alloc} (hb : B ∈ F.feasible)
    (ho : ∀ A ∈ F.feasible, F.loss L B ≤ F.loss L A) (X : Trial) :
    (∀ Y, F.dual L Y ≤ F.dual L X) ↔ X = (F.total B)⁻¹ * Lᵀ := by
  obtain ⟨ha, he⟩ := F.extend_allocation hb
  have hm := (F.extend_optimal_iff hb (fun J => Matrix.trace (L * J⁻¹ * Lᵀ))).mp ho
  rw [← F.dual_eq, ← he]
  exact F.data.dual_maximizer_iff F.positive L ha hm X

theorem optimal_inverse_target (L : Target) {B A : Alloc} (hb : B ∈ F.feasible) (ha : A ∈ F.feasible)
    (ho : ∀ C ∈ F.feasible, F.loss L B ≤ F.loss L C)
    (ho' : ∀ C ∈ F.feasible, F.loss L A ≤ F.loss L C) :
    (F.total B)⁻¹ * Lᵀ = (F.total A)⁻¹ * Lᵀ :=
  (F.dual_maximizer_iff L ha ho' _).mp ((F.dual_maximizer_iff L hb ho _).mpr rfl)

theorem optimal_total_eq {B A : Alloc} (hb : B ∈ F.feasible) (ha : A ∈ F.feasible)
    (ho : ∀ C ∈ F.feasible, Matrix.trace (F.total B)⁻¹ ≤ Matrix.trace (F.total C)⁻¹)
    (ho' : ∀ C ∈ F.feasible, Matrix.trace (F.total A)⁻¹ ≤ Matrix.trace (F.total C)⁻¹) :
    F.total B = F.total A := by
  obtain ⟨hb', he⟩ := F.extend_allocation hb
  obtain ⟨ha', he'⟩ := F.extend_allocation ha
  have hm := (F.extend_optimal_iff hb (fun J => Matrix.trace J⁻¹)).mp ho
  have hm' := (F.extend_optimal_iff ha (fun J => Matrix.trace J⁻¹)).mp ho'
  rw [← he, ← he']
  exact F.data.optimal_total_eq F.positive hb' ha' hm hm'

end AllocationDomain
end FormalDP
end
