import FormalDP.Papers.FederatedVanTrees.Records.RecordSample
import FormalDP.Papers.FederatedVanTrees.Allocation.DomainSpectrum

/-!
# Exact allocation and duality on heterogeneous record spaces

The auxiliary experiment supplies a measurable extension on the
ambient Euclidean space. Feasibility, optimality and the spectrum
are stated with the actual raw matrices of the specified records.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace RecordSample

variable {p d : ℕ} {ι : Type*} {n : ι → ℕ} {D : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] {Θ : Set (E p)} {ρ : ι → ℝ}
    (F : RecordSample Θ D)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ
variable (h : F.HasFiniteInformation) (π : CompactPrior Θ)
local notation "Trial" => Matrix (Fin p) (Fin d) ℝ
local notation "Target" => Matrix (Fin d) (Fin p) ℝ

def testMatrix (Y : Trial) (θ : E p) (i : ι) :=
  CFC.sqrt (F.info θ i) * (Y * Yᵀ) * CFC.sqrt (F.info θ i)

theorem testMatrix_psd (Y : Trial) (θ : E p) (i : ι) :
    (F.testMatrix Y θ i).PosSemidef :=
  AllocationDomain.allocationTest_posSemidef (F.info θ i) Y

def supportTerm (ρ : ι → ℝ) (Y : Trial) (θ : E p) (i : ι) :=
  fractionalKyFan ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.testMatrix_psd Y θ i)

variable [Fintype ι]

def dual (ρ : ι → ℝ) (L : Target) (Y : Trial) :=
  traceReward L π.information Y - ∫ θ, ∑ i, F.supportTerm ρ Y θ i ∂π.law

def loss (L : Target) (B : Alloc) := Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ)

variable [∀ i j, StandardBorelSpace (D i j)]
variable (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
    (hρ : ∀ i, 0 ≤ ρ i)

def problem : AllocationData (E p) ι p :=
  let c := F.code (π.nonempty.mono interior_subset)
  (F.encode c).problem ((F.encode_finite c).mpr h) π (F.encode_integrable c π hi) hρ

omit [Fintype ι] in
include h hi hρ in
theorem problem_information {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    (F.problem h π hi hρ).J θ i = F.info θ i := by
  let c := F.code (π.nonempty.mono interior_subset)
  rw [← F.encode_info c (interior_subset hθ)]
  exact (F.encode c).problem_information ((F.encode_finite c).mpr h) π
    (F.encode_integrable c π hi) hρ hθ i

/-- The prior puts full mass on the interior, where the certificate
uses exactly the supplied raw site information. -/
def design : AllocationDomain (E p) ι p where
  data := F.problem h π hi hρ
  domain := Θ
  core := interior Θ
  included := interior_subset
  measurable := isOpen_interior.measurableSet
  full := π.ae_interior
  info := F.info
  agrees := fun _ hx => F.problem_information h π hi hρ hx
  priorInformation := π.information
  fisher := π.fisher
  positive := c1Prior_fisher_posDef π.density π.smooth π.energy

include h hi hρ

theorem support_integrable (Y : Trial) :
    Integrable (fun θ => ∑ i, F.supportTerm ρ Y θ i) π.law :=
  (F.design h π hi hρ).support_integrable Y

/-- The rank-capped dual objective of B.2 in the original coordinates. -/
theorem dual_rank_cap (L : Target) (Y : Trial) :
    F.dual π ρ L Y =
      traceReward L π.information Y - ∫ θ, ∑ i,
        fractionalKyFan (min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂π.law :=
  (F.design h π hi hρ).dual_rank_cap L Y

theorem dual_concave (L : Target) : ConcaveOn ℝ Set.univ (F.dual π ρ L) :=
  (F.design h π hi hρ).dual_concave L

/-- A single allocation realizes both the minimum and the attained
maximum value for every fixed rectangular target. -/
theorem saddle (L : Target) :
    ∃ B, IsAllocationOn Θ F.info n ρ B ∧
      (∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π L B ≤ F.loss π L A) ∧
      IsGreatest (Set.range (F.dual π ρ L)) (F.loss π L B) :=
  (F.design h π hi hρ).saddle L

/-- The real infimum in III.5, with a rectangular target allowed. -/
theorem exact_dual (L : Target) :
    (⨅ B : {A // IsAllocationOn Θ F.info n ρ A}, F.loss π L B) =
      ⨆ Y : Trial, F.dual π ρ L Y :=
  (F.design h π hi hρ).exact_dual L

/-- B.2 in the extended-real convention of the risk statement. -/
theorem functional_dual (L : Target) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))) =
      ENNReal.ofReal (⨆ Y : Trial, F.dual π ρ L Y) :=
  (F.design h π hi hρ).functional_dual L

/-- III.5 including both extrema, concavity and equality with the
extended primal of III.4. No information is required off the domain. -/
theorem exact_matrix_dual :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) =
      ENNReal.ofReal (⨆ Y : Mat, F.dual π ρ 1 Y) ∧
    ConcaveOn ℝ Set.univ (F.dual π ρ (1 : Mat)) ∧
    ∃ B, IsAllocationOn Θ F.info n ρ B ∧
      (∀ A, IsAllocationOn Θ F.info n ρ A →
        Matrix.trace (F.total π B)⁻¹ ≤ Matrix.trace (F.total π A)⁻¹) ∧
      IsGreatest (Set.range (F.dual π ρ (1 : Mat))) (Matrix.trace (F.total π B)⁻¹) :=
  (F.design h π hi hρ).exact_matrix_dual

/-- The rank-capped dual of B.2 with both sides on the original domain. -/
theorem functional_dual_capped (L : Target) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))) =
      ENNReal.ofReal (⨆ Y : Trial, traceReward L π.information Y - ∫ θ, ∑ i,
        fractionalKyFan (min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂π.law) :=
  (F.design h π hi hρ).functional_dual_capped L

theorem unique_dual_maximizer (L : Target) : ∃! X, ∀ Y, F.dual π ρ L Y ≤ F.dual π ρ L X :=
  (F.design h π hi hρ).unique_dual_maximizer L

theorem total_posDef {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    (F.total π B).PosDef :=
  (F.design h π hi hρ).total_posDef hb

/-- The optimality condition is necessary and sufficient on the raw
model and uses one full-measure set for all clients. -/
theorem optimal_iff (L : Target) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    (∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π L B ≤ F.loss π L A) ↔
      let Y := (F.total π B)⁻¹ * Lᵀ
      ∀ᵐ θ ∂π.law, ∀ i, Matrix.trace (B θ i * F.testMatrix Y θ i) = F.supportTerm ρ Y θ i :=
  (F.design h π hi hρ).optimal_iff L hb

/-- A tie-aware necessary and sufficient condition, simultaneously for
all sites. At the threshold the individual diagonal weights may differ.
Complementary slackness still accounts for their total mass. -/
theorem optimal_spectral_iff (L : Target) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    (∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π L B ≤ F.loss π L A) ↔
      let Y := (F.total π B)⁻¹ * Lᵀ
      ∀ᵐ θ ∂π.law, ∀ i,
        let hC := F.testMatrix_psd Y θ i
        let t := (Real.exp (2 * ρ i) - 1) * (n i : ℝ)
        let c := spectralPrice hC.isHermitian.eigenvalues₀ t
        c * (t - (B θ i).trace) = 0 ∧
          ∀ j, (c < hC.isHermitian.eigenvalues₀ j → spectralMass (B θ i) hC j = 1) ∧
            (hC.isHermitian.eigenvalues₀ j < c → spectralMass (B θ i) hC j = 0) :=
  (F.design h π hi hρ).optimal_spectral_iff L hb

/-- Every optimizer preserves a leading eigenspace and kills every
direction strictly below the threshold. Ties need not select a basis. -/
theorem optimal_eigenspaces (L : Target) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B)
    (ho : ∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π L B ≤ F.loss π L A) :
    let Y := (F.total π B)⁻¹ * Lᵀ
    ∀ᵐ θ ∂π.law, ∀ i,
      let C := F.testMatrix Y θ i
      let t := (Real.exp (2 * ρ i) - 1) * (n i : ℝ)
      let c := spectralPrice (F.testMatrix_psd Y θ i).isHermitian.eigenvalues₀ t
      Commute (B θ i) C ∧
        ∀ (μ : ℝ) (v : Fin p → ℝ), C *ᵥ v = μ • v →
          (c < μ → B θ i *ᵥ v = v) ∧ (μ < c → B θ i *ᵥ v = 0) :=
  (F.design h π hi hρ).optimal_eigenspaces L hb ho

/-- III.6 on the compact parameter set. The maximum is valid even
against competitors without the range constraint. The optimizing
allocation itself satisfies the range constraint by feasibility. -/
theorem matrix_water_filling {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B)
    (ho : ∀ A, IsAllocationOn Θ F.info n ρ A →
      Matrix.trace (F.total π B)⁻¹ ≤ Matrix.trace (F.total π A)⁻¹) :
    ∀ᵐ θ ∂π.law, ∀ i,
      let Y := (F.total π B)⁻¹
      let C := CFC.sqrt (F.info θ i) * (Y ^ 2) * CFC.sqrt (F.info θ i)
      let t := (Real.exp (2 * ρ i) - 1) * (n i : ℝ)
      IsGreatest ((fun U => Matrix.trace (U * C)) '' spectralAllocations 1 t)
        (Matrix.trace (B θ i * C)) ∧
      Matrix.trace (B θ i) = min t (F.info θ i).rank ∧
      Matrix.trace (B θ i * C) = F.supportTerm ρ Y θ i :=
  (F.design h π hi hρ).matrix_water_filling hb ho

theorem duality_gap (L : Target) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) (X : Trial) :
    F.loss π L B - F.dual π ρ L X =
      traceQuadratic (F.total π B) (X - (F.total π B)⁻¹ * Lᵀ) +
        ∫ θ, ∑ i, (F.supportTerm ρ X θ i -
          Matrix.trace (B θ i * F.testMatrix X θ i)) ∂π.law :=
  (F.design h π hi hρ).duality_gap L hb X

/-- The real-valued formula in (III.5) with the identity target
expanded and all constraints on the given domain. -/
theorem matrix_value :
    (⨅ B : {A // IsAllocationOn Θ F.info n ρ A}, Matrix.trace (F.total π B)⁻¹) =
      ⨆ X : Mat, 2 * Matrix.trace X - Matrix.trace (Xᵀ * π.information * X) -
        ∫ θ, ∑ i, F.supportTerm ρ X θ i ∂π.law := by
  simpa only [loss, dual, traceReward, traceQuadratic, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one] using F.exact_dual h π hi hρ (1 : Mat)

/-- Any minimizing allocation gives the same dual maximizer. In
particular, the matrix used in III.6 is fixed even at spectral ties. -/
theorem matrix_maximizer_iff {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B)
    (ho : ∀ A, IsAllocationOn Θ F.info n ρ A →
      Matrix.trace (F.total π B)⁻¹ ≤ Matrix.trace (F.total π A)⁻¹) (X : Mat) :
    (∀ Y, F.dual π ρ (1 : Mat) Y ≤ F.dual π ρ (1 : Mat) X) ↔ X = (F.total π B)⁻¹ := by
  have hh : ∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π (1 : Mat) B ≤ F.loss π (1 : Mat) A := by
    simpa only [loss, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using ho
  have hu := (F.design h π hi hρ).dual_maximizer_iff (1 : Mat) hb hh X
  rw [Matrix.transpose_one, Matrix.mul_one] at hu
  exact hu

end RecordSample
end FormalDP
end
