import FormalDP.Probability.TestingDivergence
import FormalDP.Probability.Kernels
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian differential privacy

The reference curve is the exact testing trade-off between N(0,1) and N(μ,1),
as in manuscript `def:gdp`. No Rényi inclusion or composition is assumed here.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace FormalDP

/-- The Gaussian testing reference curve, including both significance endpoints. -/
def gaussianTradeoff (μ : ℝ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  testTradeoff (gaussianReal 0 1) (gaussianReal μ 1) a

theorem gaussianTradeoff_antitone (μ : ℝ) : Antitone (gaussianTradeoff μ) :=
  testTradeoff_antitone _ _

theorem gaussianTradeoff_le_one_sub (μ : ℝ) (a : ℝ≥0∞) (ha : a ≤ 1) :
    gaussianTradeoff μ a ≤ 1 - a := testTradeoff_le_one_sub _ _ a ha

theorem gaussianTradeoff_zero (a : ℝ≥0∞) (ha : a ≤ 1) : gaussianTradeoff 0 a = 1 - a :=
  testTradeoff_self _ a ha

theorem gaussianTradeoff_at_zero (μ : ℝ) : gaussianTradeoff μ 0 = 1 :=
  testTradeoff_zero_of_absolutelyContinuous _ _
    ((gaussianReal_absolutelyContinuous μ (by norm_num : (1 : ℝ≥0) ≠ 0)).trans
      (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)))

theorem gaussianTradeoff_one (μ : ℝ) : gaussianTradeoff μ 1 = 0 := testTradeoff_one _ _

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ}

/-- The exact GDP testing inequality. It makes sense on any measurable output
space; the manuscript uses its restriction to standard Borel outputs. All
ordered adjacent pairs and all significance levels in [0,1] are included. -/
def IsGDP (M : Mechanism X Z n) (μ : ℝ) : Prop :=
  ∀ S T, Adjacent S T → ∀ a : ℝ≥0∞, a ≤ 1 →
    gaussianTradeoff μ a ≤ testTradeoff (M.kernel S) (M.kernel T) a

/-- GDP expressed directly through every measurable randomized test. -/
theorem isGDP_iff_tests (M : Mechanism X Z n) (μ : ℝ) :
    IsGDP M μ ↔ ∀ S T, Adjacent S T → ∀ a : ℝ≥0∞, a ≤ 1 →
      ∀ φ : RandomizedTest Z, φ.rejection (M.kernel S) ≤ a →
        gaussianTradeoff μ a ≤ φ.typeII (M.kernel T) := by
  simp only [IsGDP, le_testTradeoff_iff]

/-- It suffices to check each test at its actual type-I error. -/
theorem isGDP_iff_test_errors (M : Mechanism X Z n) (μ : ℝ) :
    IsGDP M μ ↔ ∀ S T, Adjacent S T → ∀ φ : RandomizedTest Z,
      gaussianTradeoff μ (φ.rejection (M.kernel S)) ≤ φ.typeII (M.kernel T) := by
  constructor
  · intro h S T hST φ
    exact (isGDP_iff_tests M μ).mp h S T hST _ (φ.rejection_le_one _) φ le_rfl
  · intro h
    apply (isGDP_iff_tests M μ).mpr
    intro S T hST a _ φ hφ
    exact ((gaussianTradeoff_antitone μ) hφ).trans (h S T hST φ)

theorem IsGDP.postprocess (M : Mechanism X Z n) {μ : ℝ} (h : IsGDP M μ)
    (f : Z → Y) (hf : Measurable f) : IsGDP (M.postprocess f hf) μ := by
  intro S T hST a ha
  rw [Mechanism.postprocess_apply, Mechanism.postprocess_apply]
  exact (h S T hST a ha).trans (testTradeoff_map _ _ f hf a)

theorem IsGDP.postprocessKernel (M : Mechanism X Z n) {μ : ℝ} (h : IsGDP M μ)
    (K : Kernel Z Y) [IsMarkovKernel K] : IsGDP (M.postprocessKernel K) μ := by
  intro S T hST a ha
  change gaussianTradeoff μ a ≤ testTradeoff ((K ∘ₖ M.kernel) S) ((K ∘ₖ M.kernel) T) a
  rw [Kernel.comp_apply, Kernel.comp_apply]
  exact (h S T hST a ha).trans (testTradeoff_kernel _ _ K a)

/-- Data-independent output laws satisfy GDP for every reference parameter. -/
theorem isGDP_of_kernel_eq (M : Mechanism X Z n) (μ : ℝ)
    (heq : ∀ S T, Adjacent S T → M.kernel S = M.kernel T) : IsGDP M μ := by
  intro S T hST a ha
  rw [heq S T hST, testTradeoff_self _ a ha]
  exact gaussianTradeoff_le_one_sub μ a ha

theorem isGDP_constant (z : Z) (μ : ℝ) :
    IsGDP (Mechanism.deterministic (fun _ : Dataset X n => z) measurable_const) μ := by
  apply isGDP_of_kernel_eq
  intro S T _
  rw [Mechanism.deterministic_apply, Mechanism.deterministic_apply]

theorem isGDP_zero_sample (M : Mechanism X Z 0) (μ : ℝ) : IsGDP M μ := by
  intro S T hST
  exact (not_adjacent_zero S T hST).elim

/-- Exact replacement adjacency and at-most-one replacement give the same
GDP condition: identical datasets satisfy the testing bound automatically. -/
theorem isGDP_iff_atMostOneChange (M : Mechanism X Z n) (μ : ℝ) :
    IsGDP M μ ↔ ∀ S T, AtMostOneChange S T → ∀ a : ℝ≥0∞, a ≤ 1 →
      gaussianTradeoff μ a ≤ testTradeoff (M.kernel S) (M.kernel T) a := by
  apply adjacent_forall_iff_atMostOneChange
  intro S a ha
  rw [testTradeoff_self _ a ha]
  exact gaussianTradeoff_le_one_sub μ a ha

/-- Zero GDP is exactly equality of adjacent output laws, including all
measurable events rather than only a chosen family of tests. -/
theorem isGDP_zero_iff_kernel_eq (M : Mechanism X Z n) :
    IsGDP M 0 ↔ ∀ S T, Adjacent S T → M.kernel S = M.kernel T := by
  constructor
  · intro h S T hST
    have htest := (isGDP_iff_test_errors M 0).mp h
    apply Measure.ext
    intro A hA
    let φ := RandomizedTest.indicator A hA
    have hPQ := htest S T hST φ
    have hQP := htest T S hST.symm φ
    rw [gaussianTradeoff_zero _ (φ.rejection_le_one _)] at hPQ hQP
    have h₁ := (ENNReal.sub_le_sub_iff_left (φ.rejection_le_one (M.kernel T))
      ENNReal.one_ne_top).mp hPQ
    have h₂ := (ENNReal.sub_le_sub_iff_left (φ.rejection_le_one (M.kernel S))
      ENNReal.one_ne_top).mp hQP
    simpa only [φ, RandomizedTest.rejection_indicator] using le_antisymm h₂ h₁
  · exact isGDP_of_kernel_eq M 0

/-- Finite Gaussian testing privacy forces domination of adjacent output laws. -/
theorem IsGDP.absolutelyContinuous (M : Mechanism X Z n) {μ : ℝ} (h : IsGDP M μ)
    (S T : Dataset X n) (hST : Adjacent S T) : M.kernel S ≪ M.kernel T := by
  apply (testTradeoff_zero_eq_one_iff (M.kernel T) (M.kernel S)).mp
  apply le_antisymm (by simpa using testTradeoff_le_one_sub (M.kernel T) (M.kernel S) 0 bot_le)
  simpa only [gaussianTradeoff_at_zero] using h T S hST.symm 0 bot_le

theorem IsGDP.mutuallyAbsolutelyContinuous (M : Mechanism X Z n) {μ : ℝ} (h : IsGDP M μ)
    (S T : Dataset X n) (hST : Adjacent S T) :
    M.kernel S ≪ M.kernel T ∧ M.kernel T ≪ M.kernel S :=
  ⟨h.absolutelyContinuous M S T hST, h.absolutelyContinuous M T S hST.symm⟩

/-- Every adjacent pair has testing advantage bounded by the Gaussian reference. -/
theorem IsGDP.testingAdvantage_le (M : Mechanism X Z n) {μ : ℝ} (h : IsGDP M μ)
    (S T : Dataset X n) (hST : Adjacent S T) (t : ℝ≥0∞) :
    testingAdvantage (M.kernel T) (M.kernel S) t ≤
      testingAdvantage (gaussianReal 0 1) (gaussianReal μ 1) t :=
  testingAdvantage_le_of_tradeoff_le _ _ _ _ (h T S hST.symm) t

/-- GDP controls the positive-part likelihood ratio at every finite threshold.
The orientation matches the Rényi moment of M(S) relative to M(T). -/
theorem IsGDP.lintegral_rnDeriv_sub_le (M : Mechanism X Z n) {μ : ℝ} (h : IsGDP M μ)
    (S T : Dataset X n) (hST : Adjacent S T) (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    (∫⁻ z, (M.kernel S).rnDeriv (M.kernel T) z - t ∂M.kernel T) ≤
      ∫⁻ x, (gaussianReal μ 1).rnDeriv (gaussianReal 0 1) x - t ∂gaussianReal 0 1 := by
  apply lintegral_rnDeriv_sub_le_of_tradeoff_le _ _ _ _ (h.absolutelyContinuous M S T hST)
    ((gaussianReal_absolutelyContinuous μ (by norm_num : (1 : ℝ≥0) ≠ 0)).trans
      (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)))
    (h T S hST.symm) t ht

end FormalDP
end
