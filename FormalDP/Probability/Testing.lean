import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Randomized tests and their trade-off function

Tests take values in [0,1]. ENNReal represents their nonnegative expectations;
the pointwise upper bound excludes infinite test values and probability laws
ensure finite expectations. Type-II error is exactly one minus the expectation.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

structure RandomizedTest (Y : Type*) [MeasurableSpace Y] where
  toFun : Y → ℝ≥0∞
  measurable : Measurable toFun
  le_one : ∀ y, toFun y ≤ 1

namespace RandomizedTest
variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Rejection probability under a specified law. -/
def rejection (φ : RandomizedTest Y) (P : Measure Y) : ℝ≥0∞ := ∫⁻ y, φ.toFun y ∂P

/-- Acceptance probability under the alternative. -/
def typeII (φ : RandomizedTest Y) (Q : Measure Y) : ℝ≥0∞ := 1 - φ.rejection Q

def const (a : ℝ≥0∞) (ha : a ≤ 1) : RandomizedTest Y := ⟨fun _ => a, measurable_const, fun _ => ha⟩

theorem rejection_le_one (φ : RandomizedTest Y) (P : Measure Y) [IsProbabilityMeasure P] :
    φ.rejection P ≤ 1 := by
  calc
    _ ≤ ∫⁻ _ : Y, (1 : ℝ≥0∞) ∂P := lintegral_mono φ.le_one
    _ = 1 := by simp

theorem rejection_const (P : Measure Y) [IsProbabilityMeasure P] (a : ℝ≥0∞) (ha : a ≤ 1) :
    (const a ha : RandomizedTest Y).rejection P = a := by simp [rejection, const]

/-- Pull a test back through a measurable deterministic output map. -/
def comap (φ : RandomizedTest Z) (f : Y → Z) (hf : Measurable f) : RandomizedTest Y :=
  ⟨φ.toFun ∘ f, φ.measurable.comp hf, fun y => φ.le_one (f y)⟩

theorem rejection_comap (φ : RandomizedTest Z) (f : Y → Z) (hf : Measurable f) (P : Measure Y) :
    (φ.comap f hf).rejection P = φ.rejection (P.map f) := by
  exact (lintegral_map φ.measurable hf).symm

/-- Average a downstream test over a Markov postprocessing kernel. -/
def kernelComap (φ : RandomizedTest Z) (K : Kernel Y Z) [IsMarkovKernel K] : RandomizedTest Y where
  toFun y := φ.rejection (K y)
  measurable := φ.measurable.lintegral_kernel
  le_one y := φ.rejection_le_one (K y)

theorem rejection_kernelComap (φ : RandomizedTest Z) (K : Kernel Y Z) [IsMarkovKernel K]
    (P : Measure Y) : (φ.kernelComap K).rejection P = φ.rejection (P.bind K) := by
  exact (Measure.lintegral_bind K.aemeasurable φ.measurable.aemeasurable).symm

/-- Ordinary measurable events are deterministic randomized tests. -/
def indicator (A : Set Y) (hA : MeasurableSet A) : RandomizedTest Y where
  toFun := A.indicator (fun _ => 1)
  measurable := measurable_const.indicator hA
  le_one y := by
    by_cases hy : y ∈ A <;> simp [hy]

theorem rejection_indicator (P : Measure Y) (A : Set Y) (hA : MeasurableSet A) :
    (indicator A hA).rejection P = P A := by
  exact lintegral_indicator_one hA

end RandomizedTest

/-- Optimal type-II error among all measurable randomized tests with type-I
error at most a. On probability laws and a∈[0,1] this is the usual trade-off. -/
def testTradeoff {Y : Type*} [MeasurableSpace Y] (P Q : Measure Y) (a : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ φ : {φ : RandomizedTest Y // φ.rejection P ≤ a}, φ.val.typeII Q

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

theorem le_testTradeoff_iff (P Q : Measure Y) (a b : ℝ≥0∞) :
    b ≤ testTradeoff P Q a ↔ ∀ φ : RandomizedTest Y, φ.rejection P ≤ a → b ≤ φ.typeII Q := by
  simp only [testTradeoff, le_iInf_iff, Subtype.forall]

theorem testTradeoff_le (P Q : Measure Y) (a : ℝ≥0∞)
    (φ : RandomizedTest Y) (hφ : φ.rejection P ≤ a) : testTradeoff P Q a ≤ φ.typeII Q :=
  iInf_le_of_le ⟨φ,hφ⟩ le_rfl

theorem testTradeoff_antitone (P Q : Measure Y) : Antitone (testTradeoff P Q) := by
  intro a b hab
  apply (le_testTradeoff_iff P Q a _).mpr
  intro φ hφ
  exact testTradeoff_le P Q b φ (hφ.trans hab)

theorem testTradeoff_le_one_sub (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a : ℝ≥0∞) (ha : a ≤ 1) : testTradeoff P Q a ≤ 1 - a := by
  have hh := testTradeoff_le P Q a (RandomizedTest.const a ha)
    (by simp [RandomizedTest.rejection_const])
  simpa [RandomizedTest.typeII, RandomizedTest.rejection_const] using hh

theorem testTradeoff_self (P : Measure Y) [IsProbabilityMeasure P]
    (a : ℝ≥0∞) (ha : a ≤ 1) : testTradeoff P P a = 1 - a := by
  apply le_antisymm (testTradeoff_le_one_sub P P a ha)
  apply (le_testTradeoff_iff P P a _).mpr
  intro φ hφ
  exact tsub_le_tsub_left hφ 1

theorem testTradeoff_one (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    testTradeoff P Q 1 = 0 := by
  exact le_antisymm (by simpa using testTradeoff_le_one_sub P Q 1 le_rfl) bot_le

/-- Deterministic data processing makes the testing problem no easier. -/
theorem testTradeoff_map (P Q : Measure Y) (f : Y → Z) (hf : Measurable f) (a : ℝ≥0∞) :
    testTradeoff P Q a ≤ testTradeoff (P.map f) (Q.map f) a := by
  apply (le_testTradeoff_iff _ _ a _).mpr
  intro φ hφ
  have h := testTradeoff_le P Q a (φ.comap f hf) (by rwa [RandomizedTest.rejection_comap])
  simpa only [RandomizedTest.typeII, RandomizedTest.rejection_comap] using h

/-- Randomized data processing also makes the testing problem no easier. -/
theorem testTradeoff_kernel (P Q : Measure Y) (K : Kernel Y Z) [IsMarkovKernel K]
    (a : ℝ≥0∞) : testTradeoff P Q a ≤ testTradeoff (P.bind K) (Q.bind K) a := by
  apply (le_testTradeoff_iff _ _ a _).mpr
  intro φ hφ
  have h := testTradeoff_le P Q a (φ.kernelComap K) (by rwa [RandomizedTest.rejection_kernelComap])
  simpa only [RandomizedTest.typeII, RandomizedTest.rejection_kernelComap] using h

/-- With absolute continuity, a test of zero type-I error has no power. -/
theorem testTradeoff_zero_of_absolutelyContinuous (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    testTradeoff P Q 0 = 1 := by
  apply le_antisymm (by simpa using testTradeoff_le_one_sub P Q 0 bot_le)
  apply (le_testTradeoff_iff P Q 0 1).mpr
  intro φ hφ
  have hp : φ.rejection P = 0 := le_antisymm hφ bot_le
  have hae := (lintegral_eq_zero_iff φ.measurable).mp hp
  have hq : φ.rejection Q = 0 := (lintegral_eq_zero_iff φ.measurable).mpr (hQP.ae_eq hae)
  simp [RandomizedTest.typeII, hq]

/-- Independent common side information cannot improve a testing problem. -/
theorem testTradeoff_prod_right (P Q : Measure Y) (R : Measure Z) [IsProbabilityMeasure R]
    (a : ℝ≥0∞) : testTradeoff P Q a ≤ testTradeoff (P.prod R) (Q.prod R) a := by
  apply (le_testTradeoff_iff _ _ a _).mpr
  intro φ hφ
  let ψ : RandomizedTest Y := {
    toFun := fun y => ∫⁻ z, φ.toFun (y,z) ∂R
    measurable := (show Measurable (Function.uncurry (fun y z => φ.toFun (y,z))) from
      φ.measurable).lintegral_prod_right
    le_one := fun y => by
      calc
        _ ≤ ∫⁻ _ : Z, (1 : ℝ≥0∞) ∂R := lintegral_mono (fun z => φ.le_one (y,z))
        _ = 1 := by simp }
  have he (A : Measure Y) : ψ.rejection A = φ.rejection (A.prod R) :=
    (lintegral_prod φ.toFun φ.measurable.aemeasurable).symm
  have hh := testTradeoff_le P Q a ψ (by rwa [he])
  simpa only [RandomizedTest.typeII, he] using hh

end FormalDP
end
