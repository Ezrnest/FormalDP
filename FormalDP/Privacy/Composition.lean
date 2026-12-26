import FormalDP.Privacy.AdaptiveRecords
import FormalDP.Privacy.RenyiComposition
import FormalDP.Privacy.KernelZCDP

/-!
# Adaptive releases for ordered relations and replacement privacy

The conditional bounds refer to the first input's actual history law.
All release spaces can be arbitrary measurable spaces.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

section Relations
variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
    {K : Kernel X Z} [IsMarkovKernel K] {R : X → X → Prop} {ρ σ : ℝ}

/-- Release both stages. No reverse pair or reflexivity of the relation is required. -/
theorem IsZCDPKernel.adaptive_ae (h : IsZCDPKernel K R ρ)
    (A : Kernel (X × Z) Y) [IsMarkovKernel A]
    (hA : ∀ x y, R x y → ∀ a : RenyiOrder, ∀ᵐ z ∂K x,
      renyiDivergence a (A (x,z)) (A (y,z)) ≤ ((a : ℝ) * σ : ℝ)) :
    IsZCDPKernel (K ⊗ₖ A) R (ρ + σ) := by
  intro x y hxy a
  rw [adaptiveKernel_apply, adaptiveKernel_apply, mul_add]
  exact renyiDivergence_adaptive_ae_le a _ _ _ _ _ _ (h x y hxy a) (hA x y hxy a)

/-- Uniform control for every history implies the conditional bound. -/
theorem IsZCDPKernel.adaptive (h : IsZCDPKernel K R ρ)
    (A : Kernel (X × Z) Y) [IsMarkovKernel A]
    (hA : ∀ z, IsZCDPKernel (A.comap (fun x => (x,z)) (by fun_prop)) R σ) :
    IsZCDPKernel (K ⊗ₖ A) R (ρ + σ) :=
  h.adaptive_ae A fun x y hxy a => Filter.Eventually.of_forall fun z => hA z x y hxy a

end Relations

section TwoStages
/-! Two-stage adaptive composition in `lem:gauss-composition`.
The second stage depends on both the original dataset and the first-stage output. -/
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- The second release only needs its ordered-pair bound at almost every
history under the first input. The exceptional set may depend on both
datasets and the order. Both releases are retained. -/
theorem isZCDP_adaptiveMechanism_ae {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y) [IsMarkovKernel A]
    (ρ σ : ℝ) (hM : IsZCDP M ρ)
    (hA : ∀ S T, Adjacent S T → ∀ a : RenyiOrder, ∀ᵐ z ∂M.kernel S,
      renyiDivergence a (A (S,z)) (A (T,z)) ≤ ((a : ℝ) * σ : ℝ)) :
    IsZCDP (adaptiveMechanism M A) (ρ + σ) :=
  (isZCDPKernel_iff M).mpr hM |>.adaptive_ae (σ := σ) A hA

/-- Two-stage composition for arbitrary measurable release spaces. -/
theorem isZCDP_adaptiveMechanism {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y) [IsMarkovKernel A]
    (ρ σ : ℝ) (hM : IsZCDP M ρ)
    (hA : ∀ z, IsZCDP (mechanismAtHistory A z) σ) :
    IsZCDP (adaptiveMechanism M A) (ρ + σ) :=
  isZCDP_adaptiveMechanism_ae M A ρ σ hM fun S T hST a =>
    Filter.Eventually.of_forall fun z => hA z S T hST a

end TwoStages

section Finite
/-! Arbitrary finite adaptive composition in `lem:gauss-composition`, with heterogeneous
output spaces and conditional privacy on realized prefixes. -/
variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)]

/-- Zero releases use zero privacy budget. -/
theorem runAdaptive_zero_isZCDP (A : AdaptiveStages (X := X) (n := n) Z 0)
    [hmarkov : ∀ j, IsMarkovKernel (A j)] : IsZCDP (runAdaptive Z 0 A) 0 := by
  intro S T hST a
  change renyiDivergence a (Measure.dirac PUnit.unit) (Measure.dirac PUnit.unit) ≤ _
  simp [renyiDivergence_self]

/-- Each privacy bound is needed only on realized prefixes, separately for each
stage, ordered adjacent pair and Rényi order. The costs are deterministic. -/
theorem runAdaptive_isZCDP_ae
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k) [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ρ : Fin k → ℝ)
    (hA : ∀ j S T, Adjacent S T → ∀ a : RenyiOrder,
      ∀ᵐ z ∂(runAdaptivePrefix Z A j).kernel S,
        renyiDivergence a (A j (S,z)) (A j (T,z)) ≤ ((a : ℝ) * ρ j : ℝ)) :
    IsZCDP (runAdaptive Z k A) (∑ j, ρ j) := by
  induction k with
  | zero => simpa using runAdaptive_zero_isZCDP Z A
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hp := ih (fun j => A j.castSucc) (hmarkov := fun j => hmarkov j.castSucc)
      (fun j => ρ j.castSucc) (fun j => hA j.castSucc)
    exact isZCDP_adaptiveMechanism_ae _ (A (Fin.last k)) _ _ hp (hA (Fin.last k))

/-- Finite adaptive composition with exactly the sum of the per-stage budgets. -/
theorem runAdaptive_isZCDP
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k) [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ρ : Fin k → ℝ)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val, IsZCDP (mechanismAtHistory (A j) h) (ρ j)) :
    IsZCDP (runAdaptive Z k A) (∑ j, ρ j) :=
  runAdaptive_isZCDP_ae Z k A ρ fun j S T hST a =>
    Filter.Eventually.of_forall fun z => hA j z S T hST a

/-- A final measurable readout of the transcript preserves the total budget. -/
theorem runAdaptive_postprocess_isZCDP
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k) [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ρ : Fin k → ℝ)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val, IsZCDP (mechanismAtHistory (A j) h) (ρ j))
    {Y : Type*} [MeasurableSpace Y] (f : AdaptiveHistory Z k → Y) (hf : Measurable f) :
    IsZCDP ((runAdaptive Z k A).postprocess f hf) (∑ j, ρ j) :=
  (runAdaptive_isZCDP Z k A ρ hA).postprocess _ f hf

end Finite

section Selection
variable {X Z Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace ι] {n m : ℕ}

theorem IsZCDP.restrictRecords (M : Mechanism X Y m) {ρ : ℝ}
    (hM : IsZCDP M ρ) (hρ : 0 ≤ ρ) (e : Fin m ↪ Fin n) :
    IsZCDP (M.restrictRecords e) ρ := by
  intro S T hST a
  exact (isZCDP_iff_atMostOneChange M ρ hρ).mp hM _ _
    (adjacent_restrictRecords hST e) a

/-- Adaptive selection spends the sum of the two budgets, uniformly over every
possible first-stage output. Both releases are retained in this transcript. -/
theorem selectedMechanism_isZCDP [Countable ι] [MeasurableSingletonClass ι]
    (M₀ : Mechanism X Z n) (M : ι → Mechanism X Y n)
    (j : Z → ι) (hj : Measurable j) {ρ₀ ρ₁ : ℝ}
    (h₀ : IsZCDP M₀ ρ₀) (h₁ : ∀ i, IsZCDP (M i) ρ₁) :
    IsZCDP (adaptiveMechanism M₀ (selectedMechanismKernel M j hj)) (ρ₀ + ρ₁) := by
  apply isZCDP_adaptiveMechanism _ _ _ _ h₀
  intro z S T hST a
  rw [selectedMechanismKernel_atHistory]
  exact h₁ (j z) S T hST a

end Selection
end FormalDP
end
