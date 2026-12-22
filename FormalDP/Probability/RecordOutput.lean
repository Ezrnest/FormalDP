import FormalDP.Probability.Kernels
import FormalDP.Probability.IID
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Fixed-record output laws and their actual joint experiment

Averaging the remaining iid records recovers both the output marginal and the
record/output joint law. No privacy or output countability is required.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- The release law with a distinguished record and a background dataset. -/
def fixedRecordKernel (M : Mechanism X Y n) (i : Fin n) : Kernel (X × Dataset X n) Y :=
  M.kernel.comap (fun z => Function.update z.2 i z.1) (measurable_fixedRecord i)

instance fixedRecordKernel_isMarkov (M : Mechanism X Y n) (i : Fin n) :
    IsMarkovKernel (fixedRecordKernel M i) := inferInstanceAs
      (IsMarkovKernel (M.kernel.comap _ _))

/-- A genuine measurable output kernel after averaging the background law. -/
def fixedRecordOutput (M : Mechanism X Y n) (i : Fin n) (π : Measure (Dataset X n)) : Kernel X Y :=
  averagedKernel (fixedRecordKernel M i) π

instance fixedRecordOutput_isMarkov (M : Mechanism X Y n) (i : Fin n)
    (π : Measure (Dataset X n)) [IsProbabilityMeasure π] :
    IsMarkovKernel (fixedRecordOutput M i π) := inferInstanceAs
      (IsMarkovKernel (averagedKernel (fixedRecordKernel M i) π))

/-- The fixed-record family mixed over the original marginal reconstructs the
original mechanism output under iid data. No output countability assumption is needed. -/
theorem fixedRecordOutput_mixture (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] (i : Fin n) :
    fixedRecordOutput M i (iidLaw P n) ∘ₘ P = M.kernel ∘ₘ iidLaw P n := by
  change averagedKernel (fixedRecordKernel M i) (iidLaw P n) ∘ₘ P = _
  rw [averagedKernel_comp]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.bind_apply hB M.kernel.aemeasurable]
  exact lintegral_iidLaw_refresh P i (fun S => M.kernel S B) (M.kernel.measurable_coe hB)

end FormalDP
end

section

/-! The joint law of a record and the actual release, used in `lem:cond-score-operator`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- Observing a record together with the release is a measurable projection. -/
theorem measurable_record_output (i : Fin n) :
    Measurable (fun z : Dataset X n × Y => (z.1 i, z.2)) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd

/-- The fixed-record kernel disintegrates the actual record/output joint law.
This identity does not require privacy or countable generation of the output space. -/
theorem fixedRecordOutput_joint (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] (i : Fin n) :
    (iidLaw P n ⊗ₘ M.kernel).map (fun z => (z.1 i, z.2)) =
      P ⊗ₘ fixedRecordOutput M i (iidLaw P n) := by
  ext B hB
  let g : Dataset X n → ENNReal := fun S => M.kernel S ((fun y => (S i, y)) ⁻¹' B)
  have hg : Measurable g := M.kernel.measurable_kernel_prodMk_left
    ((measurable_record_output i) hB)
  calc
    _ = ∫⁻ S, g S ∂iidLaw P n := by
      rw [Measure.map_apply (measurable_record_output i) hB,
        Measure.compProd_apply ((measurable_record_output i) hB)]
      rfl
    _ = ∫⁻ z, g (Function.update z.2 i z.1) ∂(P.prod (iidLaw P n)) :=
      (lintegral_iidLaw_refresh P i g hg).symm
    _ = ∫⁻ x, ∫⁻ S, g (Function.update S i x) ∂iidLaw P n ∂P :=
      lintegral_prod _ (hg.comp (measurable_fixedRecord i)).aemeasurable
    _ = _ := by
      rw [Measure.compProd_apply hB]
      apply lintegral_congr
      intro x
      rw [fixedRecordOutput, averagedKernel_apply,
        Measure.bind_apply (measurable_prodMk_left hB) (Kernel.aemeasurable _)]
      apply lintegral_congr
      intro S
      simp only [g, Function.update_self]
      rfl

/-- Nonnegative joint expectations can be evaluated through the fixed-record family. -/
theorem lintegral_fixedRecordOutput_joint (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] (i : Fin n) (f : X × Y → ENNReal) (hf : Measurable f) :
    (∫⁻ z, f (z.1 i, z.2) ∂(iidLaw P n ⊗ₘ M.kernel)) =
      ∫⁻ z, f z ∂(P ⊗ₘ fixedRecordOutput M i (iidLaw P n)) := by
  calc
    _ = ∫⁻ z, f z ∂((iidLaw P n ⊗ₘ M.kernel).map (fun z => (z.1 i, z.2))) :=
      (lintegral_map hf (measurable_record_output i)).symm
    _ = _ := by rw [fixedRecordOutput_joint]

/-- The record/output projection preserves the actual joint probability law. -/
theorem fixedRecordOutput_joint_measurePreserving (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] (i : Fin n) :
    MeasurePreserving (fun z : Dataset X n × Y => (z.1 i, z.2))
      (iidLaw P n ⊗ₘ M.kernel) (P ⊗ₘ fixedRecordOutput M i (iidLaw P n)) :=
  ⟨measurable_record_output i, fixedRecordOutput_joint M P i⟩

/-- Integrability of scalar score/test pairings is unchanged by the joint-law identification. -/
theorem integrable_fixedRecordOutput_joint_iff (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] (i : Fin n) (f : X × Y → ℝ)
    (hf : AEStronglyMeasurable f (P ⊗ₘ fixedRecordOutput M i (iidLaw P n))) :
    Integrable (fun z : Dataset X n × Y => f (z.1 i, z.2)) (iidLaw P n ⊗ₘ M.kernel) ↔
      Integrable f (P ⊗ₘ fixedRecordOutput M i (iidLaw P n)) :=
  (fixedRecordOutput_joint_measurePreserving M P i).integrable_comp hf

/-- Scalar expectations used in the conditional-score operator pairing are identical. -/
theorem integral_fixedRecordOutput_joint (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] (i : Fin n) (f : X × Y → ℝ)
    (hf : AEStronglyMeasurable f (P ⊗ₘ fixedRecordOutput M i (iidLaw P n))) :
    (∫ z, f (z.1 i, z.2) ∂(iidLaw P n ⊗ₘ M.kernel)) =
      ∫ z, f z ∂(P ⊗ₘ fixedRecordOutput M i (iidLaw P n)) := by
  have hm : AEStronglyMeasurable f
      ((iidLaw P n ⊗ₘ M.kernel).map (fun z => (z.1 i, z.2))) := by
    rwa [fixedRecordOutput_joint]
  have he := integral_map (measurable_record_output i).aemeasurable hm
  rw [fixedRecordOutput_joint] at he
  exact he.symm
end FormalDP
end

end
