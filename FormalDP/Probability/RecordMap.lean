import FormalDP.Probability.IID
import FormalDP.Probability.Kernels

/-!
# Recordwise maps of iid samples

Mapping each observation before running a mechanism gives exactly the
output law of that mechanism under the pushforward sampling law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

/-- A common record map can merge distinct values but cannot create new differences. -/
theorem AtMostOneChange.mapRecords {X Y : Type*} {n : ℕ} {S T : Dataset Y n}
    (h : AtMostOneChange S T) (f : Y → X) :
    AtMostOneChange (fun i => f (S i)) (fun i => f (T i)) :=
  fun i j hi hj => h i j (fun e => hi (congrArg f e)) (fun e => hj (congrArg f e))

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {n : ℕ}

/-- Apply one fixed observation map to every record before running the mechanism. -/
def Mechanism.mapRecords (M : Mechanism X Z n) (f : Y → X) (hf : Measurable f) : Mechanism Y Z n where
  kernel := M.kernel.comap (fun S i => f (S i)) (by fun_prop)
  markov := inferInstance

/-- The actual iid dataset distribution commutes with recordwise pushforward. -/
theorem iidLaw_mapRecords (P : Measure Y) [IsProbabilityMeasure P] (f : Y → X) (hf : Measurable f) (n : ℕ) :
    (iidLaw P n).map (fun S i => f (S i)) = iidLaw (P.map f) n := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact Measure.pi_map_pi (fun _ => hf.aemeasurable)

/-- Exact output law for the embedded experiment, before taking any risk. -/
theorem Mechanism.mapRecords_iidLaw (M : Mechanism X Z n) (P : Measure Y) [IsProbabilityMeasure P]
    (f : Y → X) (hf : Measurable f) :
    (M.mapRecords f hf).kernel ∘ₘ iidLaw P n = M.kernel ∘ₘ iidLaw (P.map f) n := by
  rw [← iidLaw_mapRecords P f hf n]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (M.kernel.measurable_coe hB) (by fun_prop)]
  rfl

end FormalDP
end
