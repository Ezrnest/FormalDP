import FormalDP.PrivateStatistics.DPExperimentReduction

/-!
# PrivateStatistics / DP count readouts

The count-channel reduction is useful only if a statistic is allowed to read
the released count-channel output.  This file records that interface
explicitly: measurable postprocessing commutes with count factorization and
with the iid count experiment, while the induced count readout inherits the
same event-wise DP inequalities on count-adjacent inputs.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [Fintype X] [MeasurableSingletonClass X] {n : ℕ}

/-! ### Readout of the parameter-independent count channel -/

/-- The count channel after a fixed measurable output readout. -/
def Mechanism.countReadoutChannel (M : Mechanism X Y n) (f : Y → Z)
    (_hf : Measurable f) : Kernel (DatasetCountProfile X n) Z :=
  M.countChannel.map f

instance Mechanism.countReadoutChannel_isMarkov (M : Mechanism X Y n)
    (f : Y → Z) (hf : Measurable f) :
    IsMarkovKernel (M.countReadoutChannel f hf) := by
  exact Kernel.IsMarkovKernel.map _ hf

theorem Mechanism.countReadoutChannel_apply (M : Mechanism X Y n) (f : Y → Z)
    (hf : Measurable f) (c : DatasetCountProfile X n) :
    M.countReadoutChannel f hf c = (M.countChannel c).map f := by
  exact Kernel.map_apply M.countChannel hf c

/-- Count factorization remains exact after applying a measurable readout. -/
theorem Mechanism.countReadoutChannel_factor (M : Mechanism X Y n) (f : Y → Z)
    (hf : Measurable f) (S : Dataset X n) :
    M.countReadoutChannel f hf (datasetCountProfile S) =
      (M.symmetrize.kernel S).map f := by
  rw [Mechanism.countReadoutChannel_apply, M.countChannel_factor]

/-- The readout channel inherits the event-wise DP inequality on every
attainable pair of neighboring count profiles. -/
theorem Mechanism.countReadoutChannel_isApproxDP
    (M : Mechanism X Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ) :
    ∀ c c', CountAdjacent c c' → ∀ A : Set Z, MeasurableSet A →
      M.countReadoutChannel f hf c A ≤
        approxDPFactor ε * M.countReadoutChannel f hf c' A +
          approxDPDefect δ := by
  intro c c' hcc A hA
  rw [Mechanism.countReadoutChannel_apply, Mechanism.countReadoutChannel_apply,
    Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact M.countChannel_isApproxDP hε hδ hM c c' hcc (f ⁻¹' A) (hf hA)

/-- The readout count experiment has exactly the same iid output law as the
original mechanism followed by that readout.  This is the bridge used by
risk calculations for count-based estimators. -/
theorem Mechanism.countReadoutChannel_iidLaw (M : Mechanism X Y n) (f : Y → Z)
    (hf : Measurable f) (P : Measure X) [IsProbabilityMeasure P] :
    M.countReadoutChannel f hf ∘ₘ iidCountLaw P n =
      (M.postprocess f hf).kernel ∘ₘ iidLaw P n := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  have hleft :
      (∫⁻ c, M.countReadoutChannel f hf c A ∂iidCountLaw P n) =
        (∫⁻ c, M.countChannel c (f ⁻¹' A) ∂iidCountLaw P n) := by
    apply lintegral_congr
    intro c
    rw [Mechanism.countReadoutChannel_apply, Measure.map_apply hf hA]
  rw [hleft]
  rw [← Measure.bind_apply (hf hA) (Kernel.aemeasurable _)]
  rw [M.countChannel_iidLaw P]
  rw [Measure.bind_apply (hf hA) M.kernel.aemeasurable]
  apply lintegral_congr
  intro S
  rw [Mechanism.postprocess_event M f hf S hA]

end FormalDP
