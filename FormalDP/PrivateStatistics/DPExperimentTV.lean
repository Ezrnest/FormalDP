import FormalDP.PrivateStatistics.DPExperimentReduction
import FormalDP.Probability.TotalVariation

/-!
# Total-variation interface for finite-alphabet DP reductions

The count-channel reduction is already event-wise approximate DP.  This file
records the corresponding output-law TV bound, which is the form used by the
finite mixed-product arguments.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {X Y : Type*} [Fintype X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace Y] {n : ℕ}

/-- A count-adjacent pair of output laws from a private count channel has the
same finite affine TV modulus as the original record-level mechanism. -/
theorem Mechanism.countChannel_probabilityTV_le
    (M : Mechanism X Y n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) (c c' : DatasetCountProfile X n)
    (hcc : CountAdjacent c c') :
    probabilityTV (M.countChannel c) (M.countChannel c') ≤
      ENNReal.ofReal (Real.exp ε - 1 + δ) := by
  have hc : 1 ≤ approxDPFactor ε := approxDPFactor_ge_one hε
  have hc_top : approxDPFactor ε ≠ ∞ := by
    simp [approxDPFactor]
  have hd_top : approxDPDefect δ ≠ ∞ := by
    simp [approxDPDefect]
  have hPQ : ∀ A : Set Y, MeasurableSet A →
      M.countChannel c A ≤ approxDPFactor ε * M.countChannel c' A +
        approxDPDefect δ := by
    intro A hA
    exact M.countChannel_isApproxDP hε hδ hM c c' hcc A hA
  have hQP : ∀ A : Set Y, MeasurableSet A →
      M.countChannel c' A ≤ approxDPFactor ε * M.countChannel c A +
        approxDPDefect δ := by
    intro A hA
    exact M.countChannel_isApproxDP hε hδ hM c' c hcc.symm A hA
  have htv := probabilityTV_le_of_event_affine
    (M.countChannel c) (M.countChannel c') (approxDPFactor ε)
    (approxDPDefect δ) hc hc_top hd_top hPQ hQP
  simpa [approxDPFactor, approxDPDefect,
    ENNReal.toReal_ofReal (Real.exp_pos ε).le,
    ENNReal.toReal_ofReal hδ] using htv

end FormalDP
