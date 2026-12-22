import FormalDP.Statistics.DensityModels.TotalVariation

/-!
# Statistics / DensityModels / MixedKernelTV

Event-wise comparison of two mixed experiments.  The pointwise affine
assumption is deliberately explicit: it is the additional one-coordinate
input needed before a record-level contraction can be iterated.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Combine a TV change of the mixing law with an affine event comparison of
two kernels.  In particular, no unconditional comparison of mixed product
experiments is asserted. -/
theorem probabilityTV_bind_event_le_of_kernel_event_le
    (P Q : Measure X) (K L : Kernel X Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsMarkovKernel K] [IsMarkovKernel L]
    (c d : ℝ≥0∞)
    (hKL : ∀ x (A : Set Y), MeasurableSet A → K x A ≤ c * L x A + d)
    (A : Set Y) (hA : MeasurableSet A) :
    (P.bind K) A ≤ c * (Q.bind L) A + probabilityTV P Q + d := by
  have hmix : (Q.bind K) A ≤ c * (Q.bind L) A + d := by
    rw [Measure.bind_apply hA K.aemeasurable,
      Measure.bind_apply hA L.aemeasurable]
    calc
      (∫⁻ x, K x A ∂Q) ≤ ∫⁻ x, c * L x A + d ∂Q :=
        lintegral_mono fun x => hKL x A hA
      _ = c * (∫⁻ x, L x A ∂Q) + d := by
        rw [lintegral_add_left ((L.measurable_coe hA).const_mul c) (fun _ => d),
          lintegral_const_mul c (L.measurable_coe hA), lintegral_const]
        simp
  calc
    (P.bind K) A ≤ (Q.bind K) A + probabilityTV P Q :=
      probabilityTV_bind_event_le_add P Q K A hA
    _ ≤ (c * (Q.bind L) A + d) + probabilityTV P Q :=
      add_le_add_left hmix _
    _ = c * (Q.bind L) A + probabilityTV P Q + d := by ac_rfl

/-- The additive one-coordinate specialization of mixed-kernel event
comparison. -/
theorem probabilityTV_bind_event_le_add_of_kernel_event_le
    (P Q : Measure X) (K L : Kernel X Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsMarkovKernel K] [IsMarkovKernel L]
    (d : ℝ≥0∞)
    (hKL : ∀ x (A : Set Y), MeasurableSet A → K x A ≤ L x A + d)
    (A : Set Y) (hA : MeasurableSet A) :
    (P.bind K) A ≤ (Q.bind L) A + probabilityTV P Q + d := by
  simpa using probabilityTV_bind_event_le_of_kernel_event_le P Q K L 1 d
    (by intro x B hB; simpa using hKL x B hB) A hA

/-- If two Markov kernels are uniformly close in probability TV, then changing
both the mixing law and the kernel costs the sum of the two TV errors. -/
theorem probabilityTV_bind_le_add_of_kernel_probabilityTV_le
    (P Q : Measure X) (K L : Kernel X Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsMarkovKernel K] [IsMarkovKernel L]
    (d : ℝ≥0∞) (hd : d ≠ ∞)
    (hKL : ∀ x, probabilityTV (K x) (L x) ≤ d) :
    probabilityTV (P.bind K) (Q.bind L) ≤ probabilityTV P Q + d := by
  have htv : probabilityTV P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one P Q)
  have hsum : probabilityTV P Q + d ≠ ∞ := ENNReal.add_ne_top.mpr ⟨htv, hd⟩
  apply iSup_le
  intro A
  apply iSup_le
  intro hA
  rw [← ENNReal.ofReal_toReal hsum]
  apply ENNReal.ofReal_le_ofReal
  have hforward : (P.bind K) A ≤ (Q.bind L) A + probabilityTV P Q + d :=
    probabilityTV_bind_event_le_add_of_kernel_event_le P Q K L d
      (fun x B hB => by
        calc
          K x B ≤ L x B + probabilityTV (K x) (L x) :=
            probabilityTV_event_oneSided_le (K x) (L x) B hB
          _ ≤ L x B + d := add_le_add_right (hKL x) _)
      A hA
  have hKLrev : ∀ x, probabilityTV (L x) (K x) ≤ d := by
    intro x
    rw [probabilityTV_symm]
    exact hKL x
  have hbackward : (Q.bind L) A ≤ (P.bind K) A + probabilityTV P Q + d := by
    have h := probabilityTV_bind_event_le_add_of_kernel_event_le Q P L K d
      (fun x B hB => by
        calc
          L x B ≤ K x B + probabilityTV (L x) (K x) :=
            probabilityTV_event_oneSided_le (L x) (K x) B hB
          _ ≤ K x B + d := add_le_add_right (hKLrev x) _)
      A hA
    simpa only [probabilityTV_symm] using h
  have hforward_top : (Q.bind L) A + probabilityTV P Q + d ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htv⟩, hd⟩
  have hbackward_top : (P.bind K) A + probabilityTV P Q + d ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htv⟩, hd⟩
  have hforward_real := ENNReal.toReal_mono hforward_top hforward
  have hbackward_real := ENNReal.toReal_mono hbackward_top hbackward
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htv⟩) hd,
    ENNReal.toReal_add (measure_ne_top _ _) htv] at hforward_real
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htv⟩) hd,
    ENNReal.toReal_add (measure_ne_top _ _) htv] at hbackward_real
  rw [ENNReal.toReal_add htv hd]
  change |((P.bind K) A).toReal - ((Q.bind L) A).toReal| ≤
    (probabilityTV P Q).toReal + d.toReal
  rw [abs_le]
  constructor <;> linarith

end FormalDP
