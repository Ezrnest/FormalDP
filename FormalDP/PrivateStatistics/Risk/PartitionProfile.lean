import FormalDP.PrivateStatistics.ProfileRisk
import FormalDP.Statistics.Experiments.FinitePartition

/-!
# PrivateStatistics / Risk / PartitionProfile

Risk transfer for one fixed finite observation.  The partition and its
finite-dimensional readout are kept fixed while the underlying laws vary.
All asymptotic input is exposed as an explicit probability-TV hypothesis; this
file does not construct a refining sequence or a projective-limit experiment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP

variable {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
  [PseudoMetricSpace E] [MeasurableSpace Z]

/-! The finite partition `f` and its readout `q` are part of the risk object.
Measurability is required by the transfer theorem below, while the risk itself
remains a plain expression in the pushed-forward laws. -/
def fixedPartitionProfileRisk {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : Measure X) {k : ℕ} (f : X → Option (Fin k))
    (q : Option (Fin k) → E)
    (loss : Z → ℝ≥0∞) : ℝ≥0∞ :=
  profileRisk K ((P.map f).map q) loss

/-- The risk sequence associated with a fixed finite partition and a possibly
varying profile kernel.  Kernel variation is kept visible in the definition,
since the finite partition itself does not provide a continuity theorem for
the noise law. -/
def fixedPartitionProfileRiskSequence {κ : ℝ} (K : ℕ → ProfileKernel κ E Z)
    (P : ℕ → Measure X) {k : ℕ} (f : X → Option (Fin k))
    (q : Option (Fin k) → E) (loss : Z → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  profileRisk (K n) (((P n).map f).map q) loss

/-! The privacy profile itself may change with the sequence index.  This is
the form needed when a finite-stage approximation is run at a varying DP
budget; no continuity in the profile parameter is inferred from the
definition. -/

def fixedPartitionProfileRiskVaryingSequence {κ : ℕ → ℝ}
    (K : ∀ n, ProfileKernel (κ n) E Z)
    (P : ℕ → Measure X) {k : ℕ} (f : X → Option (Fin k))
    (q : Option (Fin k) → E) (loss : Z → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  profileRisk (K n) (((P n).map f).map q) loss

/-- A fixed finite partition transports input-TV convergence to convergence of
the corresponding bounded profile risks.  The measurable push-forward maps
make the contraction explicit, so the statement also covers singular or
degenerate partition coordinates. -/
theorem fixedPartitionProfileRisk_toReal_tendsto_of_partitionTV
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : ℕ → Measure X) (P_lim : Measure X)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    {k : ℕ} (f : X → Option (Fin k)) (hf : Measurable f)
    (q : Option (Fin k) → E) (hq : Measurable q)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (hTV : Tendsto
      (fun n => probabilityTV (P n) P_lim)
      atTop (𝓝 0)) :
    Tendsto
      (fun n => (fixedPartitionProfileRisk K (P n) f q loss).toReal)
      atTop (𝓝 (fixedPartitionProfileRisk K P_lim f q loss).toReal) := by
  letI (n : ℕ) : IsProbabilityMeasure ((P n).map f) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P n) hf.aemeasurable).mpr inferInstance
  letI (n : ℕ) : IsProbabilityMeasure (((P n).map f).map q) :=
    (Measure.isProbabilityMeasure_map_iff (μ := (P n).map f) hq.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (P_lim.map f) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P_lim) hf.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ((P_lim.map f).map q) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P_lim.map f) hq.aemeasurable).mpr inferInstance
  have hmap_f : ∀ n, probabilityTV ((P n).map f) (P_lim.map f) ≤
      probabilityTV (P n) P_lim := by
    intro n
    exact probabilityTV_map_le (P n) P_lim f hf
  have hmap_q : ∀ n, probabilityTV (((P n).map f).map q) ((P_lim.map f).map q) ≤
      probabilityTV ((P n).map f) (P_lim.map f) := by
    intro n
    exact probabilityTV_map_le ((P n).map f) (P_lim.map f) q hq
  have hmap : ∀ n, probabilityTV (((P n).map f).map q) ((P_lim.map f).map q) ≤
      probabilityTV (P n) P_lim := by
    intro n
    exact (hmap_q n).trans (hmap_f n)
  have hTV' : Tendsto
      (fun n => probabilityTV (((P n).map f).map q) ((P_lim.map f).map q))
      atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) hTV
      (Filter.Eventually.of_forall (fun _ => bot_le))
      (Filter.Eventually.of_forall hmap)
  simpa [fixedPartitionProfileRisk] using
    (profileRisk_toReal_tendsto_of_input_probabilityTV K
      (fun n => ((P n).map f).map q) ((P_lim.map f).map q)
      loss hloss B hB hTV')

/-- The finite partition risk bridge with a varying profile kernel.  Once the
finite readout output laws converge in probability-TV to the displayed limit,
bounded profile risks converge as well; all kernel and partition-limit work
is therefore explicit in the TV hypothesis. -/
theorem fixedPartitionProfileRiskSequence_toReal_tendsto_of_output_probabilityTV
    {κ : ℝ} (K : ℕ → ProfileKernel κ E Z) (K_lim : ProfileKernel κ E Z)
    (P : ℕ → Measure X) (P_lim : Measure X)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    {k : ℕ} (f : X → Option (Fin k)) (hf : Measurable f)
    (q : Option (Fin k) → E) (hq : Measurable q)
    [∀ n, IsProbabilityMeasure ((((P n).map f).map q).bind (K n).kernel)]
    [IsProbabilityMeasure (((P_lim.map f).map q).bind K_lim.kernel)]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (hTV : Tendsto
      (fun n => probabilityTV
        ((((P n).map f).map q).bind (K n).kernel)
          (((P_lim.map f).map q).bind K_lim.kernel))
      atTop (𝓝 0)) :
    Tendsto
      (fun n => (fixedPartitionProfileRiskSequence K P f q loss n).toReal)
      atTop
      (𝓝 (profileRisk K_lim ((P_lim.map f).map q) loss).toReal) := by
  letI (n : ℕ) : IsProbabilityMeasure ((P n).map f) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P n) hf.aemeasurable).mpr inferInstance
  letI (n : ℕ) : IsProbabilityMeasure (((P n).map f).map q) :=
    (Measure.isProbabilityMeasure_map_iff (μ := (P n).map f) hq.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (P_lim.map f) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P_lim) hf.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ((P_lim.map f).map q) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P_lim.map f) hq.aemeasurable).mpr inferInstance
  simpa [fixedPartitionProfileRiskSequence] using
    (profileRisk_toReal_tendsto_of_varying_output_probabilityTV
      K K_lim (fun n => ((P n).map f).map q) ((P_lim.map f).map q)
      loss hloss B hB hTV)

/-! The same fixed-partition bridge with a genuinely varying profile
parameter.  The only limit assumption is TV convergence of the complete
readout output laws, so the privacy-budget path and its limiting kernel stay
explicit in the interface. -/

theorem fixedPartitionProfileRiskVaryingSequence_toReal_tendsto_of_output_probabilityTV
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) E Z)
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim E Z)
    (P : ℕ → Measure X) (P_lim : Measure X)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    {k : ℕ} (f : X → Option (Fin k)) (hf : Measurable f)
    (q : Option (Fin k) → E) (hq : Measurable q)
    [∀ n, IsProbabilityMeasure ((((P n).map f).map q).bind (K n).kernel)]
    [IsProbabilityMeasure (((P_lim.map f).map q).bind K_lim.kernel)]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (hTV : Tendsto
      (fun n => probabilityTV
        ((((P n).map f).map q).bind (K n).kernel)
          (((P_lim.map f).map q).bind K_lim.kernel))
      atTop (𝓝 0)) :
    Tendsto
      (fun n =>
        (fixedPartitionProfileRiskVaryingSequence K P f q loss n).toReal)
      atTop
      (𝓝 (profileRisk K_lim ((P_lim.map f).map q) loss).toReal) := by
  letI (n : ℕ) : IsProbabilityMeasure ((P n).map f) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P n) hf.aemeasurable).mpr inferInstance
  letI (n : ℕ) : IsProbabilityMeasure (((P n).map f).map q) :=
    (Measure.isProbabilityMeasure_map_iff (μ := (P n).map f) hq.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (P_lim.map f) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P_lim) hf.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ((P_lim.map f).map q) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P_lim.map f) hq.aemeasurable).mpr inferInstance
  simpa [fixedPartitionProfileRiskVaryingSequence] using
    (profileRisk_toReal_tendsto_of_varying_output_probabilityTV
      K K_lim (fun n => ((P n).map f).map q) ((P_lim.map f).map q)
      loss hloss B hB hTV)

/-- The fixed finite-partition bridge also exposes the exact extended-real
liminf used by projective lower-bound arguments.  The liminf is taken after
embedding the finite risks' real representatives with `ENNReal.ofReal`; all
variation of the profile kernel and input law is absorbed only through the
displayed output-TV hypothesis. -/
theorem fixedPartitionProfileRiskVaryingSequence_liminf_of_output_probabilityTV
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) E Z)
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim E Z)
    (P : ℕ → Measure X) (P_lim : Measure X)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    {k : ℕ} (f : X → Option (Fin k)) (hf : Measurable f)
    (q : Option (Fin k) → E) (hq : Measurable q)
    [∀ n, IsProbabilityMeasure ((((P n).map f).map q).bind (K n).kernel)]
    [IsProbabilityMeasure (((P_lim.map f).map q).bind K_lim.kernel)]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (hTV : Tendsto
      (fun n => probabilityTV
        ((((P n).map f).map q).bind (K n).kernel)
          (((P_lim.map f).map q).bind K_lim.kernel))
      atTop (𝓝 0)) :
    liminf (fun n => ENNReal.ofReal
      (fixedPartitionProfileRiskVaryingSequence K P f q loss n).toReal)
      atTop =
      ENNReal.ofReal (profileRisk K_lim ((P_lim.map f).map q) loss).toReal := by
  exact (ENNReal.tendsto_ofReal
    (fixedPartitionProfileRiskVaryingSequence_toReal_tendsto_of_output_probabilityTV
      K K_lim P P_lim f hf q hq loss hloss B hB hTV)).liminf_eq

end FormalDP
