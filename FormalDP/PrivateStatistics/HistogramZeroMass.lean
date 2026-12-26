import FormalDP.Statistics.Experiments.FinitePartitionZeroMass
import FormalDP.PrivateStatistics.ExperimentReduction
import FormalDP.Statistics.Decision.Risk
import FormalDP.PrivateStatistics.ProfileRisk

/-!
# PrivateStatistics / HistogramZeroMass

The finite partition used by the histogram is only defined up to null cells.
After null cells are merged into one positive cell, the induced categorical
law, count law, and every parameter-independent count channel are unchanged.
This file records that bridge explicitly; it does not assert an efficiency or
privacy-attainment theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace FormalDP

variable {X C Y : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace Y] {n : ℕ}
  {P : Measure X} [IsProbabilityMeasure P]

/-- A globally measurable finite `Option` partition with positive mass in every
cell has an interior categorical parameter whose law is exactly its pushforward.
The parameter is the canonical coordinate vector of the pushforward law, so the
statement also covers the zero-dimensional endpoint. -/
theorem exists_option_categoricalParameter_map_eq
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, P (f ⁻¹' {a}) ≠ 0) :
    ∃ q : CategoricalParameter d, P.map f = categoricalLaw q := by
  letI : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hcoords : categoricalCoordinates (P.map f) ∈ openCategoricalSimplex d := by
    apply categoricalCoordinates_mem
    intro a
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    exact hpos a
  exact ⟨⟨categoricalCoordinates (P.map f), hcoords⟩,
    (categoricalLaw_coordinates (P.map f) hcoords).symm⟩

/-- Null-cell merging preserves the induced categorical probability law. -/
theorem mergeNullCells_map_eq
    (f : X → C) (c₀ : C) :
    P.map (mergeNullCells (P := P) f c₀) = P.map f := by
  exact Measure.map_congr (mergeNullCells_ae_eq (P := P) f c₀)

/-- Null-cell merging preserves the finite iid count experiment. -/
theorem mergeNullCells_iidCountLaw_eq
    (f : X → C) (c₀ : C) :
    iidCountLaw (P.map (mergeNullCells (P := P) f c₀)) n =
      iidCountLaw (P.map f) n := by
  rw [mergeNullCells_map_eq (P := P) f c₀]

/-- Any fixed count channel has the same iid output law before and after
null-cell merging.  This is the profile-channel interface used by histogram
risk calculations. -/
theorem Mechanism.countChannel_iidLaw_mergeNullCells
    (M : Mechanism C Y n) (f : X → C) (c₀ : C) :
    M.countChannel ∘ₘ iidCountLaw (P.map (mergeNullCells (P := P) f c₀)) n =
      M.countChannel ∘ₘ iidCountLaw (P.map f) n := by
  rw [mergeNullCells_iidCountLaw_eq (P := P) f c₀]

/-- A measurable finite partition admits a canonical positive-cell choice whose
merged partition has only positive-mass retained fibers and the same count
channel experiment. -/
theorem exists_mergeNullCells_countChannel_bridge
    (M : Mechanism C Y n) (f : X → C) (hf : Measurable f) :
    ∃ c₀ : C, P (f ⁻¹' {c₀}) ≠ 0 ∧
      M.countChannel ∘ₘ iidCountLaw
          (P.map (mergeNullCells (P := P) f c₀)) n =
        M.countChannel ∘ₘ iidCountLaw (P.map f) n ∧
      ∀ c ∈ Set.range (mergeNullCells (P := P) f c₀),
        P (mergeNullCells (P := P) f c₀ ⁻¹' {c}) ≠ 0 := by
  obtain ⟨c₀, hc₀⟩ := finitePartition_exists_positive_fiber (P := P) f hf
  refine ⟨c₀, hc₀, ?_, ?_⟩
  · exact M.countChannel_iidLaw_mergeNullCells (P := P) f c₀
  · exact mergeNullCells_positive_range (P := P) f c₀ hc₀

end FormalDP

/-!
# PrivateStatistics / HistogramZeroMass

The zero-cell representative is a measurable modification of a finite
partition.  This file records that the corresponding iid mechanism risk is
unchanged, using the count-channel output-law factorization.  The final
existence theorem packages this risk identity together with the positive-fiber
representative needed by finite histogram constructions.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {X C Y : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace Y] {n : ℕ}
  {P : Measure X} [IsProbabilityMeasure P]

/-- The iid output law of a fixed mechanism is unchanged when the categorical
partition is modified on `P`-null cells. -/
theorem Mechanism.iidOutputLaw_mergeNullCells
    (M : Mechanism C Y n) (f : X → C) (c₀ : C) (hf : Measurable f) :
    iidOutputLaw M (P.map (mergeNullCells (P := P) f c₀)) =
      iidOutputLaw M (P.map f) := by
  let hg : Measurable (mergeNullCells (P := P) f c₀) :=
    mergeNullCells_measurable (P := P) f c₀ hf
  letI : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure
      (P.map (mergeNullCells (P := P) f c₀)) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  unfold iidOutputLaw
  calc
    M.kernel ∘ₘ iidLaw (P.map (mergeNullCells (P := P) f c₀)) n =
        M.countChannel ∘ₘ iidCountLaw
          (P.map (mergeNullCells (P := P) f c₀)) n := by
      symm
      exact M.countChannel_iidLaw
        (P.map (mergeNullCells (P := P) f c₀))
    _ = M.countChannel ∘ₘ iidCountLaw (P.map f) n :=
      M.countChannel_iidLaw_mergeNullCells (P := P) f c₀
    _ = M.kernel ∘ₘ iidLaw (P.map f) n :=
      M.countChannel_iidLaw (P.map f)

/-- The iid risk of a fixed categorical mechanism is unchanged by merging
null cells into any representative. -/
theorem Mechanism.iidRisk_mergeNullCells
    (M : Mechanism C Y n) (f : X → C) (c₀ : C) (hf : Measurable f)
    (loss : Y → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk M
        (iidLaw (P.map (mergeNullCells (P := P) f c₀)) n) loss =
      mechanismRisk M (iidLaw (P.map f) n) loss := by
  rw [mechanismRisk_iidOutputLaw M
      (P.map (mergeNullCells (P := P) f c₀)) loss hloss,
    mechanismRisk_iidOutputLaw M (P.map f) loss hloss,
    M.iidOutputLaw_mergeNullCells (P := P) f c₀ hf]

/-- A measurable finite partition admits a positive-cell representative whose
merged partition preserves every measurable iid mechanism risk and has only
positive-mass retained fibers. -/
theorem exists_mergeNullCells_iidRisk_bridge
    (M : Mechanism C Y n) (f : X → C) (hf : Measurable f)
    (loss : Y → ℝ≥0∞) (hloss : Measurable loss) :
    ∃ c₀ : C, P (f ⁻¹' {c₀}) ≠ 0 ∧
      mechanismRisk M
          (iidLaw (P.map (mergeNullCells (P := P) f c₀)) n) loss =
        mechanismRisk M (iidLaw (P.map f) n) loss ∧
      ∀ c ∈ Set.range (mergeNullCells (P := P) f c₀),
        P (mergeNullCells (P := P) f c₀ ⁻¹' {c}) ≠ 0 := by
  obtain ⟨c₀, hc₀⟩ := finitePartition_exists_positive_fiber (P := P) f hf
  refine ⟨c₀, hc₀, ?_, ?_⟩
  · exact M.iidRisk_mergeNullCells (P := P) f c₀ hf loss hloss
  · exact mergeNullCells_positive_range (P := P) f c₀ hc₀

end FormalDP

/-!
# PrivateStatistics / HistogramZeroMass

The zero-cell representative preserves the risk of any fixed categorical
mechanism.  This file transports that identity through a measurable query into
an abstract profile kernel, which is the form used by the joint histogram
profile-risk calculation.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {X C E Z : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace E] [MeasurableSpace Z] [PseudoMetricSpace E]
  {n : ℕ} {κ : ℝ} {P : Measure X} [IsProbabilityMeasure P]

/-- Merging null cells leaves the profile risk unchanged after any measurable
query of the iid categorical sample. -/
theorem ProfileKernel.profileRisk_iidLaw_mergeNullCells
    (K : ProfileKernel κ E Z) (q : Dataset C n → E) (hq : Measurable q)
    (f : X → C) (c₀ : C) (hf : Measurable f)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    profileRisk K
        ((iidLaw (P.map (mergeNullCells (P := P) f c₀)) n).map q) loss =
      profileRisk K ((iidLaw (P.map f) n).map q) loss := by
  calc
    profileRisk K
        ((iidLaw (P.map (mergeNullCells (P := P) f c₀)) n).map q) loss =
        mechanismRisk (K.mechanism q hq)
          (iidLaw (P.map (mergeNullCells (P := P) f c₀)) n) loss := by
      exact (K.mechanismRisk_eq_profileRisk_map q hq
        (iidLaw (P.map (mergeNullCells (P := P) f c₀)) n) loss hloss).symm
    _ = mechanismRisk (K.mechanism q hq) (iidLaw (P.map f) n) loss := by
      exact (K.mechanism q hq).iidRisk_mergeNullCells
        (P := P) f c₀ hf loss hloss
    _ = profileRisk K ((iidLaw (P.map f) n).map q) loss := by
      exact K.mechanismRisk_eq_profileRisk_map q hq
        (iidLaw (P.map f) n) loss hloss

/-- A measurable finite partition admits a positive-cell representative whose
profile-risk experiment is unchanged and whose retained fibers all have
positive mass. -/
theorem exists_mergeNullCells_profileRisk_bridge
    (K : ProfileKernel κ E Z) (q : Dataset C n → E) (hq : Measurable q)
    (f : X → C) (hf : Measurable f)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    ∃ c₀ : C, P (f ⁻¹' {c₀}) ≠ 0 ∧
      profileRisk K
          ((iidLaw (P.map (mergeNullCells (P := P) f c₀)) n).map q) loss =
        profileRisk K ((iidLaw (P.map f) n).map q) loss ∧
      ∀ c ∈ Set.range (mergeNullCells (P := P) f c₀),
        P (mergeNullCells (P := P) f c₀ ⁻¹' {c}) ≠ 0 := by
  obtain ⟨c₀, hc₀, hRisk, hpos⟩ :=
    exists_mergeNullCells_iidRisk_bridge
      (P := P) (K.mechanism q hq) f hf loss hloss
  refine ⟨c₀, hc₀, ?_, hpos⟩
  calc
    profileRisk K
        ((iidLaw (P.map (mergeNullCells (P := P) f c₀)) n).map q) loss =
        mechanismRisk (K.mechanism q hq)
          (iidLaw (P.map (mergeNullCells (P := P) f c₀)) n) loss := by
      exact (K.mechanismRisk_eq_profileRisk_map q hq
        (iidLaw (P.map (mergeNullCells (P := P) f c₀)) n) loss hloss).symm
    _ = mechanismRisk (K.mechanism q hq) (iidLaw (P.map f) n) loss := hRisk
    _ = profileRisk K ((iidLaw (P.map f) n).map q) loss := by
      exact K.mechanismRisk_eq_profileRisk_map q hq
        (iidLaw (P.map f) n) loss hloss

end FormalDP
