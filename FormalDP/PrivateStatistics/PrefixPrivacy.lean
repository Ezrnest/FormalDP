import FormalDP.PrivateStatistics.StoppedFederation
import FormalDP.Privacy.RenyiFiltration

/-!
# Privacy of a public path via the finite histories

The privacy budget is fixed across all prefixes. It is not summed
again on passing from the finite histories to the complete transcript.
The same result applies to the masked histories of a stopped protocol.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

namespace PublicPath
variable {G Y : Type*} [MeasurableSpace G] [MeasurableSpace Y]
local notation "Path" => PublicPath G Y

theorem take_mono : Monotone (fun t =>
    MeasurableSpace.comap (take (G := G) (Y := Y) t) inferInstance) := by
  intro s t h
  exact MeasurableSpace.comap_le_comap_of_eq_comp (cut h) (measurable_cut h) rfl

theorem take_generate :
    (⨆ t, MeasurableSpace.comap (take (G := G) (Y := Y) t) inferInstance) =
      (inferInstance : MeasurableSpace Path) := by
  refine le_antisymm (iSup_le fun t => (measurable_take t).comap_le)
    (cylinders_generate.le.trans (MeasurableSpace.generateFrom_le ?_))
  rintro _ ⟨t,B,hB,rfl⟩
  exact (le_iSup (fun t => MeasurableSpace.comap (take (G := G) (Y := Y) t) inferInstance) t)
    _ (MeasurableSpace.measurableSet_comap.mpr ⟨B,hB,rfl⟩)

theorem divergence_eq_iSup (a : RenyiOrder) (P Q : Measure Path)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    renyiDivergence a P Q = ⨆ t, renyiDivergence a (P.map (take t)) (Q.map (take t)) :=
  renyiDivergence_eq_iSup_maps a P Q take measurable_take take_mono take_generate

end PublicPath

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [DecidableEq ι] {G : Type*} [MeasurableSpace G]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    {n : ι → ℕ}
local notation "Data" => Family (fun i => Dataset (X i) (n i))

namespace RoundProtocol
variable [Nonempty ι] {M A : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Hist" => History G (Batch ι M A)
local notation "Path" => PublicPath G (Batch ι M A)
local notation "Full" => PublicPath G (ι × M × A)

theorem path_divergence_eq_iSup (x y : Data) (a : RenyiOrder) :
    renyiDivergence a (P.pathKernel x) (P.pathKernel y) =
      ⨆ t, renyiDivergence a (P.publicAt x t) (P.publicAt y t) := by
  simp_rw [PublicPath.divergence_eq_iSup a (P.pathKernel x) (P.pathKernel y), P.pathKernel_take]

/-- Full-path privacy is equivalent to one uniform budget for every
finite prefix, including the public seed at time zero. -/
theorem path_zcdp_iff_prefixes (ρ : ι → ℝ) :
    P.IsPathZCDP ρ ↔ ∀ t, P.IsZCDP t ρ := by
  refine ⟨fun h t => h.finite t, ?_⟩
  intro h i x y hi hxy a
  rw [P.path_divergence_eq_iSup]
  exact iSup_le fun t => h t i x y hi hxy a

local notation "Record" => PublicStopping.Record G (Batch ι M A)
variable (S : PublicStopping G (Batch ι M A)) (c : Family H)

theorem stopped_divergence_eq_iSup (h : P.Stops S) (x y : Data) (a : RenyiOrder) :
    renyiDivergence a (P.stoppedKernel S x) (P.stoppedKernel S y) =
      ⨆ t, renyiDivergence a ((P.stopped S c).publicAt x t) ((P.stopped S c).publicAt y t) := by
  rw [← P.stopped_divergence_eq S c h, (P.stopped S c).path_divergence_eq_iSup]

theorem stopped_zcdp_iff_prefixes (h : P.Stops S) (ρ : ι → ℝ) :
    P.IsStoppedZCDP S ρ ↔ ∀ t, (P.stopped S c).IsZCDP t ρ := by
  rw [← P.stopped_zcdp_iff S c h, (P.stopped S c).path_zcdp_iff_prefixes]

/-- Stopping a private path is postprocessing. Even on paths that do
not terminate, the default record is still a measurable readout. -/
theorem IsPathZCDP.stop {P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A}
    {ρ : ι → ℝ} (h : P.IsPathZCDP ρ) (S : PublicStopping G (Batch ι M A)) :
    P.IsStoppedZCDP S ρ := by
  intro i x y hi hxy a
  rw [P.stoppedKernel_apply, P.stoppedKernel_apply]
  exact (renyiDivergence_map_le a _ _ _ S.measurable_record).trans (h i x y hi hxy a)

end RoundProtocol
end FormalDP
end
