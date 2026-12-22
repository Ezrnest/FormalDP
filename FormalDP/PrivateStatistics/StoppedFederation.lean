import FormalDP.Probability.StoppedRounds
import FormalDP.PrivateStatistics.CountableFederation

/-!
# Privacy of a variable-length public transcript

Only the stopped law is required to be private. No privacy assumption
on the continuation is needed. The padded implementation releases the
same stopping decision, the same messages and nothing else.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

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

local notation "Record" => PublicStopping.Record G (Batch ι M A)
variable (S : PublicStopping G (Batch ι M A)) (c : Family H)

/-- For each fixed input the protocol stops almost surely. The stopping
time need not have finite expectation or a deterministic bound. -/
def Stops : Prop := ∀ x : Data, ∀ᵐ g ∂P.pathKernel x, S.terminates g

def stoppedKernel : Kernel Data Record := P.pathKernel.map S.record

instance : IsMarkovKernel (P.stoppedKernel S) := Kernel.IsMarkovKernel.map _ S.measurable_record

theorem stoppedKernel_apply (x : Data) :
    P.stoppedKernel S x = (P.pathKernel x).map S.record :=
  Kernel.map_apply _ S.measurable_record x

theorem masked_path (x : Data) :
    (P.stopped S c).pathKernel x = (P.pathKernel x).map (S.maskPath P.emptyRound) := by
  refine (P.stopped S c).pathKernel_unique x _ fun t => ?_
  rw [P.stopped_publicAt, ← P.pathKernel_take x,
    Measure.map_map (PublicPath.measurable_take _) (S.measurable_maskPath _),
    Measure.map_map (S.measurable_mask _ _) (PublicPath.measurable_take _)]
  rfl

theorem stoppedKernel_read (x : Data) :
    ((P.stopped S c).pathKernel x).map S.record = P.stoppedKernel S x := by
  rw [P.masked_path, Measure.map_map S.measurable_record (S.measurable_maskPath _),
    P.stoppedKernel_apply, show S.record ∘ S.maskPath P.emptyRound = S.record from
      funext (S.record_maskPath _)]

theorem stoppedKernel_pad (h : P.Stops S) (x : Data) :
    (P.stoppedKernel S x).map (PublicStopping.pad P.emptyRound) =
      (P.stopped S c).pathKernel x := by
  rw [P.masked_path, stoppedKernel_apply, Measure.map_map (PublicStopping.measurable_pad _)
    S.measurable_record]
  exact Measure.map_congr ((h x).mono fun _ hg => S.pad_record _ hg)

theorem stopped_stops_iff : (P.stopped S c).Stops S ↔ P.Stops S := by
  simp only [Stops, P.masked_path, ae_map_iff (S.measurable_maskPath _).aemeasurable
    S.measurable_terminates, S.terminates_maskPath]

def IsStoppedZCDP (ρ : ι → ℝ) : Prop :=
  ∀ i (x x' : Data), Adjacent (x i) (x' i) → (∀ j, j ≠ i → x j = x' j) →
    ∀ a : RenyiOrder, renyiDivergence a (P.stoppedKernel S x) (P.stoppedKernel S x') ≤
      ((a : ℝ) * ρ i : ℝ)

theorem stopped_divergence_eq (h : P.Stops S) (x y : Data) (a : RenyiOrder) :
    renyiDivergence a ((P.stopped S c).pathKernel x) ((P.stopped S c).pathKernel y) =
      renyiDivergence a (P.stoppedKernel S x) (P.stoppedKernel S y) := by
  apply le_antisymm
  · rw [← P.stoppedKernel_pad S c h x, ← P.stoppedKernel_pad S c h y]
    exact renyiDivergence_map_le a _ _ _ (PublicStopping.measurable_pad _)
  · rw [← P.stoppedKernel_read S c x, ← P.stoppedKernel_read S c y]
    exact renyiDivergence_map_le a _ _ _ S.measurable_record

theorem stopped_zcdp_iff (h : P.Stops S) (ρ : ι → ℝ) :
    (P.stopped S c).IsPathZCDP ρ ↔ P.IsStoppedZCDP S ρ := by
  simp only [IsPathZCDP, IsStoppedZCDP, P.stopped_divergence_eq S c h]

theorem stopped_bind (μ : Measure Data) :
    μ.bind (P.stoppedKernel S) = (μ.bind (P.stopped S c).pathKernel).map S.record := by
  rw [map_bind_output _ _ (Kernel.measurable _) _ S.measurable_record]
  exact congrArg (Measure.bind μ) (funext fun x => (P.stoppedKernel_read S c x).symm)

theorem stopped_loss_eq (μ : Measure Data) (L : Record → ℝ≥0∞) (hL : Measurable L) :
    ∫⁻ g, L g ∂μ.bind (P.stoppedKernel S) =
      ∫⁻ g, L (S.record g) ∂μ.bind (P.stopped S c).pathKernel := by
  rw [P.stopped_bind S c, lintegral_map hL S.measurable_record]

/-- The probability of any event on records of length t can be computed
using the original t-round law alone. The extra condition excludes an
earlier public signal. -/
theorem stoppedKernel_slice (h : P.Stops S) (x : Data) (t : ℕ)
    (B : Set Record) (hB : MeasurableSet B) :
    P.stoppedKernel S x ({r | r.1 = t} ∩ B) =
      P.publicAt x t ((S.byTime t ∩
        ⋂ j : Fin t, (PublicPath.cut j.isLt.le ⁻¹' S.byTime j.val)ᶜ) ∩ Sigma.mk t ⁻¹' B) := by
  have ht : MeasurableSet {r : Record | r.1 = t} :=
    MeasurableSpace.measurableSet_iInf.mpr fun k =>
      (show Measurable (fun _ : Hist k => k) from measurable_const) (measurableSet_singleton t)
  have hc : MeasurableSet (⋂ j : Fin t,
      (PublicPath.cut j.isLt.le ⁻¹' S.byTime j.val)ᶜ) :=
    MeasurableSet.iInter fun j =>
      (PublicPath.measurable_cut j.isLt.le (S.measurable_byTime _)).compl
  rw [P.stoppedKernel_apply, Measure.map_apply S.measurable_record (ht.inter hB),
    ← P.pathKernel_take x, Measure.map_apply (PublicPath.measurable_take _)
      (((S.measurable_byTime _).inter hc).inter (PublicStopping.measurable_mk _ hB))]
  apply measure_congr
  filter_upwards [h x] with g hg
  have he : S.time g = t ↔ S.time g ≤ t ∧ ∀ j : Fin t, ¬S.time g ≤ j.val := by
    refine ⟨fun he => ⟨he.le, fun j => he.symm ▸ j.isLt.not_ge⟩, ?_⟩
    exact fun ⟨hle,hn⟩ => hle.antisymm (le_of_not_gt fun hlt => hn ⟨_,hlt⟩ le_rfl)
  apply propext
  change S.record g ∈ {r | r.1 = t} ∩ B ↔
    PublicPath.take t g ∈ (S.byTime t ∩
      ⋂ j : Fin t, (PublicPath.cut j.isLt.le ⁻¹' S.byTime j.val)ᶜ) ∩ Sigma.mk t ⁻¹' B
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf, Set.mem_iInter, Set.mem_compl_iff,
    PublicPath.cut_take, ← S.time_le hg, PublicStopping.record]
  rw [← he]
  by_cases hh : S.time g = t
  · subst t; rfl
  · simp [hh]

theorem stopped_bind_pad (h : P.Stops S) (μ : Measure Data) :
    μ.bind (P.stopped S c).pathKernel =
      (μ.bind (P.stoppedKernel S)).map (PublicStopping.pad P.emptyRound) := by
  rw [map_bind_output _ _ (Kernel.measurable _) _ (PublicStopping.measurable_pad _)]
  exact congrArg (Measure.bind μ) (funext fun x => (P.stoppedKernel_pad S c h x).symm)

end RoundProtocol
end FormalDP
end
