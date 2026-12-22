import FormalDP.Probability.IndexedEncoding
import FormalDP.PrivateStatistics.ProtocolHorizon
import FormalDP.PrivateStatistics.PrefixPrivacy

/-!
# Public transcript kernels with changing alphabets

A single real-valued protocol realizes every prefix at once. The laws
on the original public spaces are determined by the given round kernels.
All-order Rényi divergences and arbitrary nonnegative losses are
preserved, independently of the encoding used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

abbrev RoundHorizon.number : (T : RoundHorizon) → T.Index → ℕ
  | .finite _ => Fin.val
  | .all => id

abbrev IndexedOutput (G : Type*) (Y : ℕ → Type*) (T : RoundHorizon) :=
  G × ((i : T.Index) → Y (T.number i))

variable {ι : Type*} {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]

def IndexedEncoding.output (E : IndexedEncoding G H M A) (T : RoundHorizon) :
    MeasurableEncoding (IndexedOutput G (IndexedBatch M A) T)
      (RoundHorizon.Output ℝ (Batch ι ℝ ℝ) T) :=
  E.initial.prod (MeasurableEncoding.pi (fun i : T.Index => E.batch (T.number i)))

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t i, StandardBorelSpace (H t i)] [∀ t, StandardBorelSpace (A t)]
    [∀ t i, Nonempty (M t i)] [∀ t i, Nonempty (H t i)] [∀ t, Nonempty (A t)]
variable [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ}
    (P : IndexedProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Data" => Family (fun i => Dataset (X i) (n i))
local notation "Out" => IndexedOutput G (IndexedBatch M A)
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Path" => IndexedPath G (IndexedBatch M A)

namespace IndexedProtocol

def releaseKernel (T : RoundHorizon) : Kernel Data (Out T) :=
  (P.realProtocol.releaseKernel T).map (P.realEncoding.output T).decode

instance (T : RoundHorizon) : IsMarkovKernel (P.releaseKernel T) :=
  Kernel.IsMarkovKernel.map _ (P.realEncoding.output T).measurable_decode

theorem finite_law (x : Data) (t : ℕ) :
    P.releaseKernel (.finite t) x = P.publicAt x t := by
  rw [releaseKernel,Kernel.map_apply _ (P.realEncoding.output _).measurable_decode,
    RoundProtocol.releaseKernel_apply]
  exact P.realEncoding.decode_publicAt P x t

def pathKernel : Kernel Data Path := P.realProtocol.pathKernel.map P.realEncoding.path.decode

instance : IsMarkovKernel P.pathKernel :=
  Kernel.IsMarkovKernel.map _ P.realEncoding.path.measurable_decode

theorem path_take (x : Data) (t : ℕ) :
    (P.pathKernel x).map (IndexedHistory.take t) = P.publicAt x t := by
  rw [pathKernel,Kernel.map_apply _ P.realEncoding.path.measurable_decode,
    Measure.map_map (IndexedHistory.measurable_take _) P.realEncoding.path.measurable_decode,
    show IndexedHistory.take t ∘ P.realEncoding.path.decode =
      (P.realEncoding.history t).decode ∘ PublicPath.take t from rfl,
    ← Measure.map_map (P.realEncoding.history t).measurable_decode (PublicPath.measurable_take _),
    RoundProtocol.pathKernel_take]
  exact P.realEncoding.decode_publicAt P x t

theorem path_unique (x : Data) (μ : Measure Path)
    (h : ∀ t, μ.map (IndexedHistory.take t) = P.publicAt x t) :
    P.pathKernel x = μ :=
  IndexedHistory.law_ext P.realEncoding.initial P.realEncoding.batch
    (fun t => (P.path_take x t).trans (h t).symm)

/-- In particular, changing the choice of real encodings cannot change
the decoded law. -/
theorem encode (E : IndexedEncoding G H M A) (T : RoundHorizon) (x : Data) :
    (E.protocol P).releaseKernel T x = (P.releaseKernel T x).map (E.output T).encode := by
  cases T with
  | finite t =>
    rw [finite_law,RoundProtocol.releaseKernel_apply]
    exact E.publicAt P x t
  | all =>
    refine (E.protocol P).pathKernel_unique x _ fun t => ?_
    change ((P.pathKernel x).map E.path.encode).map (PublicPath.take t) = _
    rw [Measure.map_map (PublicPath.measurable_take _) E.path.measurable_encode,
      show PublicPath.take t ∘ E.path.encode = (E.history t).encode ∘ IndexedHistory.take t from rfl,
      ← Measure.map_map (E.history t).measurable_encode (IndexedHistory.measurable_take _),
      path_take,E.publicAt]

theorem decode (E : IndexedEncoding G H M A) (T : RoundHorizon) (x : Data) :
    ((E.protocol P).releaseKernel T x).map (E.output T).decode = P.releaseKernel T x := by
  rw [P.encode,MeasurableEncoding.map_decode]

def IsPrivate (T : RoundHorizon) (ρ : ι → ℝ) : Prop :=
  ∀ i (x y : Data), Adjacent (x i) (y i) → (∀ j, j ≠ i → x j = y j) →
    ∀ a : RenyiOrder, renyiDivergence a (P.releaseKernel T x) (P.releaseKernel T y) ≤
      ((a : ℝ) * ρ i : ℝ)

theorem divergence_eq (E : IndexedEncoding G H M A) (T : RoundHorizon)
    (x y : Data) (a : RenyiOrder) :
    renyiDivergence a ((E.protocol P).releaseKernel T x) ((E.protocol P).releaseKernel T y) =
      renyiDivergence a (P.releaseKernel T x) (P.releaseKernel T y) := by
  apply le_antisymm
  · rw [P.encode,P.encode]
    exact renyiDivergence_map_le a _ _ _ (E.output T).measurable_encode
  · rw [← P.decode E T x, ← P.decode E T y]
    exact renyiDivergence_map_le a _ _ _ (E.output T).measurable_decode

theorem privacy_iff (E : IndexedEncoding G H M A) (T : RoundHorizon) (ρ : ι → ℝ) :
    (E.protocol P).IsPrivate T ρ ↔ P.IsPrivate T ρ := by
  simp only [RoundProtocol.IsPrivate, ← RoundProtocol.releaseKernel_apply, P.divergence_eq, IsPrivate]

theorem bind_decode (E : IndexedEncoding G H M A) (T : RoundHorizon) (μ : Measure Data) :
    μ.bind (P.releaseKernel T) =
      (μ.bind ((E.protocol P).releaseKernel T)).map (E.output T).decode := by
  rw [map_bind_output _ _ (Kernel.measurable _) _ (E.output T).measurable_decode]
  exact congrArg μ.bind (funext fun x => (P.decode E T x).symm)

theorem bind_encode (E : IndexedEncoding G H M A) (T : RoundHorizon) (μ : Measure Data) :
    μ.bind ((E.protocol P).releaseKernel T) =
      (μ.bind (P.releaseKernel T)).map (E.output T).encode := by
  rw [map_bind_output _ _ (Kernel.measurable _) _ (E.output T).measurable_encode]
  exact congrArg μ.bind (funext (P.encode E T))

theorem loss_eq (E : IndexedEncoding G H M A) (T : RoundHorizon)
    (μ : Measure Data) (L : Out T → ℝ≥0∞) (hL : Measurable L) :
    ∫⁻ g, L g ∂μ.bind (P.releaseKernel T) =
      ∫⁻ g, L ((E.output T).decode g) ∂μ.bind ((E.protocol P).releaseKernel T) := by
  rw [P.bind_decode E,lintegral_map hL (E.output T).measurable_decode]

theorem divergence_eq_iSup (x y : Data) (a : RenyiOrder) :
    renyiDivergence a (P.pathKernel x) (P.pathKernel y) =
      ⨆ t, renyiDivergence a (P.publicAt x t) (P.publicAt y t) := by
  refine (P.divergence_eq P.realEncoding .all x y a).symm.trans
    ((P.realProtocol.path_divergence_eq_iSup x y a).trans ?_)
  refine iSup_congr fun t => ?_
  have h := P.divergence_eq P.realEncoding (.finite t) x y a
  rw [RoundProtocol.releaseKernel_apply,RoundProtocol.releaseKernel_apply,
    P.finite_law,P.finite_law] at h
  exact h

theorem private_iff_prefixes (ρ : ι → ℝ) :
    P.IsPrivate .all ρ ↔ ∀ t, P.IsPrivate (.finite t) ρ := by
  simp only [← P.privacy_iff P.realEncoding,RoundProtocol.isPrivate_finite,RoundProtocol.isPrivate_all,
    RoundProtocol.path_zcdp_iff_prefixes]

end IndexedProtocol
namespace RoundProtocol
variable {G M A : Type*} {H : ι → Type*}
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A] [∀ i, MeasurableSpace (H i)]
    [StandardBorelSpace G] [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    (Q : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)

theorem asIndexed_pathKernel : Q.asIndexed.pathKernel = Q.pathKernel := by
  ext1 x
  refine (Q.pathKernel_unique x _ fun t => ?_).symm
  exact (Q.asIndexed.path_take x t).trans (Q.asIndexed_publicAt x t)

theorem asIndexed_releaseKernel (T : RoundHorizon) :
    Q.asIndexed.releaseKernel T = Q.releaseKernel T := by
  cases T with
  | finite t =>
    ext1 x
    exact (Q.asIndexed.finite_law x t).trans
      ((Q.asIndexed_publicAt x t).trans (Q.publicKernel_apply t x).symm)
  | all => exact Q.asIndexed_pathKernel

theorem asIndexed_private_iff (T : RoundHorizon) (ρ : ι → ℝ) :
    Q.asIndexed.IsPrivate T ρ ↔ Q.IsPrivate T ρ := by
  simp only [IndexedProtocol.IsPrivate,IsPrivate,asIndexed_releaseKernel,releaseKernel_apply]

end RoundProtocol

end FormalDP
end
