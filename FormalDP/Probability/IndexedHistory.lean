import FormalDP.Probability.MeasurableEncoding
import FormalDP.Probability.PublicPath

/-!
# Public records with time-dependent alphabets

History slots may have different standard Borel types. Coordinatewise
encoding preserves appending a round and taking any finite prefix of a
countable public transcript.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

abbrev IndexedHistory (G : Type*) (Y : ℕ → Type*) (t : ℕ) :=
  G × ((i : Fin t) → Y i.val)

abbrev IndexedPath (G : Type*) (Y : ℕ → Type*) := G × ((i : ℕ) → Y i)

namespace IndexedHistory
variable {G : Type*} {Y : ℕ → Type*} {t : ℕ}

def extend (g : IndexedHistory G Y t) (y : Y t) : IndexedHistory G Y (t+1) :=
  (g.1, Fin.snoc (α := fun i : Fin (t+1) => Y i.val) g.2 y)

def take (t : ℕ) (g : IndexedPath G Y) : IndexedHistory G Y t := (g.1,fun j => g.2 j.val)

theorem take_succ (g : IndexedPath G Y) (t : ℕ) :
    take (t+1) g = extend (take t g) (g.2 t) := by
  refine Prod.ext rfl (funext ?_)
  refine Fin.lastCases ?_ (fun i => ?_)
  · simp [take,extend]
  · simp [take,extend]

variable [MeasurableSpace G] [∀ i, MeasurableSpace (Y i)]

theorem measurable_extend :
    Measurable (Function.uncurry (extend (G := G) (Y := Y) (t := t))) := by
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_lambda _ ?_)
  refine Fin.lastCases ?_ (fun i => ?_)
  · simpa [extend, Function.uncurry] using!
      (measurable_snd : Measurable (Prod.snd : IndexedHistory G Y t × Y t → Y t))
  · simpa [extend, Function.uncurry, Function.comp_def] using!
      (measurable_pi_apply i).comp (measurable_snd.comp
        (measurable_fst : Measurable (Prod.fst : IndexedHistory G Y t × Y t → IndexedHistory G Y t)))

theorem measurable_take (t : ℕ) : Measurable (take (G := G) (Y := Y) t) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    (measurable_pi_apply j.val).comp measurable_snd)

variable {G' Z : Type*} [MeasurableSpace G'] [MeasurableSpace Z]
    (e : MeasurableEncoding G G') (c : ∀ i, MeasurableEncoding (Y i) Z)

def encoding (t : ℕ) : MeasurableEncoding (IndexedHistory G Y t) (HiddenProtocol.History G' Z t) :=
  e.prod (MeasurableEncoding.pi (fun i : Fin t => c i.val))

def path : MeasurableEncoding (IndexedPath G Y) (PublicPath G' Z) :=
  e.prod (MeasurableEncoding.pi c)

theorem encode_extend (g : IndexedHistory G Y t) (y : Y t) :
    (encoding e c (t+1)).encode (extend g y) =
      HiddenProtocol.extend ((encoding e c t).encode g) ((c t).encode y) := by
  refine Prod.ext rfl (funext ?_)
  refine Fin.lastCases ?_ (fun i => ?_)
  · change (c t).encode (Fin.snoc (α := fun j : Fin (t+1) => Y j.val) g.2 y (Fin.last t)) =
      Fin.snoc (α := fun _ => Z) (fun i : Fin t => (c i.val).encode (g.2 i))
        ((c t).encode y) (Fin.last t)
    rw [Fin.snoc_last,Fin.snoc_last]
  · change (c i.val).encode (Fin.snoc (α := fun j : Fin (t+1) => Y j.val) g.2 y i.castSucc) =
      Fin.snoc (α := fun _ => Z) (fun i : Fin t => (c i.val).encode (g.2 i))
        ((c t).encode y) i.castSucc
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]

theorem encode_take (t : ℕ) (g : IndexedPath G Y) :
    (encoding e c t).encode (take t g) = PublicPath.take t ((path e c).encode g) := rfl

theorem decode_take (t : ℕ) (g : PublicPath G' Z) :
    (encoding e c t).decode (PublicPath.take t g) = take t ((path e c).decode g) := rfl

include e c in
theorem law_ext {μ ν : Measure (IndexedPath G Y)} [IsFiniteMeasure μ]
    (he : ∀ t, μ.map (take t) = ν.map (take t)) : μ = ν := by
  apply (path e c).map_injective
  refine PublicPath.law_ext fun t => ⟨t, le_rfl, ?_⟩
  have hh := congrArg (Measure.map (encoding e c t).encode) (he t)
  rw [Measure.map_map (encoding e c t).measurable_encode (measurable_take t),
    Measure.map_map (encoding e c t).measurable_encode (measurable_take t)] at hh
  rw [Measure.map_map (PublicPath.measurable_take t) (path e c).measurable_encode,
    Measure.map_map (PublicPath.measurable_take t) (path e c).measurable_encode]
  exact hh

end IndexedHistory
end FormalDP
end
