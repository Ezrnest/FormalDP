import FormalDP.Probability.HiddenProtocol

/-!
# Public paths and their finite histories

The initial public record accompanies every finite observation.
Agreement on arbitrarily long prefixes determines a finite path law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

abbrev PublicPath (G Y : Type*) := G × (ℕ → Y)

namespace PublicPath
variable {G Y : Type*} {s t u : ℕ}

def take (t : ℕ) (g : PublicPath G Y) : History G Y t := (g.1,fun j => g.2 j.val)

def cut (h : s ≤ t) (g : History G Y t) : History G Y s :=
  (g.1, fun j => g.2 (Fin.castLE h j))

theorem cut_take (h : s ≤ t) (g : PublicPath G Y) : cut h (take t g) = take s g := rfl

theorem cut_cut (h : s ≤ t) (h' : t ≤ u) (g : History G Y u) :
    cut h (cut h' g) = cut (h.trans h') g := rfl

theorem cut_self (g : History G Y t) : cut le_rfl g = g := rfl

theorem cut_extend (h : s ≤ t) (g : History G Y t) (y : Y) :
    cut (Nat.le_succ_of_le h) (HiddenProtocol.extend g y) = cut h g := by
  refine Prod.ext rfl (funext fun j => ?_)
  exact Fin.snoc_castSucc (α := fun _ => Y) y g.2 (Fin.castLE h j)

theorem take_succ (t : ℕ) (g : PublicPath G Y) :
    take (t+1) g = HiddenProtocol.extend (take t g) (g.2 t) := by
  refine Prod.ext rfl (funext ?_)
  refine Fin.lastCases ?_ (fun j => ?_)
  · simp [take, HiddenProtocol.extend]
  · simp [take, HiddenProtocol.extend]

variable [MeasurableSpace G] [MeasurableSpace Y]

theorem measurable_take (t : ℕ) : Measurable (take (G := G) (Y := Y) t) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    (measurable_pi_apply j.val).comp measurable_snd)

theorem measurable_cut (h : s ≤ t) : Measurable (cut (G := G) (Y := Y) h) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    (measurable_pi_apply (Fin.castLE h j)).comp measurable_snd)

def cylinders (G Y : Type*) [MeasurableSpace G] [MeasurableSpace Y] : Set (Set (PublicPath G Y)) :=
  {S | ∃ (t : ℕ) (s : Set (History G Y t)), MeasurableSet s ∧ S = take t ⁻¹' s}

theorem cylinders_pi : IsPiSystem (cylinders G Y) := by
  rintro _ ⟨s,S,hS,rfl⟩ _ ⟨t,T,hT,rfl⟩ _
  refine ⟨max s t, (cut (le_max_left s t) ⁻¹' S) ∩ (cut (le_max_right s t) ⁻¹' T),
    (measurable_cut _ hS).inter (measurable_cut _ hT), rfl⟩

theorem cylinders_generate :
    (inferInstance : MeasurableSpace (PublicPath G Y)) =
      MeasurableSpace.generateFrom (cylinders G Y) := by
  let m₀ : MeasurableSpace (PublicPath G Y) := inferInstance
  let m := MeasurableSpace.generateFrom (cylinders G Y)
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · have hm (t : ℕ) : Measurable[m] (take (G := G) (Y := Y) t) :=
      fun S hS => MeasurableSpace.measurableSet_generateFrom ⟨t,S,hS,rfl⟩
    have hh : @Measurable _ _ m m₀ (id : PublicPath G Y → PublicPath G Y) := by
      exact (hm 0).fst.prodMk (measurable_pi_lambda _ fun i =>
        (measurable_pi_apply (Fin.last i)).comp (hm (i+1)).snd)
    simpa only [MeasurableSpace.comap_id] using hh.comap_le
  · rintro _ ⟨t,S,hS,rfl⟩
    exact measurable_take t hS

/-- The projective uniqueness statement also permits serializations
that group several consecutive public slots into one round. -/
theorem law_ext {μ ν : Measure (PublicPath G Y)} [IsFiniteMeasure μ]
    (he : ∀ t : ℕ, ∃ u ≥ t, μ.map (take u) = ν.map (take u)) : μ = ν := by
  have hh (S : Set (PublicPath G Y)) (h : S ∈ cylinders G Y) : μ S = ν S := by
    obtain ⟨t,T,hT,rfl⟩ := h
    obtain ⟨u,ht,hu⟩ := he t
    have he' : μ.map (take t) = ν.map (take t) := by
      have h := congrArg (Measure.map (cut ht)) hu
      rw [Measure.map_map (measurable_cut ht) (measurable_take u),
        Measure.map_map (measurable_cut ht) (measurable_take u)] at h
      exact h
    rw [← Measure.map_apply (measurable_take t) hT, he', Measure.map_apply (measurable_take t) hT]
  exact ext_of_generate_finite _ cylinders_generate cylinders_pi hh (hh _ ⟨0,Set.univ,.univ,rfl⟩)

end PublicPath
end FormalDP
end
