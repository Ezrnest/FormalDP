import FormalDP.Statistics.Experiments.FinitePartition

/-!
# Statistics / Experiments / FinitePartitionZeroMass

Finite partitions in the manuscript are taken modulo null cells.  This file
records the corresponding representative operation before a histogram is
formed: choose one positive cell and map every null cell to it.  The map is
equal to the original partition almost everywhere, preserves every retained
positive cell, and has a positive target fiber.  The statements are finite
sample interfaces only; they do not assert a histogram limit or an efficiency
claim.
-/

noncomputable section

open MeasureTheory Set

namespace FormalDP

variable {X C : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {P : Measure X} [IsProbabilityMeasure P]

/-! ## Positive fibers and the null-cell merge -/

/-- A finite measurable partition has at least one positive-mass fiber. -/
theorem finitePartition_exists_positive_fiber
    (f : X → C) (hf : Measurable f) :
    ∃ c : C, P (f ⁻¹' {c}) ≠ 0 := by
  by_contra h
  have hzero (c : C) : P (f ⁻¹' {c}) = 0 := by
    by_contra hc
    exact h ⟨c, hc⟩
  have hz : (∑ c : C, P (f ⁻¹' {c})) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    exact hzero c
  have hsum := MeasureTheory.sum_measure_preimage_singleton
    (μ := P) (Finset.univ : Finset C)
    (fun c _ => hf (measurableSet_singleton c))
  rw [hsum] at hz
  simpa [measure_univ] using hz

theorem finitePartition_ae_positive_fiber
    (f : X → C) :
    ∀ᵐ x ∂P, P (f ⁻¹' {f x}) ≠ 0 := by
  apply (ae_iff).2
  have hbad : {x | P (f ⁻¹' {f x}) = 0} =
      ⋃ c : C, if P (f ⁻¹' {c}) = 0 then f ⁻¹' {c} else ∅ := by
    ext x
    constructor
    · intro hx
      change P (f ⁻¹' {f x}) = 0 at hx
      exact Set.mem_iUnion.2 ⟨f x, by simp [hx]⟩
    · intro hx
      obtain ⟨c, hx⟩ := Set.mem_iUnion.1 hx
      by_cases hc : P (f ⁻¹' {c}) = 0
      · have hxc : f x = c := by simpa [hc] using hx
        simpa [hxc] using hc
      · simp [hc] at hx
  have hnot : {x | ¬P (f ⁻¹' {f x}) ≠ 0} =
      {x | P (f ⁻¹' {f x}) = 0} := by
    ext x
    simp
  rw [hnot, hbad]
  apply measure_iUnion_null
  intro c
  by_cases hc : P (f ⁻¹' {c}) = 0 <;> simp [hc]

/-- The finite-valued map used to absorb all null fibers into `c₀`. -/
def mergeNullCellsMap (f : X → C) (c₀ : C) : C → C :=
  fun c => if P (f ⁻¹' {c}) = 0 then c₀ else c

/-- Replace every null fiber of `f` by the chosen target fiber `c₀`. -/
def mergeNullCells (f : X → C) (c₀ : C) : X → C :=
  mergeNullCellsMap (P := P) f c₀ ∘ f

@[simp] theorem mergeNullCells_apply (f : X → C) (c₀ : C) (x : X) :
    mergeNullCells (P := P) f c₀ x =
      if P (f ⁻¹' {f x}) = 0 then c₀ else f x :=
  rfl

theorem mergeNullCells_measurable
    (f : X → C) (c₀ : C) (hf : Measurable f) :
    Measurable (mergeNullCells (P := P) f c₀) := by
  exact (measurable_of_finite _).comp hf

theorem mergeNullCells_ae_eq
    (f : X → C) (c₀ : C) :
    mergeNullCells (P := P) f c₀ =ᵐ[P] f := by
  filter_upwards [finitePartition_ae_positive_fiber (P := P) f] with x hx
  simp only [mergeNullCells_apply, ite_eq_right hx]

/-- A retained positive fiber is unchanged by null-cell merging. -/
theorem mergeNullCells_preimage_eq_of_ne
    (f : X → C) (c₀ c : C) (hc₀ : c₀ ≠ c)
    (hc : P (f ⁻¹' {c}) ≠ 0) :
    mergeNullCells (P := P) f c₀ ⁻¹' {c} = f ⁻¹' {c} := by
  ext x
  change mergeNullCells (P := P) f c₀ x = c ↔ f x = c
  by_cases hfx : f x = c
  · have hmass : P (f ⁻¹' {f x}) ≠ 0 := by simpa [hfx] using hc
    constructor
    · intro _
      exact hfx
    · intro _
      rw [mergeNullCells_apply, ite_eq_right hmass, hfx]
  · have hnot : mergeNullCells (P := P) f c₀ x ≠ c := by
      by_cases hmass : P (f ⁻¹' {f x}) = 0
      · simp [mergeNullCells_apply, hmass, hc₀]
      · simp [mergeNullCells_apply, hmass, hfx]
    exact iff_of_false hnot hfx

/-- The chosen positive fiber remains positive after all null fibers are merged. -/
theorem mergeNullCells_target_fiber_pos
    (f : X → C) (c₀ : C) (hc₀ : P (f ⁻¹' {c₀}) ≠ 0) :
    P (mergeNullCells (P := P) f c₀ ⁻¹' {c₀}) ≠ 0 := by
  have hsub : f ⁻¹' {c₀} ⊆ mergeNullCells (P := P) f c₀ ⁻¹' {c₀} := by
    intro x hx
    change f x = c₀ at hx
    change mergeNullCells (P := P) f c₀ x = c₀
    rw [mergeNullCells_apply, hx]
    simp
  exact ne_of_gt ((pos_iff_ne_zero.mpr hc₀).trans_le (measure_mono hsub))

/-- Every fiber that is actually retained by the merged finite partition has
    positive mass.  Unused labels can subsequently be discarded by taking the
    finite range, as in the manuscript's null-cell convention. -/
theorem mergeNullCells_positive_range
    (f : X → C) (c₀ : C) (hc₀ : P (f ⁻¹' {c₀}) ≠ 0) :
    ∀ c ∈ Set.range (mergeNullCells (P := P) f c₀),
      P (mergeNullCells (P := P) f c₀ ⁻¹' {c}) ≠ 0 := by
  intro c hc
  obtain ⟨x, hx⟩ := hc
  by_cases hcc₀ : c = c₀
  · simpa [hcc₀] using mergeNullCells_target_fiber_pos (P := P) f c₀ hc₀
  · have hmass : P (f ⁻¹' {f x}) ≠ 0 := by
      intro hzero
      have htarget : mergeNullCells (P := P) f c₀ x = c₀ := by
        simp [mergeNullCells_apply, hzero]
      exact hcc₀ (hx.symm.trans htarget)
    have hfx : f x = c := by
      simpa [mergeNullCells_apply, hmass] using hx
    have hc : P (f ⁻¹' {c}) ≠ 0 := by simpa [hfx] using hmass
    rw [mergeNullCells_preimage_eq_of_ne (P := P) f c₀ c
      (Ne.symm hcc₀) hc]
    exact hc


/-- Every finite observation has a positive-cell finite relabeling, with
an exact forward label map and an almost-everywhere inverse label map.
Both label maps are defined on the full finite alphabets. -/
theorem exists_positive_finite_partition_equivalent (f : X → C) (hf : Measurable f) :
    ∃ (d : ℕ) (g : X → Option (Fin d)) (_ : Measurable g),
      (∀ b, P (g ⁻¹' {b}) ≠ 0) ∧
      ∃ (r : C → Option (Fin d)) (t : Option (Fin d) → C),
        g = r ∘ f ∧ f =ᵐ[P] t ∘ g := by
  classical
  obtain ⟨c₀, hc₀⟩ := finitePartition_exists_positive_fiber (P := P) f hf
  let F := mergeNullCells (P := P) f c₀
  have hF : Measurable F := mergeNullCells_measurable f c₀ hf
  have hFae : F =ᵐ[P] f := mergeNullCells_ae_eq f c₀
  have hFpos : ∀ c ∈ Set.range F, P (F ⁻¹' {c}) ≠ 0 :=
    mergeNullCells_positive_range f c₀ hc₀
  let V := Set.range F
  letI : Fintype V := Fintype.ofFinite V
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure P
  haveI : Nonempty V := ⟨⟨F (Classical.arbitrary X), Set.mem_range_self _⟩⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
  let e : V ≃ Option (Fin d) :=
    (Fintype.equivFin V).trans ((finCongr hd).trans (finSuccEquiv d))
  let g : X → Option (Fin d) := fun x => e ⟨F x, Set.mem_range_self x⟩
  let t : Option (Fin d) → C := fun b => (e.symm b).val
  let r₀ : C → Option (Fin d) := fun c => if h : c ∈ Set.range F then e ⟨c, h⟩ else none
  let r := r₀ ∘ mergeNullCellsMap (P := P) f c₀
  have htg (x : X) : t (g x) = F x := by simp [t, g]
  have hr (x : X) : r (f x) = g x := by
    change (if h : F x ∈ Set.range F then e ⟨F x, h⟩ else none) = g x
    rw [dite_eq_left (Set.mem_range_self x)]
  have hg : Measurable g := (measurable_of_finite e).comp hF.subtype_mk
  refine ⟨d, g, hg, ?_, r, t, (funext hr).symm, ?_⟩
  · intro b
    have hcell : g ⁻¹' {b} = F ⁻¹' {t b} := by
      ext x
      change g x = b ↔ F x = t b
      constructor
      · intro hx
        rw [← htg x, hx]
      · intro hx
        apply e.symm.injective
        apply Subtype.ext
        change t (g x) = t b
        rw [htg, hx]
    rw [hcell]
    exact hFpos (t b) (e.symm b).property
  · filter_upwards [hFae] with x hx
    exact hx.symm.trans (htg x).symm

end FormalDP

end
