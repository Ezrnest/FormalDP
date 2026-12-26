import FormalDP.Privacy.ZCDP

/-!
# Concentrated privacy for ordered input pairs

The relation need not be symmetric or reflexive.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {ρ : ℝ}
    {K : Kernel X Y} {R : X → X → Prop}

/-- The relation can describe record replacement, a graph change or a fixed public context. -/
def IsZCDPKernel (K : Kernel X Y) (R : X → X → Prop) (ρ : ℝ) : Prop :=
  ∀ x y, R x y → ∀ a : RenyiOrder,
    renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * ρ : ℝ)

theorem isZCDPKernel_iff {n : ℕ} (M : Mechanism X Y n) :
    IsZCDPKernel M.kernel Adjacent ρ ↔ IsZCDP M ρ := Iff.rfl

theorem IsZCDPKernel.mono (h : IsZCDPKernel K R ρ) {R' : X → X → Prop} {σ : ℝ}
    (hR : ∀ x y, R' x y → R x y) (hρ : ρ ≤ σ) : IsZCDPKernel K R' σ := by
  intro x y hxy a
  exact (h x y (hR x y hxy) a).trans (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left hρ (zero_le_one.trans a.property.le)))

theorem IsZCDPKernel.comap (h : IsZCDPKernel K R ρ) {S : Z → Z → Prop}
    (f : Z → X) (hf : Measurable f) (hs : ∀ u v, S u v → R (f u) (f v)) :
    IsZCDPKernel (K.comap f hf) S ρ :=
  fun u v huv => h _ _ (hs u v huv)

variable [IsMarkovKernel K]

theorem IsZCDPKernel.postprocess (h : IsZCDPKernel K R ρ) {f : Y → Z} (hf : Measurable f) :
    IsZCDPKernel (K.map f) R ρ := by
  intro x y hxy a
  rw [Kernel.map_apply K hf, Kernel.map_apply K hf]
  exact (renyiDivergence_map_le a _ _ f hf).trans (h x y hxy a)

theorem IsZCDPKernel.postprocessKernel (h : IsZCDPKernel K R ρ)
    (L : Kernel Y Z) [IsMarkovKernel L] : IsZCDPKernel (L ∘ₖ K) R ρ := by
  intro x y hxy a
  rw [Kernel.comp_apply, Kernel.comp_apply]
  exact (renyiDivergence_kernel_le a _ _ L).trans (h x y hxy a)

theorem IsZCDPKernel.absolutelyContinuous (h : IsZCDPKernel K R ρ) {x y : X} (hxy : R x y) :
    K x ≪ K y :=
  ((renyiDivergence_le_iff_ac_integral _ _ _ _).mp (h x y hxy ⟨2, by norm_num⟩)).1

/-- A deterministic preprocessing step may erase the change. -/
theorem IsZCDPKernel.comap_of_eq_or (h : IsZCDPKernel K R ρ) (hρ : 0 ≤ ρ)
    {S : Z → Z → Prop} (f : Z → X) (hf : Measurable f)
    (hs : ∀ u v, S u v → f u = f v ∨ R (f u) (f v)) :
    IsZCDPKernel (K.comap f hf) S ρ := by
  intro u v huv a
  change renyiDivergence a (K (f u)) (K (f v)) ≤ _
  rcases hs u v huv with he | hr
  · rw [he, renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (zero_le_one.trans a.property.le) hρ)
  · exact h _ _ hr a

end FormalDP
end
