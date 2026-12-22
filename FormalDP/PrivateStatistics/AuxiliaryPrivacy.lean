import FormalDP.PrivateStatistics.RecordTranscript
import FormalDP.Privacy.PathwiseComposition

/-!
# Sample privacy with auxiliary inputs

Definition II.1 fixes the auxiliary value before comparing the two
output laws. For Definition II.2 that value can be the entire data
tuple, with the selected site overwritten by its own sample.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

section Sample
variable {m : ℕ} {D : Fin m → Type*} [∀ j, MeasurableSpace (D j)]
    {X H W : Type*} [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace W]
    {b : ℝ}

omit [∀ j, MeasurableSpace (D j)] in
theorem RecordAdjacent.symm {x y : ∀ j, D j} (h : RecordAdjacent x y) :
    RecordAdjacent y x := by
  obtain ⟨j,hj,he⟩ := h
  exact ⟨j,Ne.symm hj,fun k hk => (he k hk).symm⟩

/-- One ordered replacement of one record, allowing its type to depend on its index. -/
def IsSampleZCDP (K : Kernel (∀ j, D j) W) (b : ℝ) : Prop :=
  ∀ x y, RecordAdjacent x y → ∀ a : RenyiOrder,
    renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * b : ℝ)

theorem isSampleZCDP_iff (M : Mechanism X W m) :
    IsSampleZCDP (D := fun _ : Fin m => X) M.kernel b ↔ IsZCDP M b := Iff.rfl

/-- `def:zcdp` (II.1). All auxiliary inputs are covered, including those
outside the support of any chosen history law. -/
def IsAuxiliaryZCDP (K : Kernel ((∀ j, D j) × H) W) (b : ℝ) : Prop :=
  ∀ h : H, IsSampleZCDP (D := D) (K.comap (fun d => (d,h)) (by fun_prop)) b

theorem isAuxiliaryZCDP_iff (K : Kernel (Dataset X m × H) W) [IsMarkovKernel K] :
    IsAuxiliaryZCDP (D := fun _ : Fin m => X) K b ↔
      ∀ h : H, IsZCDP (mechanismAtHistory K h) b := Iff.rfl

variable {K : Kernel ((∀ j, D j) × H) W} [IsMarkovKernel K]

/-- An independent public seed can be retained in the output.
For this implication a bound at almost every seed suffices. -/
theorem isSampleZCDP_retain (μ : Measure H) [IsProbabilityMeasure μ]
    (h : ∀ᵐ r ∂μ, IsSampleZCDP (D := D) (K.comap (fun d => (d,r)) (by fun_prop)) b) :
    IsSampleZCDP (D := D) (Kernel.const _ μ ⊗ₖ K) b := by
  have he (d : ∀ j, D j) : (Kernel.const _ μ ⊗ₖ K) d =
      μ ⊗ₘ K.comap (fun r => (d,r)) (by fun_prop) := by
    apply Measure.ext
    intro B hB
    rw [Kernel.compProd_apply hB, Measure.compProd_apply hB]
    rfl
  intro x y hxy a
  rw [he, he]
  have hb : renyiDivergence a μ μ ≤ ((0 : ℝ) : EReal) := by simp [renyiDivergence_self]
  simpa only [zero_add] using renyiDivergence_joint_ae_le a μ μ
    Measure.AbsolutelyContinuous.rfl (K.comap (fun r => (x,r)) (by fun_prop))
    (K.comap (fun r => (y,r)) (by fun_prop)) 0 ((a : ℝ) * b) hb
    (h.mono fun _ hr => hr x y hxy a)

theorem IsAuxiliaryZCDP.retain (h : IsAuxiliaryZCDP K b)
    (μ : Measure H) [IsProbabilityMeasure μ] :
    IsSampleZCDP (D := D) (Kernel.const _ μ ⊗ₖ K) b :=
  isSampleZCDP_retain μ (Filter.Eventually.of_forall h)

theorem IsAuxiliaryZCDP.average (h : IsAuxiliaryZCDP K b)
    (μ : Measure H) [IsProbabilityMeasure μ] :
    IsSampleZCDP (D := D) (averagedKernel K μ) b := by
  intro x y hxy a
  rw [averagedKernel, Kernel.map_apply _ measurable_snd, Kernel.map_apply _ measurable_snd]
  exact (renyiDivergence_map_le a _ _ _ measurable_snd).trans (h.retain μ x y hxy a)

end Sample

section Federation
variable {ι W : Type*} [MeasurableSpace W] {n : ι → ℕ} {ρ σ : ι → ℝ}
    {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    {K : Kernel (RecordData D) W}

theorem IsRecordPrivate.mono (h : IsRecordPrivate K ρ) (hρ : ∀ i, ρ i ≤ σ i) :
    IsRecordPrivate K σ := by
  intro i x y hi hxy a
  exact (h i x y hi hxy a).trans (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left (hρ i) (zero_le_one.trans a.property.le)))

variable [DecidableEq ι]

theorem IsRecordPrivate.auxiliary (h : IsRecordPrivate K ρ) (i : ι) :
    IsAuxiliaryZCDP (D := D i) (recordContextKernel K i) (ρ i) := by
  intro r x y hxy a
  exact h i (Function.update r i x) (Function.update r i y)
    (by simpa using hxy) (fun j hj => by simp only [Function.update_of_ne hj]) a

/-- Definition II.2 is equivalent to II.1 at every site with the
remaining records held fixed. This also covers zero record counts. -/
theorem isRecordPrivate_iff_auxiliary :
    IsRecordPrivate K ρ ↔ ∀ i, IsAuxiliaryZCDP (D := D i) (recordContextKernel K i) (ρ i) := by
  refine ⟨fun h => h.auxiliary, ?_⟩
  intro h i x y hi hxy a
  have he : Function.update x i (y i) = y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    rw [Function.update_of_ne hj, hxy j hj]
  have hb := h i x _ _ hi a
  change renyiDivergence a (K (Function.update x i (x i))) (K (Function.update x i (y i))) ≤ _ at hb
  rwa [he, Function.update_eq_self] at hb

/-- The other inputs can have any joint law independent of the selected sample. -/
theorem IsRecordPrivate.site_private [IsMarkovKernel K] (h : IsRecordPrivate K ρ) (i : ι)
    (μ : Measure (RecordData D)) [IsProbabilityMeasure μ] :
    IsSampleZCDP (D := D i) (averagedKernel (recordContextKernel K i) μ) (ρ i) :=
  (h.auxiliary i).average μ

end Federation
end FormalDP
end
