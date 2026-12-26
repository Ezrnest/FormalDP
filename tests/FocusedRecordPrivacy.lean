import FormalDP.Privacy.ClientPrivacy

/-! Heterogeneous record privacy without any protocol or posterior assumptions. -/

open FormalDP ProbabilityTheory MeasureTheory

variable {ι W : Type*} [MeasurableSpace W] {n : ι → ℕ} {ρ : ι → ℝ}
    {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    {K : Kernel (RecordData D) W}

example : IsRecordPrivate K ρ ↔ ∀ i, IsZCDPKernel K (RecordAdjacentAt (D := D) i) (ρ i) :=
  isRecordPrivate_iff_kernel

example [IsMarkovKernel K] (h : ∀ i, IsZCDPKernel K (RecordAdjacentAt (D := D) i) (ρ i))
    (hρ : ∀ i, 0 ≤ ρ i) : IsClientPrivate K (fun i => (n i : ℝ)^2 * ρ i) :=
  (isRecordPrivate_iff_kernel.mpr h).client hρ

-- Empty sites reveal no records under whole-client replacement.
example {E : ι → Fin 0 → Type*} [∀ i j, MeasurableSpace (E i j)]
    (A : Kernel (RecordData (n := fun _ => 0) E) W) : IsClientPrivate A (fun _ => 0) := by
  apply (clientPrivate_iff_record (D := E) (n := fun _ => 0) (fun _ => Nat.zero_le _)).mpr
  rintro i x y ⟨j, _⟩
  exact Fin.elim0 j

example (w : W) : IsRecordPrivate (Kernel.const (RecordData D) (Measure.dirac w)) (fun _ => 0) := by
  intro i x y _ _ a
  simp [renyiDivergence_self]
