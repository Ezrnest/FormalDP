import FormalDP.Privacy.KernelZCDP
import FormalDP.Privacy.RenyiComposition
import FormalDP.Probability.IndependentRecords

/-!
# Replacement privacy for heterogeneous records

Each record may have its own measurable space. A site has its own
budget and differs in exactly one record, with all other sites fixed.
The definitions apply to arbitrary output kernels without a protocol model.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

/-- The entire data tuple in the heterogeneous model. -/
abbrev RecordData {ι : Type*} {n : ι → ℕ} (D : (i : ι) → Fin (n i) → Type*) :=
  (i : ι) → (j : Fin (n i)) → D i j

def RecordAdjacent {m : ℕ} {A : Fin m → Type*} (x y : ∀ j, A j) : Prop :=
  ∃ j, x j ≠ y j ∧ ∀ k, k ≠ j → x k = y k

section Sample
variable {m : ℕ} {D : Fin m → Type*} [∀ j, MeasurableSpace (D j)]
    {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {b : ℝ}

omit [∀ j, MeasurableSpace (D j)] in
theorem RecordAdjacent.symm {x y : ∀ j, D j} (h : RecordAdjacent x y) :
    RecordAdjacent y x := by
  obtain ⟨j,hj,he⟩ := h
  exact ⟨j,Ne.symm hj,fun k hk => (he k hk).symm⟩

/-- One ordered replacement of one record, allowing its type to depend on its index. -/
def IsSampleZCDP (K : Kernel (∀ j, D j) W) (b : ℝ) : Prop :=
  IsZCDPKernel K RecordAdjacent b

theorem isSampleZCDP_iff (M : Mechanism X W m) :
    IsSampleZCDP (D := fun _ : Fin m => X) M.kernel b ↔ IsZCDP M b := Iff.rfl

end Sample

section SampleKernel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {D : Fin n → Type*} [∀ j, MeasurableSpace (D j)] {ρ : ℝ}
    {K : Kernel (∀ j, D j) Y}

theorem isSampleZCDP_iff_kernel :
    IsSampleZCDP K ρ ↔ IsZCDPKernel K RecordAdjacent ρ := Iff.rfl

variable [IsMarkovKernel K]

theorem IsSampleZCDP.postprocess (h : IsSampleZCDP K ρ) {f : Y → X} (hf : Measurable f) :
    IsSampleZCDP (K.map f) ρ :=
  (isSampleZCDP_iff_kernel.mp h).postprocess hf

end SampleKernel

section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- Sample-level zCDP for a product of possibly different record spaces.
A replacement changes just the selected coordinate. -/
def IsProductZCDP {ι : Type*} [DecidableEq ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (K : Kernel ((i : ι) → D i) Y) (ρ : ℝ) : Prop :=
  ∀ (i : ι) (x : ∀ j, D j) (u v : D i), u ≠ v → ∀ a : RenyiOrder,
    renyiDivergence a (K (Function.update x i u)) (K (Function.update x i v)) ≤
      ((a : ℝ) * ρ : ℝ)

/-- The replacement form in Lemma A.2 is exactly Definition II.1
without auxiliary input. No comparison at an identical input is needed. -/
theorem isProductZCDP_iff_sample {D : Fin n → Type*} [∀ i, MeasurableSpace (D i)]
    {K : Kernel ((i : Fin n) → D i) Y} {ρ : ℝ} :
    IsProductZCDP K ρ ↔ IsSampleZCDP K ρ := by
  constructor
  · intro h x y hxy a
    obtain ⟨i,hi,he⟩ := hxy
    have hu : Function.update x i (y i) = y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      rw [Function.update_of_ne hj, he j hj]
    simpa only [hu, Function.update_eq_self] using h i x (x i) (y i) hi a
  · intro h i x u v hne a
    exact h _ _ ⟨i, by simpa using hne, fun j hj => by simp only [Function.update_of_ne hj]⟩ a

theorem IsZCDP.toProductZCDP {M : Mechanism X Y n} {ρ : ℝ} (hM : IsZCDP M ρ) :
    IsProductZCDP (D := fun _ : Fin n => X) M.kernel ρ :=
  isProductZCDP_iff_sample.mpr ((isSampleZCDP_iff M).mpr hM)

variable {ι : Type*} [DecidableEq ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    {K : Kernel ((i : ι) → D i) Y} [IsMarkovKernel K] {ρ : ℝ}

/-- Fix the same background for both replacements. A nonnegative budget also
covers the case where the two record values coincide. -/
theorem IsProductZCDP.recordContext_renyi (hK : IsProductZCDP K ρ) (hρ : 0 ≤ ρ)
    (i : ι) (a : RenyiOrder) (u v : D i) (S : ∀ j, D j) :
    renyiDivergence a (recordContextKernel K i (u, S)) (recordContextKernel K i (v, S)) ≤
      ((a : ℝ) * ρ : ℝ) := by
  by_cases huv : u = v
  · rw [huv, renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (zero_le_one.trans a.property.le) hρ)
  · exact hK i S u v huv a

/-- A common random background preserves the bound at every Rényi order.
The background need not be a product law. -/
theorem IsProductZCDP.averagedRecord_renyi (hK : IsProductZCDP K ρ) (hρ : 0 ≤ ρ)
    (i : ι) (π : Measure (∀ j, D j)) [IsProbabilityMeasure π] (a : RenyiOrder) (u v : D i) :
    renyiDivergence a (averagedKernel (recordContextKernel K i) π u)
      (averagedKernel (recordContextKernel K i) π v) ≤ ((a : ℝ) * ρ : ℝ) :=
  averagedKernel_renyi_le (recordContextKernel K i) π a ((a : ℝ) * ρ)
    (hK.recordContext_renyi hρ i a) u v

end Product

section Federation
variable {ι W : Type*} [MeasurableSpace W] {n : ι → ℕ} {ρ σ : ι → ℝ}
    {D Y : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] [∀ i j, MeasurableSpace (Y i j)]

/-- The actual ordered-pair Rényi inequalities in Definition II.2. -/
def IsRecordPrivate (K : Kernel (RecordData D) W) (ρ : ι → ℝ) : Prop :=
  ∀ i (x y : RecordData D), RecordAdjacent (x i) (y i) → (∀ j, j ≠ i → x j = y j) →
    ∀ a : RenyiOrder, renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * ρ i : ℝ)

/-- A single replacement at a designated site, with the remaining sites unchanged. -/
def RecordAdjacentAt (i : ι) (x y : RecordData D) : Prop :=
  RecordAdjacent (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

theorem isRecordPrivate_iff_kernel {K : Kernel (RecordData D) W} :
    IsRecordPrivate K ρ ↔ ∀ i, IsZCDPKernel K (RecordAdjacentAt (D := D) i) (ρ i) :=
  ⟨fun h i x y hxy => h i x y hxy.1 hxy.2, fun h i x y ha hb => h i x y ⟨ha, hb⟩⟩

theorem IsRecordPrivate.mono {K : Kernel (RecordData D) W}
    (h : IsRecordPrivate K ρ) (hρ : ∀ i, ρ i ≤ σ i) : IsRecordPrivate K σ :=
  isRecordPrivate_iff_kernel.mpr fun i =>
    (isRecordPrivate_iff_kernel.mp h i).mono (fun _ _ hxy => hxy) (hρ i)

def mapRecords (f : ∀ i j, Y i j → D i j) (x : RecordData Y) : RecordData D :=
  fun i j => f i j (x i j)

theorem measurable_mapRecords {f : ∀ i j, Y i j → D i j} (hf : ∀ i j, Measurable (f i j)) :
    Measurable (mapRecords f) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (hf i j).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

variable {K : Kernel (RecordData D) W} [IsMarkovKernel K]

/-- Local maps may collapse the differing pair to equal records.
Reflexivity uses precisely the nonnegative-budget hypothesis. -/
theorem IsRecordPrivate.preprocess (h : IsRecordPrivate K ρ) (hρ : ∀ i, 0 ≤ ρ i)
    (f : ∀ i j, Y i j → D i j) (hf : ∀ i j, Measurable (f i j)) :
    IsRecordPrivate (K.comap (mapRecords f) (measurable_mapRecords hf)) ρ := by
  refine isRecordPrivate_iff_kernel.mpr fun i =>
    (isRecordPrivate_iff_kernel.mp h i).comap_of_eq_or (hρ i) _ _ ?_
  rintro x y ⟨⟨j, _, he⟩, hrest⟩
  have hh (l) (hl : l ≠ i) : mapRecords f x l = mapRecords f y l := by
    funext k
    simp only [mapRecords, hrest l hl]
  by_cases hx : f i j (x i j) = f i j (y i j)
  · left
    funext l
    by_cases hl : l = i
    · subst l
      funext k
      by_cases hk : k = j
      · subst k
        exact hx
      · simp only [mapRecords, he k hk]
    · exact hh l hl
  exact Or.inr ⟨⟨j, hx, fun k hk => congrArg (f i k) (he k hk)⟩, hh⟩

end Federation
end FormalDP
end
