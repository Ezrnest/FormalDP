import FormalDP.PrivateStatistics.RecordTranscript
import FormalDP.Privacy.GroupPrivacy

/-!
# Sample replacements and whole-client replacements in Definition II.2

The two adjacency relations agree when each client has at most one
record. At arbitrary sizes the stronger whole-client guarantee still
implies the sample guarantee. The reverse implication uses the square
of the number of records that can change.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {ι W : Type*} [MeasurableSpace W] {n : ι → ℕ} {ρ : ι → ℝ}
    {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    {K : Kernel (RecordData D) W}

/-- The fixed-size replacement version of client-level privacy.
All records of the selected client may be replaced at once. -/
def IsClientPrivate {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (K : Kernel (∀ i, X i) W) (ρ : ι → ℝ) : Prop :=
  ∀ i (x y : ∀ i, X i), x i ≠ y i → (∀ j, j ≠ i → x j = y j) →
    ∀ a : RenyiOrder, renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * ρ i : ℝ)

theorem IsClientPrivate.record (h : IsClientPrivate K ρ) : IsRecordPrivate K ρ := by
  rintro i x y ⟨j,hj,_⟩ he
  exact h i x y (fun e => hj (congrFun e j)) he

theorem clientPrivate_iff_record (hn : ∀ i, n i ≤ 1) :
    IsClientPrivate K ρ ↔ IsRecordPrivate K ρ := by
  refine ⟨IsClientPrivate.record,?_⟩
  intro h i x y hne he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  refine h i x y ⟨j,hj,fun k hk => False.elim (hk ?_)⟩ he
  have := hn i
  exact Fin.ext (by omega)

variable [IsMarkovKernel K]

/-- At one client, the subset of replaced records can be specified. -/
theorem IsRecordPrivate.group_on (h : IsRecordPrivate K ρ) (hρ : ∀ i, 0 ≤ ρ i)
    (i : ι) (x y : RecordData D) (he : ∀ j, j ≠ i → x j = y j)
    (S : Finset (Fin (n i))) (hs : ∀ j ∉ S, x i j = y i j) (a : RenyiOrder) :
    renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * ((S.card : ℝ)^2 * ρ i) : ℝ) := by
  classical
  let f := Function.update x i
  have hx : f (x i) = x := Function.update_eq_self _ _
  have hy : f (y i) = y := by
    funext j
    by_cases hj : j = i
    · subst j
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne hj _ _).trans (he j hj)
  have ht := zcdp_coordinates (fun z => K (f z)) (fun _ => Real.sqrt (ρ i))
    (fun _ => Real.sqrt_nonneg _) (fun j u v hj hv b => by
      rw [Real.sq_sqrt (hρ i)]
      apply h i (f u) (f v)
      · simpa only [f,Function.update_self] using (show RecordAdjacent u v from ⟨j,hj,hv⟩)
      · intro l hl
        simp [f,hl]) (x i) (y i) S hs a
  simpa only [hx,hy,Finset.sum_const,nsmul_eq_mul,mul_pow,Real.sq_sqrt (hρ i)] using ht

theorem IsRecordPrivate.client (h : IsRecordPrivate K ρ) (hρ : ∀ i, 0 ≤ ρ i) :
    IsClientPrivate K (fun i => (n i : ℝ)^2 * ρ i) := by
  intro i x y _ he a
  simpa using h.group_on hρ i x y he Finset.univ (by simp) a

/-- Simultaneous replacements at many sites, counting only records
that may have changed, in the original possibly heterogeneous spaces. -/
theorem IsRecordPrivate.group [Fintype ι] (h : IsRecordPrivate K ρ) (hρ : ∀ i, 0 ≤ ρ i)
    (x y : RecordData D) (S : ∀ i, Finset (Fin (n i))) (hs : ∀ i j, j ∉ S i → x i j = y i j)
    (a : RenyiOrder) :
    renyiDivergence a (K x) (K y) ≤
      ((a : ℝ) * (∑ i, ((S i).card : ℝ) * Real.sqrt (ρ i))^2 : ℝ) := by
  let mask (z : RecordData D) : RecordData D :=
    fun i j => if j ∈ S i then z i j else x i j
  have hx : mask x = x := by simp [mask]
  have hy : mask y = y := by
    funext i j
    by_cases hj : j ∈ S i
    · simp [mask,hj]
    · simp [mask,hj,hs i j hj]
  have ht := zcdp_coordinates (fun z => K (mask z))
    (fun i => ((S i).card : ℝ) * Real.sqrt (ρ i)) (fun _ => by positivity)
    (fun i u v _ he b => by
      rw [mul_pow,Real.sq_sqrt (hρ i)]
      apply h.group_on hρ i (mask u) (mask v) _ (S i)
      · intro j hj
        simp [mask,hj]
      · intro j hj
        simp [mask,he j hj]) x y Finset.univ (by simp) a
  simpa only [hx,hy] using ht

end FormalDP
end
