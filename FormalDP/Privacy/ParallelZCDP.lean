import FormalDP.Privacy.KernelZCDP
import FormalDP.Privacy.RenyiComposition
import FormalDP.Probability.IndependentRecords
import FormalDP.Privacy.RenyiProduct

/-!
# Parallel composition and state updates on disjoint inputs

For a fixed adjacent pair the affected release may depend on the pair.
For sequential updates, the same stage must cover all possible histories.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {R : X → X → Prop} {ρ : ℝ}

section Product
variable {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]

variable (K : ∀ i, Kernel X (D i)) [∀ i, IsMarkovKernel (K i)]

/-- Releases are independent conditionally on the common input. -/
def independentReleases : Kernel X (∀ i, D i) where
  toFun x := Measure.pi fun i => K i x
  measurable' := measurable_pi_probability (fun x i => K i x) (fun i => (K i).measurable)

theorem independentReleases_apply (x : X) :
    independentReleases K x = Measure.pi (fun i => K i x) := rfl

instance : IsMarkovKernel (independentReleases K) where
  isProbabilityMeasure x := by rw [independentReleases_apply]; infer_instance

/-- The marginal identity survives mixing over the common input. -/
theorem independentReleases_marginal (μ : Measure X) (i : ι) :
    (μ.bind (independentReleases K)).map (fun z => z i) = μ.bind (K i) := by
  rw [Measure.map_bind (independentReleases K).aemeasurable (measurable_pi_apply i).aemeasurable]
  exact congrArg (Measure.bind μ) (funext fun x => (measurePreserving_eval (fun j => K j x) i).map_eq)

/-- Only coordinates in a pair-dependent set incur privacy cost. -/
theorem IsZCDPKernel.product_of_support {b : ι → ℝ}
    (hp : ∀ i, IsZCDPKernel (K i) R (b i))
    (hs : ∀ x y, R x y → ∃ S : Finset ι, (∑ i ∈ S, b i) ≤ ρ ∧ ∀ i ∉ S, K i x = K i y) :
    IsZCDPKernel (independentReleases K) R ρ := by
  classical
  intro x y hxy a
  obtain ⟨S, hb, he⟩ := hs x y hxy
  rw [independentReleases_apply, independentReleases_apply]
  let c := fun i => if i ∈ S then (a : ℝ) * b i else 0
  refine (renyiDivergence_fintype_le a _ _ c ?_).trans (EReal.coe_le_coe_iff.mpr ?_)
  · intro i
    by_cases hi : i ∈ S
    · simpa only [c, hi, ite_true] using hp i x y hxy a
    · simp [c, hi, he i hi, renyiDivergence_self]
  · simpa only [c, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left hb (zero_le_one.trans a.property.le)

/-- Parallel composition includes the empty product and unchanged pairs. -/
theorem IsZCDPKernel.parallel (hρ : 0 ≤ ρ) (hp : ∀ i, IsZCDPKernel (K i) R ρ)
    (hs : ∀ x y, R x y → (∀ i, K i x = K i y) ∨ ∃ k, ∀ i, i ≠ k → K i x = K i y) :
    IsZCDPKernel (independentReleases K) R ρ := by
  classical
  apply IsZCDPKernel.product_of_support K hp
  intro x y hxy
  rcases hs x y hxy with he | ⟨k,hk⟩
  · exact ⟨∅, by simpa using hρ, fun i _ => he i⟩
  · exact ⟨{k}, by simp, fun i hi => hk i (by simpa using hi)⟩

end Product

namespace PrivateChain
variable {ι S : Type*} [MeasurableSpace S] (K : ι → Kernel (X × S) S)
    [∀ i, IsMarkovKernel (K i)] (init : S)

/-- The last update is at the head of the list. The state may contain the entire history. -/
def run : List ι → Kernel X S
  | [] => Kernel.const _ (Measure.dirac init)
  | i :: is => K i ∘ₖ (Kernel.id ×ₖ run is)

instance (is : List ι) : IsMarkovKernel (run K init is) := by
  induction is with
  | nil => rw [run]; infer_instance
  | cons i is ih => rw [run]; infer_instance

theorem run_cons (i : ι) (is : List ι) (x : X) :
    run K init (i :: is) x = (run K init is x).bind (fun s => K i (x,s)) := by
  rw [run, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.bind_map measurable_prodMk_left.aemeasurable (K i).aemeasurable]

theorem run_congr (is : List ι) {x y : X} (h : ∀ i ∈ is, ∀ s, K i (x,s) = K i (y,s)) :
    run K init is x = run K init is y := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp h
    rw [run_cons, run_cons, ih ht, funext hi]

/-- Given any adjacent pair, at most one update can distinguish the inputs
at a fixed state. Later updates may depend on earlier releases. -/
theorem run_private (is : List ι) (hρ : 0 ≤ ρ)
    (hp : ∀ i ∈ is, ∀ s : S, IsZCDPKernel ((K i).comap (fun x => (x,s)) (by fun_prop)) R ρ)
    (hd : is.Pairwise fun i j => ∀ x y, R x y →
      (∀ s, K i (x,s) = K i (y,s)) ∨ (∀ s, K j (x,s) = K j (y,s))) :
    IsZCDPKernel (run K init is) R ρ := by
  intro x y hxy a
  induction is with
  | nil =>
    rw [run, Kernel.const_apply, Kernel.const_apply, renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (zero_le_one.trans a.property.le) hρ)
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp hp
    obtain ⟨hd, hs⟩ := List.pairwise_cons.mp hd
    rw [run_cons, run_cons]
    let L := fun z : X => (K i).comap (fun s => (z,s)) (measurable_const.prodMk measurable_id)
    by_cases he : ∀ s, K i (x,s) = K i (y,s)
    · rw [funext he]
      exact (renyiDivergence_kernel_le a _ _ (L y)).trans (ih ht hs)
    · rw [run_congr K init is (x := x) (y := y) (fun j hj => (hd j hj x y hxy).resolve_left he)]
      exact renyiDivergence_mixture_le a (run K init is y) (L x) (L y) _
        (fun s => hi s x y hxy a)

end PrivateChain
end FormalDP
end
