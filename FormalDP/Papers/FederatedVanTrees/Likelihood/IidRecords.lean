import FormalDP.Papers.FederatedVanTrees.Likelihood.LikelihoodTrace
import FormalDP.Papers.FederatedVanTrees.Likelihood.DirectTrace

/-!
# The iid model inside the heterogeneous lower bound

The same one-record reference and density can be used at every index.
The likelihood of the actual public observation therefore stays fixed
when comparing the two information bounds. We keep empty datasets.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData

namespace DominatedFamily

variable {p : ℕ} {ι : Type*} {X : Type*} [MeasurableSpace X] {Θ : Set (E p)}
    (F : DominatedFamily Θ X) (n : ι → ℕ)

/-- Model of the trace subsection, with the original one-record density. -/
def iidRecords : RecordSample Θ (fun i (_ : Fin (n i)) => X) :=
  fun i => DominatedSite.ofRecords (fun _ : Fin (n i) => F)

theorem iidRecords_law (θ : E p) (i : ι) :
    (F.iidRecords n).law θ i = iidLaw (F.law θ) (n i) := rfl

theorem iidRecords_score (θ : E p) (i : ι) (x : Dataset X (n i)) :
    (F.iidRecords n i).gradientSum θ x = ∑ j, F.logGradient θ (x j) := rfl

theorem iidRecords_common (θ : E p) :
    (F.iidRecords n).CommonInformation θ (F.information θ) :=
  fun _ _ => rfl

theorem iidRecords_finite : (F.iidRecords n).HasFiniteInformation :=
  fun i => DominatedSite.ofRecords_finite (fun _ : Fin (n i) => F)

theorem iidRecords_regular {θ : E p} (hr : F.RegularAt θ) :
    (F.iidRecords n).RegularAt θ := by
  letI : IsProbabilityMeasure (F.law θ) := F.probability θ hr.mem
  exact ⟨hr.mem,fun _ _ => hr.memLp.integrable (by norm_num),fun _ _ => hr.centered,
    fun i => DominatedSite.ofRecords_finite_at (fun _ : Fin (n i) => F)
      hr.mem (fun _ => hr.memLp)⟩

/-- If every dataset is empty, the observation law imposes no moment
condition on the unused one-record family. -/
theorem iidRecords_regular_iff {θ : E p} :
    (F.iidRecords n).RegularAt θ ↔ θ ∈ Θ ∧ ((∃ i, 0 < n i) → F.RegularAt θ) := by
  refine ⟨fun h => ⟨h.mem,?_⟩,?_⟩
  · rintro ⟨i,hi⟩
    exact (F.iidRecords n i).regularAt_of_site (F.iidRecords_finite n i) h.mem
      (h.integrable i) (h.centered i) (h.finite i) ⟨0,hi⟩
  · rintro ⟨hθ,h⟩
    letI : IsProbabilityMeasure (F.law θ) := F.probability θ hθ
    have hu (i : ι) (j : Fin (n i)) : F.RegularAt θ :=
      h ⟨i,Nat.zero_lt_of_lt j.isLt⟩
    exact ⟨hθ,fun i j => (hu i j).memLp.integrable (by norm_num),
      fun i j => (hu i j).centered,fun i => DominatedSite.ofRecords_finite_at
        (fun _ : Fin (n i) => F) hθ (fun j => (hu i j).memLp)⟩

theorem iidRecords_information {θ : E p} (hr : (F.iidRecords n).RegularAt θ) (i : ι) :
    (F.iidRecords n i).information θ = (n i : ℝ) • F.information θ :=
  (operatorMatrix p).injective ((F.iidRecords n).common_site_information
    (F.iidRecords_finite n) hr (F.iidRecords_common n θ) i)

variable (π : CompactPrior Θ)

theorem iidRecords_integrable_iff (i : ι) :
    Integrable (fun θ => ‖(F.iidRecords n i).information θ‖) π.law ↔
      Integrable (fun θ => ‖(n i : ℝ) • F.information θ‖) π.law := by
  apply integrable_congr
  filter_upwards [π.ae_interior] with θ hθ
  exact congrArg norm (F.iidRecords_information n
    ((F.iidRecords n).regularAt_of_interior (F.iidRecords_finite n) π.compact.measurableSet hθ) i)

variable [Fintype ι]

theorem iid_assumptionOne {V : Type*} [MeasurableSpace V]
    {K : Kernel ((i : ι) → Dataset X (n i)) V}
    (L : (F.iidRecords n).Likelihood K)
    (hr : ∀ θ ∈ Θ, F.RegularAt θ)
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • F.information θ‖) π.law)
    (hd : ∀ θ ∈ Θ, L.Differentiable θ) (hp : ∀ θ ∈ Θ, L.Projects θ) :
    L.AssumptionOne π :=
  ⟨fun θ hθ => F.iidRecords_regular n (hr θ hθ),
    fun i => (F.iidRecords_integrable_iff n π i).mpr (hi i),hd,hp⟩

/-- The allocation problem has exactly the same feasible families
and values when written with the one-record Fisher operator. -/
theorem iid_value {α : Type*} [CompleteLattice α]
    (hr : ∀ θ ∈ Θ, (F.iidRecords n).RegularAt θ) (ρ : ι → ℝ)
    (loss : Matrix (Fin p) (Fin p) ℝ → α) :
    let R := F.iidRecords n
    let J := fun θ i => operatorMatrix p ((n i : ℝ) • F.information θ)
    (⨅ B, ⨅ _ : IsAllocationOn Θ R.info n ρ B, loss (R.total π B)) =
      ⨅ B, ⨅ _ : IsAllocationOn Θ J n ρ B,
        loss (allocationInformation π.law π.information J B) := by
  intro R J
  have he (θ) (hθ : θ ∈ Θ) : R.info θ = J θ :=
    funext ((F.iidRecords n).common_site_information (F.iidRecords_finite n)
      (hr θ hθ) (F.iidRecords_common n θ))
  refine iInf_congr fun B => ?_
  have hB : IsAllocationOn Θ R.info n ρ B ↔ IsAllocationOn Θ J n ρ B := by
    refine forall_congr' fun i => and_congr_right fun _ =>
      forall_congr' fun θ => forall_congr' fun hθ => ?_
    rw [he θ hθ]
  have ht : R.total π B = allocationInformation π.law π.information J B := by
    unfold RecordSample.total allocationInformation
    apply congrArg (π.information + ·)
    ext i j
    apply integral_congr_ae
    filter_upwards [π.concentrated] with θ hθ
    simp only [allocatedFisher,he θ hθ]
  simp only [hB,ht]

end DominatedFamily
variable {p : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {Θ : Set (E p)} (F : DominatedFamily Θ X) (hρ : ∀ i, 0 ≤ ρ i)
include hρ

namespace IndexedProtocol
variable {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    [StandardBorelSpace G] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)] [∀ t, StandardBorelSpace (A t)]
    (P : IndexedProtocol G (fun i => Dataset X (n i)) H M A)
    (O : PublicObservation G (IndexedBatch M A)) (hs : P.Terminates O)
    (hp : IsRecordPrivate (D := fun i (_ : Fin (n i)) => X) (P.observe O) ρ)
include hs hp
variable (π : CompactPrior Θ) (L : (F.iidRecords n).Likelihood (P.observe O))
    (h : L.AssumptionOne π)

include h in
/-- III.1–III.4 for one given likelihood. All three lower bounds
use the same input distribution and the same public observation. -/
theorem iid_likelihood :
    let b := fun θ => federatedTraceBudget n ρ (F.information θ)
    let J := fun θ i => operatorMatrix p ((n i : ℝ) • F.information θ)
    let W := ⨅ B, ⨅ _ : IsAllocationOn Θ J n ρ B,
      extendedInverseLoss 1 (allocationInformation π.law π.information J B)
    let H := π.information + ∫ θ, L.information θ ∂π.law
    (∀ θ ∈ Θ, Matrix.trace (L.information θ) ≤ b θ) ∧ Integrable b π.law ∧
    ENNReal.ofReal ((p:ℝ)^2 / ((∫ θ, b θ ∂π.law) + π.information.trace)) ≤ W ∧
    W ≤ ENNReal.ofReal (Matrix.trace H⁻¹) ∧
    ∀ f : O.Output → E p, Measurable f → ENNReal.ofReal (Matrix.trace H⁻¹) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (F.law θ) (n i))).bind (P.observe O) ∂π.law := by
  intro b J W H
  obtain ⟨hb,_,hw,hm,hr⟩ := P.likelihood_trace_van_trees O hs hρ hp (F.iidRecords n) π L h
    F.information (Filter.Eventually.of_forall (F.iidRecords_common n))
  have he := F.iid_value n π h.regular ρ (extendedInverseLoss 1)
  exact ⟨fun θ hθ => (P.likelihood_trace_contraction O hs hρ hp (F.iidRecords n) π L h
      hθ (F.iidRecords_common n θ)).1,hb,hw.trans_eq he,he.ge.trans hm,hr⟩

end IndexedProtocol
end FormalDP
end
