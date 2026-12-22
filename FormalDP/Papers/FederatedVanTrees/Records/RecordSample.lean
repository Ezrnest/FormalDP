import FormalDP.Statistics.DensityModels.SiteEncoding
import FormalDP.PrivateStatistics.RecordTranscript
import FormalDP.Papers.FederatedVanTrees.Sites.SiteSample

/-!
# Federated experiments on individual record spaces

The observation Yᵢⱼ may have its own space as well as its own law.
For each site use the actual second moment of its gradient sum. The
budget and the allocation constraints are kept pointwise on the full
parameter set, including the boundary.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData

/-- The heterogeneous independent client model of Section III. -/
abbrev RecordSample {p : ℕ} {ι : Type*} {n : ι → ℕ} (Θ : Set (E p))
    (D : (i : ι) → Fin (n i) → Type*) [∀ i j, MeasurableSpace (D i j)] :=
  (i : ι) → DominatedSite Θ (D i)

namespace RecordSample

variable {p d : ℕ} {ι : Type*} {n : ι → ℕ} {D : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] {Θ : Set (E p)} {ρ : ι → ℝ}
    (F : RecordSample Θ D)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ

def law (θ : E p) (i : ι) : Measure (∀ j, D i j) := (F i).law θ

def info (θ : E p) (i : ι) := operatorMatrix p ((F i).information θ)

def HasFiniteInformation : Prop := ∀ i, (F i).HasFiniteInformation

theorem probability {θ : E p} (hθ : θ ∈ Θ) (i : ι) : IsProbabilityMeasure (F.law θ i) := by
  letI (j : Fin (n i)) : IsProbabilityMeasure ((F i).recordLaw θ j) :=
    (F i).probability j θ hθ
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi ((F i).recordLaw θ)))

include F in
theorem nonempty (hΘ : Θ.Nonempty) (i : ι) (j : Fin (n i)) : Nonempty (D i j) := by
  obtain ⟨θ,hθ⟩ := hΘ
  letI : IsProbabilityMeasure ((F i).recordLaw θ j) := (F i).probability j θ hθ
  exact nonempty_of_isProbabilityMeasure ((F i).recordLaw θ j)

/-- Assumption 1 at a specified point, with the identities from (ii)
retained explicitly for boundary points. -/
structure RegularAt (θ : E p) : Prop where
  mem : θ ∈ Θ
  integrable : ∀ i j, Integrable ((F i).recordGradient θ j) ((F i).recordLaw θ j)
  centered : ∀ i j, ∫ y, (F i).recordGradient θ j y ∂(F i).recordLaw θ j = 0
  finite : ∀ i, FiniteFisher (F.law θ i) ((F i).gradientSum θ)

theorem regularAt_of_interior (h : F.HasFiniteInformation)
    (hΘ : MeasurableSet Θ) {θ : E p} (hθ : θ ∈ interior Θ) : F.RegularAt θ := by
  letI (i) (j) : IsProbabilityMeasure ((F i).recordLaw θ j) :=
    (F i).probability j θ (interior_subset hθ)
  exact ⟨interior_subset hθ, fun i j => ((F i).record_memLp hθ (h i θ hθ) j).integrable
      (by norm_num),
    fun i j => (((F i).record (h i) j).regularAt_of_interior hΘ hθ).centered, fun i => h i θ hθ⟩

theorem info_eq_sum (h : F.HasFiniteInformation) {θ : E p} (hr : F.RegularAt θ) (i : ι) :
    F.info θ i = ∑ j, operatorMatrix p (((F i).record (h i) j).information θ) := by
  rw [info, (F i).information_eq_sum_at (h i)
    ((F i).regularAt_of_site (h i) hr.mem (hr.integrable i) (hr.centered i) (hr.finite i)),
    map_sum]

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableEq (X i)]
    (e : ∀ i j, MeasurableEncoding (D i j) (X i))

def encode : SiteSample Θ X n := fun i => (F i).encode (e i)

theorem encode_info {θ : E p} (hθ : θ ∈ Θ) : (F.encode e).info θ = F.info θ :=
  funext fun i => congrArg (operatorMatrix p) ((F i).encode_information (e i) hθ)

theorem encode_finite : (F.encode e).HasFiniteInformation ↔ F.HasFiniteInformation :=
  forall_congr' fun i => (F i).encode_hasFiniteInformation (e i)

theorem encode_regular {θ : E p} : (F.encode e).RegularAt θ ↔ F.RegularAt θ := by
  constructor
  · intro h
    exact ⟨h.mem, fun i j => ((F i).encode_integrable_iff (e i) θ j).mp (h.integrable i j),
      fun i j => ((F i).encode_mean (e i) θ j).symm.trans (h.centered i j),
      fun i => ((F i).encode_finite_iff (e i) h.mem).mp (h.finite i)⟩
  · intro h
    exact ⟨h.mem, fun i j => ((F i).encode_integrable_iff (e i) θ j).mpr (h.integrable i j),
      fun i j => ((F i).encode_mean (e i) θ j).trans (h.centered i j),
      fun i => ((F i).encode_finite_iff (e i) h.mem).mpr (h.finite i)⟩

/-- The same decision variable is feasible in both problems, even at
a parameter where the rank drops. -/
theorem encode_feasible_iff (B : Alloc) :
    IsAllocationOn Θ (F.encode e).info n ρ B ↔ IsAllocationOn Θ F.info n ρ B := by
  apply forall_congr'
  intro i
  apply and_congr_right
  intro _
  refine forall_congr' fun θ => forall_congr' fun hθ => ?_
  rw [F.encode_info e hθ]

variable (π : CompactPrior Θ)

theorem encode_integrable (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law) (i : ι) :
    Integrable (fun θ => ‖(F.encode e i).information θ‖) π.law := by
  refine (hi i).congr ?_
  filter_upwards [π.ae_interior] with θ hθ
  exact congrArg norm ((F i).encode_information (e i) (interior_subset hθ)).symm

variable [Fintype ι]

def total (B : Alloc) := allocationInformation π.law π.information F.info B

theorem encode_total (B : Alloc) : (F.encode e).total π B = F.total π B := by
  unfold SiteSample.total total allocationInformation
  congr 1
  ext i j
  apply integral_congr_ae
  filter_upwards [π.ae_interior] with θ hθ
  simp only [allocatedFisher, F.encode_info e (interior_subset hθ)]

/-- Any loss, including extended-real criteria, has the same value. -/
theorem encode_value {α : Type*} [CompleteLattice α] (loss : Mat → α) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ (F.encode e).info n ρ B, loss ((F.encode e).total π B)) =
      ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, loss (F.total π B) := by
  simp only [F.encode_feasible_iff, F.encode_total]

variable [∀ i j, StandardBorelSpace (D i j)]

omit [Fintype ι] in
/-- Well-defined even if some sites have no observations. -/
def code (hΘ : Θ.Nonempty) (i : ι) (j : Fin (n i)) : MeasurableEncoding (D i j) ℝ :=
  letI := F.nonempty hΘ i j
  MeasurableEncoding.real (D i j)

def asReal (hΘ : Θ.Nonempty) := F.encode (F.code hΘ)

end RecordSample
end FormalDP
end
