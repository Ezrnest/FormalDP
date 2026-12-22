import FormalDP.Papers.FederatedVanTrees.Allocation.ExactDual

/-!
# Information allocations on the parameter domain

An allocation is only required to be measurable and feasible on the
given domain. The range condition is stated using matrix-vector products
so it does not depend on a choice of positive semidefinite extension.
Cutting off on a full-measure subset preserves the entire set of attainable
information matrices, including in singular models.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Filter
variable {p d : ℕ} {Θ ι : Type*} [MeasurableSpace Θ]
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => Θ → ι → Matrix (Fin p) (Fin p) ℝ

/-- The constraint in III.4 is exactly contraction on the information
range. No rank or invertibility hypothesis is needed. -/
theorem allocation_range_iff {J B : Mat} (hJ : J.PosSemidef) (hB : B.PosSemidef) :
    (informationProjection hJ - B).PosSemidef ↔
      (1 - B).PosSemidef ∧ ∀ v, ∃ u, J *ᵥ u = B *ᵥ v := by
  let P := informationProjection hJ
  have hp := informationProjection_hermitian hJ
  have he := informationProjection_idempotent hJ
  have hfix : P * B = B ↔ ∀ v, ∃ u, J *ᵥ u = B *ᵥ v := by
    rw [Matrix.ext_iff_mulVec]
    simp_rw [← Matrix.mulVec_mulVec, P, informationProjection_fix_iff hJ]
  constructor
  · intro h
    have hu := (projection_bounds hp he).2.add h
    rw [sub_add_sub_cancel] at hu
    have hr := congrArg Matrix.conjTranspose (posSemidef_mul_eq_self_of_le hB h he)
    rw [Matrix.conjTranspose_mul, hp.eq, hB.isHermitian.eq] at hr
    exact ⟨hu,hfix.mp hr⟩
  rintro ⟨h,hr⟩
  have hl := hfix.mpr hr
  have hw := congrArg Matrix.conjTranspose hl
  change (informationProjection hJ * B)ᴴ = Bᴴ at hw
  rw [Matrix.conjTranspose_mul, hp.eq, hB.isHermitian.eq] at hw
  have hh := h.conjTranspose_mul_mul_same (informationProjection hJ)
  rw [hp.eq, Matrix.mul_sub, mul_one, Matrix.sub_mul, he, hl, hw] at hh
  exact hh

/-- The measurable families in III.4, specified on the original
domain. Entries at parameters outside the domain are arbitrary. -/
def IsAllocationOn (S : Set Θ) (J : Alloc) (n : ι → ℕ) (ρ : ι → ℝ) (B : Alloc) : Prop :=
  ∀ i, StronglyMeasurable (fun θ : S => B θ i) ∧ ∀ θ ∈ S,
    (B θ i).PosSemidef ∧ (1 - B θ i).PosSemidef ∧
    (∀ v, ∃ u, J θ i *ᵥ u = B θ i *ᵥ v) ∧
    Matrix.trace (B θ i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ)

namespace AllocationData
variable (D : AllocationData Θ ι p)
    {S U : Set Θ} {J : Θ → ι → Matrix (Fin p) (Fin p) ℝ} (hu : U ⊆ S) (hm : MeasurableSet U)
    (hj : ∀ θ ∈ U, ∀ i, D.J θ i = J θ i)
    (hπ : ∀ᵐ θ ∂D.prior, θ ∈ U)

include hu hm hj in
theorem feasible_of_domain {B : Alloc} (hb : IsAllocationOn S J D.n D.ρ B) :
    U.indicator B ∈ D.feasible := by
  letI : MeasurableSpace Mat := borel Mat
  letI : BorelSpace Mat := ⟨rfl⟩
  letI : PolishSpace Mat := inferInstanceAs (PolishSpace (Fin p → Fin p → ℝ))
  intro i
  constructor
  · have h : Measurable (fun θ : U => B θ i) :=
      (hb i).1.measurable.comp (measurable_inclusion hu)
    apply Measurable.stronglyMeasurable
    refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
    · convert! h using 1
      funext θ
      simp only [Set.restrict_apply, Set.indicator_of_mem θ.property]
    · convert! (measurable_const (a := (0 : Mat))) using 1
      funext θ
      simp only [Set.restrict_apply, Set.indicator_of_notMem θ.property, Pi.zero_apply]
  intro θ
  by_cases hx : θ ∈ U
  · rw [Set.indicator_of_mem hx]
    obtain ⟨ha,hc,hr,ht⟩ := (hb i).2 θ (hu hx)
    rw [← hj θ hx i] at hr
    exact ⟨ha,(allocation_range_iff (D.psd θ i) ha).mpr ⟨hc,hr⟩,ht⟩
  rw [Set.indicator_of_notMem hx]
  exact (D.zero_mem i).2 θ

include hm hj in
theorem domain_of_feasible {B : Alloc} (hb : B ∈ D.feasible) :
    IsAllocationOn S J D.n D.ρ (U.indicator B) := by
  letI : MeasurableSpace Mat := borel Mat
  letI : BorelSpace Mat := ⟨rfl⟩
  letI : PolishSpace Mat := inferInstanceAs (PolishSpace (Fin p → Fin p → ℝ))
  intro i
  constructor
  · have h := ((hb i).1.measurable.indicator hm).comp (measurable_subtype_coe (p := (· ∈ S)))
    convert! h.stronglyMeasurable using 1
    funext θ
    by_cases hθ : θ.val ∈ U <;> simp [hθ]
  intro θ _
  by_cases hx : θ ∈ U
  · rw [Set.indicator_of_mem hx, ← hj θ hx i]
    obtain ⟨ha,hc,ht⟩ := (hb i).2 θ
    obtain ⟨hu,hr⟩ := (allocation_range_iff (D.psd θ i) ha).mp hc
    exact ⟨ha,hu,hr,ht⟩
  rw [Set.indicator_of_notMem hx]
  simp only [Pi.zero_apply, sub_zero, Matrix.zero_mulVec, Matrix.trace_zero]
  exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one, fun _ => ⟨0, Matrix.mulVec_zero _⟩,
    D.budget_nonneg i⟩

variable [Fintype ι]

include hj hπ in
theorem total_domain_eq {A B : Alloc} (he : ∀ θ ∈ U, A θ = B θ) :
    D.total A = allocationInformation D.prior D.J₀ J B := by
  ext i j
  simp only [total, allocationInformation, Matrix.add_apply, Matrix.of_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [hπ] with θ hθ
  simp only [allocatedFisher, hj θ hθ, he θ hθ]

include hu hm hj hπ

/-- Extending the domain and changing information outside a set of full
prior measure leaves the attainable information matrices unchanged. -/
theorem totals_domain_eq :
    D.total '' D.feasible =
      allocationInformation D.prior D.J₀ J '' {B | IsAllocationOn S J D.n D.ρ B} := by
  ext M
  constructor
  · rintro ⟨B,hb,rfl⟩
    refine ⟨U.indicator B,D.domain_of_feasible hm hj hb,?_⟩
    exact (D.total_domain_eq hj hπ fun θ hθ => (Set.indicator_of_mem hθ _).symm).symm
  rintro ⟨B,hb,rfl⟩
  refine ⟨U.indicator B,D.feasible_of_domain hu hm hj hb,?_⟩
  exact D.total_domain_eq hj hπ fun θ hθ => Set.indicator_of_mem hθ _

/-- All losses of the total matrix have the same infimum. This includes
extended inverse loss and rectangular functional targets. -/
theorem value_domain_eq {α : Type*} [CompleteLattice α] (loss : Mat → α) :
    (⨅ B, ⨅ _ : B ∈ D.feasible, loss (D.total B)) =
      ⨅ B, ⨅ _ : IsAllocationOn S J D.n D.ρ B,
        loss (allocationInformation D.prior D.J₀ J B) := by
  apply le_antisymm
  · refine le_iInf₂ fun B hb => ?_
    have he := D.total_domain_eq (A := U.indicator B) (B := B) hj hπ
      (fun θ hθ => Set.indicator_of_mem hθ _)
    rw [← he]
    exact iInf₂_le _ (D.feasible_of_domain hu hm hj hb)
  refine le_iInf₂ fun B hb => ?_
  have he := D.total_domain_eq (A := B) (B := U.indicator B) hj hπ
    (fun θ hθ => (Set.indicator_of_mem hθ _).symm)
  rw [he]
  exact iInf₂_le _ (D.domain_of_feasible hm hj hb)


end AllocationData
end FormalDP
end
