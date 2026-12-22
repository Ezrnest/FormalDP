import FormalDP.PrivateStatistics.Histogram
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.VectorTruncatedLaplace
import FormalDP.Privacy.ApproximateDPFiniteProduct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / VectorTruncatedLaplaceProfile

This file builds the concrete finite-dimensional truncated-Laplace release
on attainable count profiles.  The product keeps the exact affine composition
budget visible and the final `WithLp` map records the Euclidean output space.
The profile kernel is stated independently of the dataset mechanism; its
count-channel and iid-law bridges are recorded for that mechanism separately.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace FormalDP
variable {d n : ℕ}

def categoricalCountProfileVectorTruncatedLaplaceKernel
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j) :
    Kernel (DatasetCountProfile (Option (Fin d)) n) (E d) :=
  (Kernel.finiteProd d
      (fun j : Fin d => categoricalCountProfileTruncatedLaplaceKernel
        (n := n) j (ε j) (δ j) (hε j) (hδ j))).map
    (fun z : Fin d → ℝ => WithLp.toLp 2 z)

instance categoricalCountProfileVectorTruncatedLaplaceKernel_isMarkov
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j) :
    IsMarkovKernel
      (categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
        ε δ hε hδ) := by
  letI : ∀ j : Fin d, IsMarkovKernel
      (categoricalCountProfileTruncatedLaplaceKernel (n := n) j (ε j) (δ j)
        (hε j) (hδ j)) := fun j => inferInstance
  letI : IsMarkovKernel (Kernel.finiteProd d
      (fun j : Fin d => categoricalCountProfileTruncatedLaplaceKernel
        (n := n) j (ε j) (δ j) (hε j) (hδ j))) :=
    Kernel.finiteProd_isMarkov d _ (fun j => inferInstance)
  exact Kernel.IsMarkovKernel.map _
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable

@[simp] theorem categoricalCountProfileVectorTruncatedLaplaceKernel_apply
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
        ε δ hε hδ c =
      ((Kernel.finiteProd d
          (fun j : Fin d => categoricalCountProfileTruncatedLaplaceKernel
            (n := n) j (ε j) (δ j) (hε j) (hδ j))) c).map
        (fun z : Fin d → ℝ => WithLp.toLp 2 z) := by
  rw [categoricalCountProfileVectorTruncatedLaplaceKernel,
    Kernel.map_apply _ (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable]

/-! ## Exact count-channel factorization -/

/-- A record permutation leaves each nonbaseline histogram coordinate
unchanged. -/
theorem categoricalCountCoordinate_comp_perm
    (j : Fin d) (S : Dataset (Option (Fin d)) n)
    (σ : Equiv.Perm (Fin n)) :
    categoricalCountCoordinate (n := n) j (S ∘ σ) =
      categoricalCountCoordinate (n := n) j S := by
  change (datasetCounts (S ∘ σ) (some j) : ℝ) =
    (datasetCounts S (some j) : ℝ)
  rw [datasetCounts_permute]

/-- The concrete vector release is invariant under record permutations.  The
proof factors through the common-input finite-product kernel, so the
invariance remains available before the Euclidean `WithLp` readout. -/
theorem categoricalCountVectorTruncatedLaplaceRelease_kernel_comp_perm
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (S : Dataset (Option (Fin d)) n) (σ : Equiv.Perm (Fin n)) :
    (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
      ε δ hε hδ).kernel (S ∘ σ) =
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        ε δ hε hδ).kernel S := by
  unfold categoricalCountVectorTruncatedLaplaceRelease
  rw [Mechanism.postprocess_apply, Mechanism.postprocess_apply,
    Mechanism.finiteProd_kernel_eq]
  apply congrArg (Measure.map (fun z : Fin d → ℝ => WithLp.toLp 2 z))
  apply Kernel.finiteProd_eq_of_forall_eq
  intro j
  rw [categoricalCountTruncatedLaplaceRelease_apply,
    categoricalCountTruncatedLaplaceRelease_apply,
    categoricalCountCoordinate_comp_perm]

/-- At every ordered dataset, the concrete vector release agrees with the
explicit product kernel evaluated at its attainable count profile. -/
theorem categoricalCountVectorTruncatedLaplaceRelease_kernel_eq_profile_dataset
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        ε δ hε hδ).kernel S =
      categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
        ε δ hε hδ (datasetCountProfile S) := by
  rw [categoricalCountVectorTruncatedLaplaceRelease_apply,
    categoricalCountProfileVectorTruncatedLaplaceKernel_apply,
    Mechanism.finiteProd_kernel_eq]
  apply congrArg (Measure.map (fun z : Fin d → ℝ => WithLp.toLp 2 z))
  apply Kernel.finiteProd_congr_of_apply_eq
  intro j
  exact categoricalCountTruncatedLaplaceRelease_kernel_eq_profile j
    (ε j) (δ j) (hε j) (hδ j) S

/-- The vector release's count channel is exactly the explicit profile kernel,
not merely a privacy-equivalent replacement.  This is the bridge used when a
finite count experiment is passed to the profile side of the construction. -/
theorem categoricalCountVectorTruncatedLaplaceRelease_countChannel_eq_profileKernel
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
      ε δ hε hδ).countChannel c =
      categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
        ε δ hε hδ c := by
  obtain ⟨S, hS⟩ := c.property
  have hc : c = datasetCountProfile S := by
    apply Subtype.ext
    simpa [datasetCountProfile] using hS.symm
  subst c
  rw [Mechanism.countChannel_factor]
  have hsymm :
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        ε δ hε hδ).symmetrize.kernel S =
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).kernel S := by
    ext A hA
    rw [Mechanism.symmetrize_event _ S hA]
    have heq : ∀ σ : Equiv.Perm (Fin n),
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).kernel (S ∘ σ) A =
          (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
            ε δ hε hδ).kernel S A := by
      intro σ
      rw [categoricalCountVectorTruncatedLaplaceRelease_kernel_comp_perm]
    simp_rw [heq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 := by simp
    rw [mul_left_comm, ENNReal.mul_inv_cancel hc (by simp), mul_one]
  rw [hsymm]
  exact categoricalCountVectorTruncatedLaplaceRelease_kernel_eq_profile_dataset
    ε δ hε hδ S

theorem isApproxDPKernel_categoricalCountProfileVectorTruncatedLaplace
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (hL : ∀ j, 1 ≤ dpTruncatedLaplaceRadius (ε j) (δ j)) :
    IsApproxDPKernel
      (categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
        ε δ hε hδ)
      CountAdjacent (approxDPBudgetFin d ε δ).1
        (approxDPBudgetFin d ε δ).2 := by
  letI : ∀ j : Fin d, IsMarkovKernel
      (categoricalCountProfileTruncatedLaplaceKernel (n := n) j (ε j) (δ j)
        (hε j) (hδ j)) := fun j => inferInstance
  letI : IsMarkovKernel (Kernel.finiteProd d
      (fun j : Fin d => categoricalCountProfileTruncatedLaplaceKernel
        (n := n) j (ε j) (δ j) (hε j) (hδ j))) :=
    Kernel.finiteProd_isMarkov d _ (fun j => inferInstance)
  have hcoord : ∀ j : Fin d,
      IsApproxDPKernel
        (categoricalCountProfileTruncatedLaplaceKernel (n := n) j (ε j) (δ j)
          (hε j) (hδ j)) CountAdjacent (ε j) (δ j) := by
    intro j
    exact isApproxDPKernel_categoricalCountProfileTruncatedLaplace j
      (hε j) (hδ j) (hL j)
  have hprod := Kernel.isApproxDPKernel_finiteProd d
    (fun j : Fin d => categoricalCountProfileTruncatedLaplaceKernel
      (n := n) j (ε j) (δ j) (hε j) (hδ j)) ε δ
    (fun j => inferInstance) (fun j => (hδ j).le) hcoord
  intro c c' hcc A hA
  change ((Kernel.finiteProd d
      (fun j : Fin d => categoricalCountProfileTruncatedLaplaceKernel
        (n := n) j (ε j) (δ j) (hε j) (hδ j))).map
      (fun z : Fin d → ℝ => WithLp.toLp 2 z)) c A ≤
    approxDPFactor (approxDPBudgetFin d ε δ).1 *
      (((Kernel.finiteProd d
        (fun j : Fin d => categoricalCountProfileTruncatedLaplaceKernel
          (n := n) j (ε j) (δ j) (hε j) (hδ j))).map
        (fun z : Fin d → ℝ => WithLp.toLp 2 z)) c') A +
      approxDPDefect (approxDPBudgetFin d ε δ).2
  rw [Kernel.map_apply' _ (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable c hA,
    Kernel.map_apply' _ (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable c' hA]
  exact hprod c c' hcc (WithLp.toLp 2 ⁻¹' A)
    ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable hA)

/-- The radius side condition is automatic when every coordinate defect is at
most one half. -/
theorem isApproxDPKernel_categoricalCountProfileVectorTruncatedLaplace_of_delta_le_half
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (hδhalf : ∀ j, δ j ≤ 1 / 2) :
    IsApproxDPKernel
      (categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
        ε δ hε hδ)
      CountAdjacent (approxDPBudgetFin d ε δ).1
        (approxDPBudgetFin d ε δ).2 := by
  apply isApproxDPKernel_categoricalCountProfileVectorTruncatedLaplace ε δ hε hδ
  intro j
  exact one_le_dpTruncatedLaplaceRadius (hε j) (hδ j) (hδhalf j)

/- The exact count-channel factorization transfers the profile-kernel privacy
certificate back to the concrete vector release. -/
theorem categoricalCountVectorTruncatedLaplaceRelease_countChannel_kernel_isApproxDP
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (hL : ∀ j, 1 ≤ dpTruncatedLaplaceRadius (ε j) (δ j)) :
    IsApproxDPKernel
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        ε δ hε hδ).countChannel
      CountAdjacent (approxDPBudgetFin d ε δ).1
        (approxDPBudgetFin d ε δ).2 := by
  have hK := isApproxDPKernel_categoricalCountProfileVectorTruncatedLaplace
    (d := d) (n := n) ε δ hε hδ hL
  intro c c' hcc A hA
  rw [categoricalCountVectorTruncatedLaplaceRelease_countChannel_eq_profileKernel,
    categoricalCountVectorTruncatedLaplaceRelease_countChannel_eq_profileKernel]
  exact hK c c' hcc A hA

/- The finite-histogram release can be consumed as one certified object: the
dataset mechanism and its attainable count-profile kernel have the same exact
finite composition budget, agree pointwise, and induce the same iid output
law.  This packages only the finite release; no asymptotic risk or attainment
claim is part of the statement. -/
theorem categoricalCountVectorTruncatedLaplaceRelease_joint_count_certificate_of_delta_le_half
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (hδhalf : ∀ j, δ j ≤ 1 / 2)
    (P : Measure (Option (Fin d))) [IsProbabilityMeasure P] :
    IsApproxDP
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ)
        (approxDPBudgetFin d ε δ).1 (approxDPBudgetFin d ε δ).2 ∧
      IsApproxDPKernel
        (categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
          ε δ hε hδ)
        CountAdjacent (approxDPBudgetFin d ε δ).1
          (approxDPBudgetFin d ε δ).2 ∧
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).countChannel =
        categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
          ε δ hε hδ ∧
      categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
          ε δ hε hδ ∘ₘ iidCountLaw P n =
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).kernel ∘ₘ iidLaw P n := by
  have hchannel :
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).countChannel =
        categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
          ε δ hε hδ := by
    ext c A hA
    rw [categoricalCountVectorTruncatedLaplaceRelease_countChannel_eq_profileKernel]
  refine ⟨
    isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_delta_le_half
      ε δ hε hδ hδhalf,
    isApproxDPKernel_categoricalCountProfileVectorTruncatedLaplace_of_delta_le_half
      ε δ hε hδ hδhalf,
    hchannel, ?_⟩
  rw [← hchannel]
  exact categoricalCountVectorTruncatedLaplaceRelease_countChannel_iidLaw
    ε δ hε hδ P

end FormalDP
end
