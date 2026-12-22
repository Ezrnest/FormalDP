import FormalDP.Papers.FederatedVanTrees.Domination.DominatedRisk
import FormalDP.Papers.FederatedVanTrees.Allocation.CommutingDesign
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.RawExperiment

/-!
# Coordinate bounds under arbitrary fixed domination

Compute the risk bounds for on-domain likelihoods under the hypotheses
of the coordinate coverage corollary. A bound on the raw information
implies all the integrability used below.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol
namespace DominatedSample
variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : DominatedSample Θ X n) (π : CompactPrior Θ)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

/-- Uniform domination of the actual client Fisher matrices on a set
of prior probability one implies Assumption 1(iii). -/
theorem integrable_of_bound (i : ι) (C : Mat)
    (h : ∀ᵐ θ ∂π.law, (C - F.info θ i).PosSemidef) :
    Integrable (fun θ => ‖F.siteInformation θ i‖) π.law := by
  let G : FederatedSample (interior Θ) X n := fun i j => ((F.model π) i j).experiment π.nonempty
  have he : (fun θ => G.info θ i) =ᵐ[π.law] (fun θ => F.info θ i) := by
    filter_upwards [π.ae_interior] with θ hθ
    rw [← F.model_info π hθ, G.info_eq_sum, CompactSample.info, CompactSample.siteInformation, map_sum]
    exact Finset.sum_congr rfl fun j _ => congrArg (operatorMatrix p)
      (((F.model π) i j).experiment_fisher π.nonempty hθ)
  have hc : ∀ᵐ θ ∂π.law, (C - G.info θ i).PosSemidef := by
    filter_upwards [h,he] with θ hθ hθ'
    exact hθ' ▸ hθ
  exact ((operatorMatrix p).integrable_comp_iff.mp
    ((G.integrable_info_of_ae_bound π.law i C hc).congr he)).norm

theorem integrable_of_constant (J : ι → Mat)
    (h : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i) (i : ι) :
    Integrable (fun θ => ‖F.siteInformation θ i‖) π.law :=
  F.integrable_of_bound π i (J i)
    (h.mono fun _ hx => by rw [hx i,sub_self]; exact Matrix.PosSemidef.zero)

theorem problem_constant (J : ι → Mat)
    (h : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i) (hρ : ∀ i, 0 ≤ ρ i) :
    let D := F.problem π (F.integrable_of_constant π J h) hρ
    ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = J i := by
  intro D
  filter_upwards [π.ae_interior, h] with θ hθ hθ' i
  exact (F.problem_information π _ hρ hθ i).trans (hθ' i)

end DominatedSample

namespace IsPrivateTranscript
variable {p d : ℕ} {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {P : Kernel (∀ i, Dataset (X i) (n i)) Ω} [IsMarkovKernel P]
variable {Θ : Set (E p)} (π : CompactPrior Θ) (hρ : ∀ i, 0 ≤ ρ i)
    (hP : IsPrivateTranscript P ρ) (F : DominatedSample Θ X n)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
include hρ hP

/-- Linear targets under the original model and original history,
expressed by the common allocation optimization. -/
theorem dominatedLinearVanTrees
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)
    (L : E p →L[ℝ] E d) (f : Ω → E d) (hf : Measurable f) :
    let D := F.problem π hi hρ
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss (rectangularOperatorMatrix L) B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - L θ‖^2)
        ∂(Measure.pi (F.law θ)).bind P ∂π.law := by
  intro D
  have he : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  have h := hP.dominatedFunctionalVanTrees π hρ F hi L L.contDiff.contDiffOn f hf
  simp only [he, integral_const, probReal_univ, one_smul] at h
  let R := rectangularOperatorMatrix L
  exact (F.value π hi hρ (fun J => ENNReal.ofReal (Matrix.trace (R * J⁻¹ * Rᵀ)))).le.trans h

section Balanced
variable (V : Finset (Fin p)) (S : ι → Finset (Fin p)) {r count : ℕ}
    {j₀ σ ρ₀ : ℝ} {n₀ : ℕ} (hj : 0 < j₀) (hσ : 0 < σ)
    (hprior : (j₀ • (1 : Matrix (Fin p) (Fin p) ℝ) -
      π.information).PosSemidef)
    (hsize : ∀ i, n i ≤ n₀) (hcost : ∀ i, ρ i ≤ ρ₀)
    (hv : V.Nonempty) (hr : 0 < r)
    (hwidth : ∀ i, (V ∩ S i).Nonempty → (V ∩ S i).card = r)
    (hcount : ∀ j ∈ V, (Finset.univ.filter fun i => j ∈ S i).card = count)
    (hraw : ∀ᵐ θ ∂π.law, ∀ i,
      (((n₀ : ℝ) / σ^2) • coordinateMask (S i) - F.info θ i).PosSemidef)
include hj hσ hprior hsize hcost hv hr hwidth hcount hraw

/-- Corollary III.7 on the original histories. Upper bounds on the client
sizes, costs and raw information suffice. The raw matrices can vary with
the parameter, and no separate integrability hypothesis is needed. -/
theorem dominatedBalancedTarget (f : Ω → E V.card) (hf : Measurable f) :
    ENNReal.ofReal ((V.card : ℝ) /
      (j₀ + (n₀ : ℝ) / σ^2 * count * min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind P ∂π.law := by
  have hi (i : ι) := F.integrable_of_bound π i
    (((n₀ : ℝ) / σ^2) • coordinateMask (S i)) (hraw.mono fun _ h => h i)
  let D := F.problem π hi hρ
  have hj' : D.J₀ = π.information := π.fisher
  have h := hP.dominatedLinearVanTrees π hρ F hi (coordinateRestriction V) f hf
  have hb : ∀ᵐ θ ∂D.prior, ∀ i,
      (((n₀ : ℝ) / σ^2) • coordinateMask (S i) - D.J θ i).PosSemidef := by
    filter_upwards [π.ae_interior,hraw] with θ hθ hb i
    rw [F.problem_information π hi hρ hθ]
    exact hb i
  let b := max ρ₀ 0
  have hb₀ : 0 ≤ b := le_max_right _ _
  have ht : 0 ≤ Real.exp (2 * b) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have he : (n₀ : ℝ) / σ^2 * count * min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r) =
      (n₀ : ℝ) / σ^2 * count * min 1 ((Real.exp (2 * b) - 1) * n₀ / r) := by
    by_cases hn : 0 ≤ ρ₀
    · simp [b, max_eq_left hn]
    obtain ⟨j,hj⟩ := hv
    have hzero : (Finset.univ.filter fun i => j ∈ S i) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i _ => hn ((hρ i).trans (hcost i))
    have hc := hcount j hj
    rw [hzero, Finset.card_empty] at hc
    simp [← hc]
  rw [he]
  apply le_trans _ h
  refine D.balanced_coverage V S (hj'.symm ▸ π.posDef) hj (hj'.symm ▸ hprior) (by positivity)
    (mul_nonneg ht (Nat.cast_nonneg _)) ?_ hv hr hwidth hcount hb
  intro i
  change (Real.exp (2 * ρ i) - 1) * (n i : ℝ) ≤ _
  refine mul_le_mul (sub_le_sub ?_ le_rfl) (Nat.cast_le.mpr (hsize i)) (Nat.cast_nonneg _) ht
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((hcost i).trans (le_max_left _ _)) (by norm_num))

/-- When the prior term is dominated, the second display of III.7 holds
with constant one half. Dominance forces positive coverage and a positive sample size cap. -/
theorem dominatedBalancedTarget_rate (hdom : j₀ ≤ (n₀ : ℝ) / σ^2 * count *
    min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r)) (f : Ω → E V.card) (hf : Measurable f) :
    ENNReal.ofReal (σ^2 / 2 * max ((V.card : ℝ) / (count * (n₀ : ℝ)))
      ((V.card : ℝ) * r / (count * (Real.exp (2 * ρ₀) - 1) * (n₀ : ℝ)^2))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind P ∂π.law := by
  have hn : n₀ ≠ 0 := by
    rintro rfl
    simp at hdom
    exact hj.not_ge hdom
  have hq : count ≠ 0 := by
    rintro rfl
    simp at hdom
    exact hj.not_ge hdom
  exact le_trans (ENNReal.ofReal_le_ofReal (balanced_coverage_rate hj hσ
    (by positivity) (by positivity) (by positivity) (by positivity) hdom))
    (hP.dominatedBalancedTarget π hρ F V S hj hσ hprior hsize hcost hv hr hwidth hcount hraw f hf)

end Balanced

/-- Isotropic Bayes bound, retaining the exact client penalties even for
different sample sizes and unbounded budgets. -/
theorem dominatedIsotropicVanTrees (hp : 0 < p) {r : ℝ} (hr : 0 < r)
    (hj : π.information = r • (1 : Mat)) (c : ι → ℝ) (hc' : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = c i • (1 : Mat))
    (f : Ω → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ) /
      (r + ∑ i, c i * min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ) / p))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (F.law θ)).bind P ∂π.law := by
  let J := fun i => (c i • (1 : Mat))
  have hi := F.integrable_of_constant π J he
  let D := F.problem π hi hρ
  have hj' := (show D.J₀ = π.information from π.fisher).trans hj
  have he' := F.problem_constant π J he hρ
  exact (D.isotropic_value hp hr hj' c hc' he').symm.trans_le
    ((F.value π hi hρ (extendedInverseLoss 1)).le.trans
      (hP.dominatedMatrixVanTrees π hρ F hi f hf))

/-- Identity target with a common diagonal basis. The prior entries
are positive by prior regularity and the data entries are nonnegative
by positivity of information. -/
theorem dominatedCoordinatewiseVanTrees (u : Fin p → ℝ) (hj : π.information = Matrix.diagonal u)
    (a : ι → Fin p → ℝ) (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = Matrix.diagonal (a i))
    (f : Ω → E p) (hf : Measurable f) :
    (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
      (∀ j, 0 ≤ b i j ∧ b i j ≤ if 0 < a i j then 1 else 0) ∧
        ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
      ENNReal.ofReal (∑ j, 1 / (u j + ∑ i, a i j * b i j))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (F.law θ)).bind P ∂π.law := by
  let J := fun i => (Matrix.diagonal (a i))
  have hi := F.integrable_of_constant π J he
  let D := F.problem π hi hρ
  have hj' := (show D.J₀ = π.information from π.fisher).trans hj
  have he' := F.problem_constant π J he hρ
  have hu (j : Fin p) : 0 < u j := by
    simpa [hj] using π.posDef.diag_pos (i := j)
  have hx : ∀ᵐ θ ∂π.law, ∀ i, D.J θ i = J i := he'
  obtain ⟨θ,hθ⟩ := hx.exists
  have ha (i : ι) (j : Fin p) : 0 ≤ a i j := by
    have h := D.psd θ i
    rw [hθ i] at h
    simpa [J] using h.diag_nonneg (i := j)
  have hx := (D.coordinatewise_value u hu hj' a ha he').symm.trans_le
    ((F.value π hi hρ (extendedInverseLoss 1)).le.trans
      (hP.dominatedMatrixVanTrees π hρ F hi f hf))
  simp only [AllocationData.fractions, Set.mem_setOf, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx
  exact hx

/-- The target allocation preceding III.7 without any balance conditions. -/
theorem dominatedCoordinateTarget (u : Fin p → ℝ) (hj : π.information = Matrix.diagonal u)
    (V : Finset (Fin p)) (S : ι → Finset (Fin p)) (c : ι → ℝ) (hc' : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = c i • coordinateMask (S i))
    (f : Ω → E V.card) (hf : Measurable f) :
    (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
      (∀ j, 0 ≤ b i j ∧ b i j ≤ if j ∈ S i then 1 else 0) ∧
        ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
      ENNReal.ofReal (∑ j ∈ V,
        1 / (u j + ∑ i ∈ Finset.univ.filter (fun i => j ∈ S i), c i * b i j))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind P ∂π.law := by
  let J := fun i => (c i • coordinateMask (S i))
  have hi := F.integrable_of_constant π J he
  let D := F.problem π hi hρ
  have hj' := (show D.J₀ = π.information from π.fisher).trans hj
  have he' := F.problem_constant π J he hρ
  have hu (j : Fin p) : 0 < u j := by
    simpa [hj] using π.posDef.diag_pos (i := j)
  exact (D.target_value u hu hj' V S c hc' he').symm.trans_le
    (hP.dominatedLinearVanTrees π hρ F hi (coordinateRestriction V) f hf)

/-- If the constant client information matrices and the prior commute,
one common basis gives the scalar bound for every transcript estimator.
No eigenvectors or common coordinate charts are inputs. -/
theorem dominatedCommutingVanTrees (J : ι → Mat)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i)
    (hc : ∀ i, Commute π.information (J i)) (hh : ∀ i j, Commute (J i) (J j)) :
    ∃ U : Mat, Uᴴ * U = 1 ∧ ∃ (u : Fin p → ℝ) (a : ι → Fin p → ℝ),
      Uᴴ * π.information * U = Matrix.diagonal u ∧
      (∀ i, Uᴴ * J i * U = Matrix.diagonal (a i)) ∧
      (∀ j, 0 < u j) ∧ (∀ i j, 0 ≤ a i j) ∧ ∀ f : Ω → E p, Measurable f →
      (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
        (∀ j, 0 ≤ b i j ∧ b i j ≤ if 0 < a i j then 1 else 0) ∧
          ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
        ENNReal.ofReal (∑ j, 1 / (u j + ∑ i, a i j * b i j))) ≤
        ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
          ∂(Measure.pi (F.law θ)).bind P ∂π.law := by
  have hi := F.integrable_of_constant π J he
  let D := F.problem π hi hρ
  have hj : D.J₀ = π.information := π.fisher
  obtain ⟨U,hU,u,a,h0,ha,hu,hn,hv⟩ := D.commuting_value (hj.symm ▸ π.posDef)
    J (F.problem_constant π J he hρ) (by rwa [hj]) hh
  rw [hj] at h0
  refine ⟨U,hU,u,a,h0,ha,hu,hn,fun f hf => ?_⟩
  have hx := hv.symm.trans_le ((F.value π hi hρ (extendedInverseLoss 1)).le.trans
    (hP.dominatedMatrixVanTrees π hρ F hi f hf))
  simp only [AllocationData.fractions, Set.mem_setOf, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx
  exact hx

/-- Linear targets need only have a diagonal Gram matrix in the
common basis. The risk is still evaluated on the original histories. -/
theorem dominatedTargetInBasis (J : ι → Mat)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i)
    (U : Mat) (hU : Uᴴ * U = 1) (u : Fin p → ℝ)
    (hprior : Uᴴ * π.information * U = Matrix.diagonal u) (a : ι → Fin p → ℝ)
    (hraw : ∀ i, Uᴴ * J i * U = Matrix.diagonal (a i))
    (L : E p →L[ℝ] E d) (w : Fin p → ℝ)
    (hL : let R := rectangularOperatorMatrix L
          Uᴴ * (Rᵀ * R) * U = Matrix.diagonal w)
    (f : Ω → E d) (hf : Measurable f) :
    (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
      (∀ j, 0 ≤ b i j ∧ b i j ≤ if 0 < a i j then 1 else 0) ∧
        ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
      ENNReal.ofReal (∑ j, w j / (u j + ∑ i, a i j * b i j))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - L θ‖^2)
        ∂(Measure.pi (F.law θ)).bind P ∂π.law := by
  have hi := F.integrable_of_constant π J he
  let D := F.problem π hi hρ
  have hj : D.J₀ = π.information := π.fisher
  have he' : ∀ᵐ θ ∂D.prior, ∀ i, Uᴴ * D.J θ i * U = Matrix.diagonal (a i) :=
    (F.problem_constant π J he hρ).mono fun θ hθ i => by rw [hθ i]; exact hraw i
  have hv := D.target_in_basis hU (hj.symm ▸ π.posDef) u (by rwa [hj]) a he'
    (rectangularOperatorMatrix L) w hL
  have hx := hv.symm.trans_le (hP.dominatedLinearVanTrees π hρ F hi L f hf)
  simp only [AllocationData.fractions, Set.mem_setOf, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx
  exact hx

end IsPrivateTranscript

namespace RoundProtocol
variable {p d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace G] [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A) {T : RoundHorizon}
local notation "Hist" => RoundHorizon.Output G (Batch ι M A) T
variable {Θ : Set (E p)} (π : CompactPrior Θ) (hρ : ∀ i, 0 ≤ ρ i)
    (hP : P.IsPrivate T ρ) (F : DominatedSample Θ X n)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
include hρ hP

/-- Linear targets under the original model and original history,
expressed by the common allocation optimization. -/
theorem dominatedLinearVanTrees
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)
    (L : E p →L[ℝ] E d) (f : Hist → E d) (hf : Measurable f) :
    let D := F.problem π hi hρ
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss (rectangularOperatorMatrix L) B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - L θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  (P.private_transcript hP).dominatedLinearVanTrees π hρ F hi L f hf

section Balanced
variable (V : Finset (Fin p)) (S : ι → Finset (Fin p)) {r count : ℕ}
    {j₀ σ ρ₀ : ℝ} {n₀ : ℕ} (hj : 0 < j₀) (hσ : 0 < σ)
    (hprior : (j₀ • (1 : Matrix (Fin p) (Fin p) ℝ) -
      π.information).PosSemidef)
    (hsize : ∀ i, n i ≤ n₀) (hcost : ∀ i, ρ i ≤ ρ₀)
    (hv : V.Nonempty) (hr : 0 < r)
    (hwidth : ∀ i, (V ∩ S i).Nonempty → (V ∩ S i).card = r)
    (hcount : ∀ j ∈ V, (Finset.univ.filter fun i => j ∈ S i).card = count)
    (hraw : ∀ᵐ θ ∂π.law, ∀ i,
      (((n₀ : ℝ) / σ^2) • coordinateMask (S i) - F.info θ i).PosSemidef)
include hj hσ hprior hsize hcost hv hr hwidth hcount hraw

/-- Corollary III.7 on the original histories. Upper bounds on the client
sizes, costs and raw information suffice. The raw matrices can vary with
the parameter, and no separate integrability hypothesis is needed. -/
theorem dominatedBalancedTarget (f : Hist → E V.card) (hf : Measurable f) :
    ENNReal.ofReal ((V.card : ℝ) /
      (j₀ + (n₀ : ℝ) / σ^2 * count * min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  (P.private_transcript hP).dominatedBalancedTarget π hρ F
    V S hj hσ hprior hsize hcost hv hr hwidth hcount hraw f hf

/-- When the prior term is dominated, the second display of III.7 holds
with constant one half. Dominance forces positive coverage and a positive sample size cap. -/
theorem dominatedBalancedTarget_rate (hdom : j₀ ≤ (n₀ : ℝ) / σ^2 * count *
    min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r)) (f : Hist → E V.card) (hf : Measurable f) :
    ENNReal.ofReal (σ^2 / 2 * max ((V.card : ℝ) / (count * (n₀ : ℝ)))
      ((V.card : ℝ) * r / (count * (Real.exp (2 * ρ₀) - 1) * (n₀ : ℝ)^2))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  (P.private_transcript hP).dominatedBalancedTarget_rate π hρ F
    V S hj hσ hprior hsize hcost hv hr hwidth hcount hraw hdom f hf

end Balanced

/-- Isotropic Bayes bound, retaining the exact client penalties even for
different sample sizes and unbounded budgets. -/
theorem dominatedIsotropicVanTrees (hp : 0 < p) {r : ℝ} (hr : 0 < r)
    (hj : π.information = r • (1 : Mat)) (c : ι → ℝ) (hc' : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = c i • (1 : Mat))
    (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ) /
      (r + ∑ i, c i * min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ) / p))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  (P.private_transcript hP).dominatedIsotropicVanTrees π hρ F hp hr hj c hc' he f hf

/-- Identity target with a common diagonal basis. The prior entries
are positive by prior regularity and the data entries are nonnegative
by positivity of information. -/
theorem dominatedCoordinatewiseVanTrees (u : Fin p → ℝ) (hj : π.information = Matrix.diagonal u)
    (a : ι → Fin p → ℝ) (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = Matrix.diagonal (a i))
    (f : Hist → E p) (hf : Measurable f) :
    (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
      (∀ j, 0 ≤ b i j ∧ b i j ≤ if 0 < a i j then 1 else 0) ∧
        ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
      ENNReal.ofReal (∑ j, 1 / (u j + ∑ i, a i j * b i j))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  (P.private_transcript hP).dominatedCoordinatewiseVanTrees π hρ F u hj a he f hf

/-- The target allocation preceding III.7 without any balance conditions. -/
theorem dominatedCoordinateTarget (u : Fin p → ℝ) (hj : π.information = Matrix.diagonal u)
    (V : Finset (Fin p)) (S : ι → Finset (Fin p)) (c : ι → ℝ) (hc' : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = c i • coordinateMask (S i))
    (f : Hist → E V.card) (hf : Measurable f) :
    (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
      (∀ j, 0 ≤ b i j ∧ b i j ≤ if j ∈ S i then 1 else 0) ∧
        ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
      ENNReal.ofReal (∑ j ∈ V,
        1 / (u j + ∑ i ∈ Finset.univ.filter (fun i => j ∈ S i), c i * b i j))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  (P.private_transcript hP).dominatedCoordinateTarget π hρ F u hj V S c hc' he f hf

/-- If the constant client information matrices and the prior commute,
one common basis gives the scalar bound for every transcript estimator.
No eigenvectors or common coordinate charts are inputs. -/
theorem dominatedCommutingVanTrees (J : ι → Mat)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i)
    (hc : ∀ i, Commute π.information (J i)) (hh : ∀ i j, Commute (J i) (J j)) :
    ∃ U : Mat, Uᴴ * U = 1 ∧ ∃ (u : Fin p → ℝ) (a : ι → Fin p → ℝ),
      Uᴴ * π.information * U = Matrix.diagonal u ∧
      (∀ i, Uᴴ * J i * U = Matrix.diagonal (a i)) ∧
      (∀ j, 0 < u j) ∧ (∀ i j, 0 ≤ a i j) ∧ ∀ f : Hist → E p, Measurable f →
      (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
        (∀ j, 0 ≤ b i j ∧ b i j ≤ if 0 < a i j then 1 else 0) ∧
          ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
        ENNReal.ofReal (∑ j, 1 / (u j + ∑ i, a i j * b i j))) ≤
        ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
          ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  (P.private_transcript hP).dominatedCommutingVanTrees π hρ F J he hc hh

/-- Linear targets need only have a diagonal Gram matrix in the
common basis. The risk is still evaluated on the original histories. -/
theorem dominatedTargetInBasis (J : ι → Mat)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i)
    (U : Mat) (hU : Uᴴ * U = 1) (u : Fin p → ℝ)
    (hprior : Uᴴ * π.information * U = Matrix.diagonal u) (a : ι → Fin p → ℝ)
    (hraw : ∀ i, Uᴴ * J i * U = Matrix.diagonal (a i))
    (L : E p →L[ℝ] E d) (w : Fin p → ℝ)
    (hL : let R := rectangularOperatorMatrix L
          Uᴴ * (Rᵀ * R) * U = Matrix.diagonal w)
    (f : Hist → E d) (hf : Measurable f) :
    (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
      (∀ j, 0 ≤ b i j ∧ b i j ≤ if 0 < a i j then 1 else 0) ∧
        ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
      ENNReal.ofReal (∑ j, w j / (u j + ∑ i, a i j * b i j))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - L θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  (P.private_transcript hP).dominatedTargetInBasis π hρ F
    J he U hU u hprior a hraw L w hL f hf

end RoundProtocol
end FormalDP
end
