import FormalDP.Papers.FederatedVanTrees.Domination.DominatedCoverage

/-!
# Consequences of constant or bounded client information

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
namespace CompactSample
variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : CompactSample Θ X n) (π : CompactPrior Θ)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

/-- Uniform domination of the actual client Fisher matrices on a set
of prior probability one implies Assumption 1(iii). -/
theorem integrable_of_bound (i : ι) (C : Mat)
    (h : ∀ᵐ θ ∂π.law, (C - F.info θ i).PosSemidef) :
    Integrable (fun θ => ‖F.siteInformation θ i‖) π.law :=
  F.asDominated.integrable_of_bound π i C h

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

end CompactSample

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
    (hP : P.IsPrivate T ρ) (F : CompactSample Θ X n)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
include hρ hP

/-- Linear targets under the original model and original history,
expressed by the common allocation optimization. -/
theorem compactLinearVanTrees
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)
    (L : E p →L[ℝ] E d) (f : Hist → E d) (hf : Measurable f) :
    let D := F.problem π hi hρ
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss (rectangularOperatorMatrix L) B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - L θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law := by
  intro D
  have he : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  have h := P.compactFunctionalVanTrees π hρ hP F hi L L.contDiff.contDiffOn f hf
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
theorem compactBalancedTarget (f : Hist → E V.card) (hf : Measurable f) :
    ENNReal.ofReal ((V.card : ℝ) /
      (j₀ + (n₀ : ℝ) / σ^2 * count * min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  P.dominatedBalancedTarget π hρ hP F.asDominated V S
    hj hσ hprior hsize hcost hv hr hwidth hcount hraw f hf

/-- When the prior term is dominated, the second display of III.7 holds
with constant one half. Dominance forces positive coverage and a positive sample size cap. -/
theorem compactBalancedTarget_rate (hdom : j₀ ≤ (n₀ : ℝ) / σ^2 * count *
    min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r)) (f : Hist → E V.card) (hf : Measurable f) :
    ENNReal.ofReal (σ^2 / 2 * max ((V.card : ℝ) / (count * (n₀ : ℝ)))
      ((V.card : ℝ) * r / (count * (Real.exp (2 * ρ₀) - 1) * (n₀ : ℝ)^2))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  P.dominatedBalancedTarget_rate π hρ hP F.asDominated V S
    hj hσ hprior hsize hcost hv hr hwidth hcount hraw hdom f hf

end Balanced

/-- Isotropic Bayes bound, retaining the exact client penalties even for
different sample sizes and unbounded budgets. -/
theorem compactIsotropicVanTrees (hp : 0 < p) {r : ℝ} (hr : 0 < r)
    (hj : π.information = r • (1 : Mat)) (c : ι → ℝ) (hc' : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = c i • (1 : Mat))
    (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ) /
      (r + ∑ i, c i * min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ) / p))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  P.dominatedIsotropicVanTrees π hρ hP F.asDominated hp hr hj c hc' he f hf

/-- Identity target with a common diagonal basis. The prior entries
are positive by prior regularity and the data entries are nonnegative
by positivity of information. -/
theorem compactCoordinatewiseVanTrees (u : Fin p → ℝ) (hj : π.information = Matrix.diagonal u)
    (a : ι → Fin p → ℝ) (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = Matrix.diagonal (a i))
    (f : Hist → E p) (hf : Measurable f) :
    (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
      (∀ j, 0 ≤ b i j ∧ b i j ≤ if 0 < a i j then 1 else 0) ∧
        ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
      ENNReal.ofReal (∑ j, 1 / (u j + ∑ i, a i j * b i j))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  P.dominatedCoordinatewiseVanTrees π hρ hP F.asDominated u hj a he f hf

/-- The target allocation preceding III.7 without any balance conditions. -/
theorem compactCoordinateTarget (u : Fin p → ℝ) (hj : π.information = Matrix.diagonal u)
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
  P.dominatedCoordinateTarget π hρ hP F.asDominated u hj V S c hc' he f hf

end RoundProtocol
end FormalDP
end
