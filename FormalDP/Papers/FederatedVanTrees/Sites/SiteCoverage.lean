import FormalDP.Papers.FederatedVanTrees.Sites.SiteRisk
import FormalDP.Papers.FederatedVanTrees.Domination.DominatedCoverage

/-!
# Target coverage in the site model

The raw second moment controls integrability. This gives bounds for
arbitrary incidences and an exact value under balanced information,
in addition to both assertions of III.7.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace SiteSample

variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : SiteSample Θ X n)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ
variable (h : F.HasFiniteInformation) (π : CompactPrior Θ)

include h

theorem integrable_of_bound (i : ι) (C : Mat)
    (hc : ∀ᵐ θ ∂π.law, (C - F.info θ i).PosSemidef) :
    Integrable (fun θ => ‖(F i).information θ‖) π.law := by
  have he : ∀ᵐ θ ∂π.law, (C - (F.records h).info θ i).PosSemidef := by
    filter_upwards [π.ae_interior,hc] with θ hθ hb
    rwa [F.info_interior h π hθ]
  refine ((F.records h).integrable_of_bound π i C he).congr ?_
  filter_upwards [π.ae_interior] with θ hθ
  exact congrArg norm ((F i).information_eq_sum (h i) π.compact.measurableSet hθ).symm

theorem integrable_of_constant (J : ι → Mat)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i) (i : ι) :
    Integrable (fun θ => ‖(F i).information θ‖) π.law :=
  F.integrable_of_bound h π i (J i)
    (he.mono fun _ hx => by rw [hx i,sub_self]; exact Matrix.PosSemidef.zero)

variable [Fintype ι] (hρ : ∀ i, 0 ≤ ρ i)
include hρ

theorem balanced_value (T : Finset (Fin p)) (S : ι → Finset (Fin p))
    {j₀ c t : ℝ} {count r : ℕ} (hj : 0 < j₀) (hprior : π.information = j₀ • (1 : Mat))
    (hc : 0 ≤ c)
    (hbudget : ∀ i, (T ∩ S i).Nonempty → (Real.exp (2 * ρ i) - 1) * (n i : ℝ) = t)
    (hT : T.Nonempty)
    (hw : ∀ i, (T ∩ S i).Nonempty → (T ∩ S i).card = r)
    (hq : ∀ j ∈ T, (Finset.univ.filter fun i => j ∈ S i).card = count)
    (hraw : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = c • coordinateMask (S i)) :
    let R := rectangularOperatorMatrix (coordinateRestriction T)
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ENNReal.ofReal (F.loss π R B)) =
      ENNReal.ofReal ((T.card : ℝ) / (j₀ + c * count * min 1 (t / r))) := by
  intro R
  have hi := F.integrable_of_constant h π (fun i => c • coordinateMask (S i)) hraw
  let D := F.problem h π hi hρ
  refine ((F.design h π hi hρ).value
    (fun J => ENNReal.ofReal (Matrix.trace (R * J⁻¹ * Rᵀ)))).symm.trans ?_
  refine D.balanced_value T S hj (π.fisher.trans hprior) hc hbudget hT hw hq ?_
  filter_upwards [π.ae_interior,hraw] with θ hθ he i
  exact (F.problem_information h π hi hρ hθ i).trans (he i)

variable {Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (K : Kernel (∀ i, Dataset (X i) (n i)) Ω) [IsMarkovKernel K] (hK : IsPrivateTranscript K ρ)

include hK

/-- Linear targets are evaluated using the raw matrices on the original domain. -/
theorem linearVanTrees (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
    (L : E p →L[ℝ] E d) (f : Ω → E d) (hf : Measurable f) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (F.loss π (rectangularOperatorMatrix L) B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - L θ‖^2)
        ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  have he : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  have hv := F.functionalVanTrees K h π hi hρ hK L L.contDiff.contDiffOn f hf
  simp only [he, integral_const, probReal_univ, one_smul] at hv
  exact hv

/-- No width, balance or equal-budget assumption is needed for this bound. -/
theorem target_coverage (T : Finset (Fin p)) (S : ι → Finset (Fin p))
    {j₀ b : ℝ} (hj : 0 < j₀) (hprior : (j₀ • (1 : Mat) - π.information).PosSemidef)
    (hT : T.Nonempty) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hb : 0 ≤ b)
    (hcap : ∑ i, c i * min ((T ∩ S i).card : ℝ) ((Real.exp (2 * ρ i) - 1) * (n i : ℝ))
      ≤ (T.card : ℝ) * b)
    (hraw : ∀ᵐ θ ∂π.law, ∀ i, (c i • coordinateMask (S i) - F.info θ i).PosSemidef)
    (f : Ω → E T.card) (hf : Measurable f) :
    ENNReal.ofReal ((T.card : ℝ) / (j₀ + b)) ≤ ∫⁻ θ, ∫⁻ g,
      ENNReal.ofReal (‖f g - coordinateRestriction T θ‖^2)
      ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  have hi (i) := F.integrable_of_bound h π i (c i • coordinateMask (S i)) (hraw.mono fun _ hx => hx i)
  let D := F.problem h π hi hρ
  have he : D.J₀ = π.information := π.fisher
  let R := rectangularOperatorMatrix (coordinateRestriction T)
  refine le_trans ?_ (F.linearVanTrees h π hρ K hK hi (coordinateRestriction T) f hf)
  refine le_trans ?_ ((F.design h π hi hρ).value
    (fun J => ENNReal.ofReal (Matrix.trace (R * J⁻¹ * Rᵀ)))).le
  refine D.target_coverage T S (he.symm ▸ π.posDef) hj (he.symm ▸ hprior) hT c hc hb hcap ?_
  filter_upwards [π.ae_interior,hraw] with θ hθ hu i
  rw [F.problem_information h π hi hρ hθ]
  exact hu i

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
theorem balancedTarget (f : Ω → E V.card) (hf : Measurable f) :
    ENNReal.ofReal ((V.card : ℝ) /
      (j₀ + (n₀ : ℝ) / σ^2 * count * min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  refine hK.dominatedBalancedTarget π hρ (F.records h) V S hj hσ hprior hsize hcost hv hr
    hwidth hcount ?_ f hf
  filter_upwards [π.ae_interior,hraw] with θ hθ hb
  rwa [F.info_interior h π hθ]

/-- When the prior term is dominated, the second display of III.7 holds
with constant one half. Dominance forces positive coverage and a positive sample size cap. -/
theorem balancedTarget_rate (hdom : j₀ ≤ (n₀ : ℝ) / σ^2 * count *
    min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r)) (f : Ω → E V.card) (hf : Measurable f) :
    ENNReal.ofReal (σ^2 / 2 * max ((V.card : ℝ) / (count * (n₀ : ℝ)))
      ((V.card : ℝ) * r / (count * (Real.exp (2 * ρ₀) - 1) * (n₀ : ℝ)^2))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  refine hK.dominatedBalancedTarget_rate π hρ (F.records h) V S hj hσ hprior hsize hcost hv hr
    hwidth hcount ?_ hdom f hf
  filter_upwards [π.ae_interior,hraw] with θ hθ hb
  rwa [F.info_interior h π hθ]

end Balanced

end SiteSample
end FormalDP
end
