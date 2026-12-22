import FormalDP.Papers.FederatedVanTrees.Records.DirectProtocol
import FormalDP.Papers.FederatedVanTrees.Records.RecordCoverage
import FormalDP.PrivateStatistics.PublicRealization

/-!
# Minimax forms on the original heterogeneous samples

A prior supported on the parameter domain gives a lower bound for
the worst-case risk over that domain. No information assumptions
are made outside it. All four forms of observation are included
in the infimum, with the original record as privacy unit.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace RecordSample

variable {p d : ℕ} {ι : Type*} {n : ι → ℕ} {D : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] {Θ : Set (E p)} {ρ : ι → ℝ}
    (F : RecordSample Θ D)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ
variable [Fintype ι] (π : CompactPrior Θ)

omit [Fintype ι] in
theorem prior_average_le_sup (r : E p → ℝ≥0∞) :
    (∫⁻ θ, r θ ∂π.law) ≤ ⨆ θ ∈ Θ, r θ := by
  calc
    _ ≤ ∫⁻ _θ, (⨆ θ ∈ Θ, r θ) ∂π.law := by
      apply lintegral_mono_ae
      filter_upwards [π.ae_interior] with θ hθ
      exact le_iSup₂_of_le θ (interior_subset hθ) le_rfl
    _ = _ := by simp

theorem minimax_of_bayes {Y : Type*} [MeasurableSpace Y] [NormedAddCommGroup Y]
    (ψ : E p → Y) {b : ℝ≥0∞}
    (hb : ∀ P : PublicEstimator D ρ Y, b ≤ ∫⁻ θ, P.risk (F.law θ) (ψ θ) ∂π.law) :
    b ≤ publicMinimaxRisk ρ Θ F.law ψ :=
  le_iInf fun P => (hb P).trans (prior_average_le_sup π _)

variable [∀ i j, StandardBorelSpace (D i j)] (h : F.HasFiniteInformation)
    (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law) (hρ : ∀ i, 0 ≤ ρ i)
include h hi hρ

/-- Minimax form of III.4. The design optimum is a lower bound,
with no assertion that a protocol attains the optimal design. -/
theorem matrix_minimax :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) ≤
      publicMinimaxRisk ρ Θ F.law id := by
  refine F.minimax_of_bayes π id fun P => ?_
  obtain ⟨_,h₁,h₂⟩ := P.protocol.direct_matrix_van_trees P.observation P.stops hρ P.privacy
    F h π hi P.read P.measurable
  exact h₁.trans h₂

theorem dual_minimax :
    ENNReal.ofReal (⨆ Y : Mat, F.dual π ρ 1 Y) ≤ publicMinimaxRisk ρ Θ F.law id :=
  (F.exact_matrix_dual h π hi hρ).1.symm.trans_le (F.matrix_minimax π h hi hρ)

/-- B.2 with rectangular differentiable targets and the actual
product sampling law. -/
theorem functional_minimax (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ENNReal.ofReal (F.loss π L B)) ≤
      publicMinimaxRisk ρ Θ F.law ψ := by
  intro L
  refine F.minimax_of_bayes π ψ fun P => ?_
  obtain ⟨_,h₁,h₂⟩ := P.protocol.direct_functional_van_trees P.observation P.stops hρ P.privacy
    F h π hi ψ hψ P.read P.measurable
  exact h₁.trans h₂

theorem linear_minimax (L : E p →L[ℝ] E d) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (F.loss π (rectangularOperatorMatrix L) B)) ≤
      publicMinimaxRisk ρ Θ F.law L := by
  classical
  exact F.minimax_of_bayes π L fun P =>
    F.linearVanTrees h π hρ P.kernel P.private_transcript hi L P.read P.measurable

theorem scalar_minimax (ψ : E p → ℝ) (hψ : ContDiffOn ℝ 1 ψ Θ) :
    let a := (∫ θ, gradient ψ θ ∂π.law)
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal ((fun i => a i) ⬝ᵥ (J⁻¹ *ᵥ fun i => a i)) ≤ publicMinimaxRisk ρ Θ F.law ψ := by
  classical
  intro a J
  refine F.minimax_of_bayes π ψ fun P => ?_
  unfold PublicEstimator.risk
  simp only [Real.norm_eq_abs, sq_abs]
  exact F.scalarVanTrees P.kernel h π hi hρ P.private_transcript ψ hψ P.read P.measurable

theorem trace_minimax :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) + π.information.trace)) ≤
      publicMinimaxRisk ρ Θ F.law id := by
  classical
  exact F.minimax_of_bayes π id fun P =>
    F.heterogeneousVanTrees P.kernel h π hi hρ P.private_transcript P.read P.measurable

omit hi in
/-- The nonuniform coverage form needs no extra prior integrability
hypothesis because the site information has a fixed upper envelope. -/
theorem coverage_minimax (T : Finset (Fin p)) (S : ι → Finset (Fin p))
    {j₀ b : ℝ} (hj : 0 < j₀) (hprior : (j₀ • (1 : Mat) - π.information).PosSemidef)
    (hT : T.Nonempty) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hb : 0 ≤ b)
    (hcap : ∑ i, c i * min ((T ∩ S i).card : ℝ) ((Real.exp (2 * ρ i) - 1) * (n i : ℝ))
      ≤ (T.card : ℝ) * b)
    (hraw : ∀ᵐ θ ∂π.law, ∀ i, (c i • coordinateMask (S i) - F.info θ i).PosSemidef) :
    ENNReal.ofReal ((T.card : ℝ) / (j₀ + b)) ≤
      publicMinimaxRisk ρ Θ F.law (coordinateRestriction T) := by
  classical
  exact F.minimax_of_bayes π (coordinateRestriction T) fun P =>
    F.target_coverage h π hρ P.kernel P.private_transcript T S hj hprior hT c hc hb hcap hraw
      P.read P.measurable

end RecordSample
end FormalDP
end
