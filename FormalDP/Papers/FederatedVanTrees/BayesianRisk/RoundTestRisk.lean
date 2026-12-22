import FormalDP.Papers.FederatedVanTrees.BayesianRisk.TranscriptTestRisk

/-!
# Federated van Trees bounds under test differentiation

These versions use arbitrary record kernels, with neither raw nor output
densities. At a boundary point with zero prior density the laws need not
be differentiable. Every loss is evaluated on the original public history.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol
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
variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (hρ : ∀ i, 0 ≤ ρ i)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))
variable (hcompact : HasCompactSupport q)
section Heterogeneous
variable (hP : P.IsPrivate T ρ) (F : ScoreSample p X n)
variable (hi : ∀ i, Integrable (fun θ => ‖fisherInformation (F.siteScore θ i)‖)
    (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))
include hcompact hP hi hρ

/-- B.2 from the integrated raw score identity, before imposing any
pointwise differentiability condition on the data or transcript. -/
theorem integratedFunctionalVanTrees
    (hb : BayesScoreIdentity F.input (c1PriorScore q hc hI) F.inputScore)
    (ψ : E p → E d)
    (hψ : DifferentiableOn ℝ ψ (tsupport q)) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : Hist → E d) (hf : Measurable f) :
    let D := F.problem q hc hI hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq :=
  (P.private_transcript hP).integratedFunctionalVanTrees q hc hI hρ hcompact F hi hb ψ hψ hm hD f hf

variable (hs : F.Regular q)
include hs

/-- B.2 in the original observation model with a rectangular target. -/
theorem testFunctionalVanTrees (ψ : E p → E d)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : Hist → E d) (hf : Measurable f) :
    let D := F.problem q hc hI hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq :=
  (P.private_transcript hP).testFunctionalVanTrees q hc hI hρ hcompact F hi hs ψ hψ hm hD f hf

/-- The attained finite-dimensional dual value of the functional bound. -/
theorem testFunctionalVanTrees_dual (ψ : E p → E d)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : Hist → E d) (hf : Measurable f) :
    let D := F.problem q hc hI hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    ENNReal.ofReal (⨆ Y, D.dual L Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq :=
  (P.private_transcript hP).testFunctionalVanTrees_dual q hc hI hρ hcompact F hi hs ψ hψ hm hD f hf

/-- B.3, retaining the rank-one closed form and a scalar decision. -/
theorem testScalarVanTrees (ψ : E p → E 1)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : Hist → ℝ) (hf : Measurable f) :
    let D := F.problem q hc hI hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    ENNReal.ofReal (Matrix.trace (L * D.scalarInformation⁻¹ * Lᵀ)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ 0)^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq :=
  (P.private_transcript hP).testScalarVanTrees q hc hI hρ hcompact F hi hs ψ hψ hm hD f hf

/-- III.4 with the extended trace inverse and the paper's original transcript. -/
theorem testMatrixVanTrees (f : Hist → E p) (hf : Measurable f) :
    let D := F.problem q hc hI hρ hi
    federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq :=
  (P.private_transcript hP).testMatrixVanTrees q hc hI hρ hcompact F hi hs f hf

/-- The heterogeneous trace inequality, including empty local samples. -/
theorem testHeterogeneousVanTrees (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (fun i => operatorMatrix p (fisherInformation (F.siteScore θ i))) ∂πq) + (Jπ).trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq :=
  (P.private_transcript hP).testHeterogeneousVanTrees q hc hI hρ hcompact F hi hs f hf

end Heterogeneous

variable {W : Type*} [MeasurableSpace W]
    (P₀ : RoundProtocol G (fun i => Dataset W (n i)) H M A)

include hcompact hρ in
/-- III.2 directly from test derivatives of a single record law. -/
theorem testVanTrees (hP : P₀.IsPrivate T ρ) (K : Kernel (E p) W) [IsMarkovKernel K]
    (s : ∀ θ, Score (K θ) p) (hm : Measurable (fun z : E p × W => (s z.1).toFun z.2))
    (hs : ∀ θ, q θ ≠ 0 → HasTestScoreAt K θ (s θ))
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • fisherInformation (s θ)‖) πq)
    (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (fisherInformation (s θ)) ∂πq) + (Jπ).trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (K θ) (n i))).bind (P₀.releaseKernel T) ∂πq :=
  (P₀.private_transcript hP).testVanTrees q hc hI hρ hcompact K s hm hs hi f hf

end RoundProtocol
end FormalDP
end
