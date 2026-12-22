import FormalDP.Papers.FederatedVanTrees.BayesianRisk.ScoreSample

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
namespace IsPrivateTranscript
variable {p d : ℕ} {ι V : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace V]
    [MeasurableSpace.CountablyGenerated V] {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {P : Kernel (∀ i, Dataset (X i) (n i)) V} [IsMarkovKernel P]
variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (hρ : ∀ i, 0 ≤ ρ i)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))
variable (hcompact : HasCompactSupport q)
section Heterogeneous
variable (hP : IsPrivateTranscript P ρ) (F : ScoreSample p X n)
variable (hi : ∀ i, Integrable (fun θ => ‖fisherInformation (F.siteScore θ i)‖)
    (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))
include hcompact hP hi hρ

/-- B.2 from the integrated raw score identity, before imposing any
pointwise differentiability condition on the data or transcript. -/
theorem integratedFunctionalVanTrees
    (hb : BayesScoreIdentity F.input (c1PriorScore q hc hI) F.inputScore)
    (ψ : E p → E d)
    (hψ : DifferentiableOn ℝ ψ (tsupport q)) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : V → E d) (hf : Measurable f) :
    let D := F.problem q hc hI hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind P ∂πq := by
  intro D L
  obtain ⟨hB, he⟩ := hP.scoreAllocation_spec q hc hI hρ F hi
  refine le_trans (iInf₂_le _ hB) ?_
  unfold AllocationData.loss
  rw [he]
  exact BayesScoreIdentity.channel_trace F.input q hc hI F.inputScore hb
    P F.measurable_inputScore (F.input_integrable q hi)
    ψ hψ hD hm hcompact f hf

variable (hs : F.Regular q)
include hs

/-- B.2 in the original observation model with a rectangular target. -/
theorem testFunctionalVanTrees (ψ : E p → E d)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : V → E d) (hf : Measurable f) :
    let D := F.problem q hc hI hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind P ∂πq := by
  apply hP.integratedFunctionalVanTrees q hc hI hρ hcompact F hi _
    ψ (fun θ hθ => (hψ θ hθ).differentiableWithinAt) hm hD f hf
  exact HasTestScoreAt.bayes_identity F.input q hc hI F.inputScore (F.input_derivative q hs)
    F.measurable_inputScore.aestronglyMeasurable (F.input_integrable q hi)

/-- The attained finite-dimensional dual value of the functional bound. -/
theorem testFunctionalVanTrees_dual (ψ : E p → E d)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : V → E d) (hf : Measurable f) :
    let D := F.problem q hc hI hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    ENNReal.ofReal (⨆ Y, D.dual L Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind P ∂πq := by
  intro D L
  rw [← D.functional_dual (c1Prior_fisher_posDef q hc hI) L]
  exact hP.testFunctionalVanTrees q hc hI hρ hcompact F hi hs ψ hψ hm hD f hf

/-- B.3, retaining the rank-one closed form and a scalar decision. -/
theorem testScalarVanTrees (ψ : E p → E 1)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : V → ℝ) (hf : Measurable f) :
    let D := F.problem q hc hI hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    ENNReal.ofReal (Matrix.trace (L * D.scalarInformation⁻¹ * Lᵀ)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ 0)^2) ∂(Measure.pi (F.law θ)).bind P ∂πq := by
  intro D L
  let g := fun x => WithLp.toLp 2 (fun _ : Fin 1 => f x)
  have hg : Measurable g := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_lambda _ fun _ => hf)
  have he (θ : E p) (x : V) : ‖g x - ψ θ‖^2 = (f x - ψ θ 0)^2 := by
    simp [g, EuclideanSpace.norm_sq_eq]
  rw [← D.scalar_closed (c1Prior_fisher_posDef q hc hI) L]
  simp_rw [← he]
  exact hP.testFunctionalVanTrees q hc hI hρ hcompact F hi hs ψ hψ hm hD g hg

/-- III.4 with the extended trace inverse and the paper's original transcript. -/
theorem testMatrixVanTrees (f : V → E p) (hf : Measurable f) :
    let D := F.problem q hc hI hρ hi
    federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind P ∂πq := by
  intro D
  let I := ContinuousLinearMap.id ℝ (E p)
  have he : fderiv ℝ I = fun _ => I := funext fun _ => I.hasFDerivAt.fderiv
  have hu := hP.testFunctionalVanTrees_dual q hc hI hρ hcompact F hi hs I
    (fun θ _ => I.differentiableAt) I.continuous.measurable
    (by rw [he]; exact integrable_const _) f hf
  rw [(D.exact_matrix_dual (c1Prior_fisher_posDef q hc hI)).1]
  have hid : rectangularOperatorMatrix I = 1 := LinearMap.toMatrix_id _
  have hi' (θ : E p) : I θ = θ := rfl
  simpa only [he, integral_const, probReal_univ, one_smul, hid, hi'] using hu

/-- The heterogeneous trace inequality, including empty local samples. -/
theorem testHeterogeneousVanTrees (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (fun i => operatorMatrix p (fisherInformation (F.siteScore θ i))) ∂πq) + (Jπ).trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind P ∂πq := by
  exact ((F.problem q hc hI hρ hi).trace_lower (c1Prior_fisher_posDef q hc hI)).trans
    (hP.testMatrixVanTrees q hc hI hρ hcompact F hi hs f hf)

end Heterogeneous

variable {W : Type*} [MeasurableSpace W]
    {P₀ : Kernel (∀ i, Dataset W (n i)) V} [IsMarkovKernel P₀]

include hcompact hρ in
/-- III.2 directly from test derivatives of a single record law. -/
theorem testVanTrees (hP : IsPrivateTranscript P₀ ρ) (K : Kernel (E p) W) [IsMarkovKernel K]
    (s : ∀ θ, Score (K θ) p) (hm : Measurable (fun z : E p × W => (s z.1).toFun z.2))
    (hs : ∀ θ, q θ ≠ 0 → HasTestScoreAt K θ (s θ))
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • fisherInformation (s θ)‖) πq)
    (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (fisherInformation (s θ)) ∂πq) + (Jπ).trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (K θ) (n i))).bind P₀ ∂πq := by
  let F : ScoreSample p (fun _ : ι => W) n := {
    record := fun _ _ => K
    score := fun θ _ _ => s θ
    measurable := fun _ _ => hm
  }
  have he (θ : E p) (i : ι) :
      fisherInformation (F.siteScore θ i) =
        (n i : ℝ) • fisherInformation (s θ) := by
    change fisherInformation (independentScore (fun _ : Fin (n i) => K θ)
      (fun _ => s θ)) = _
    rw [independentScore_fisher]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ (n i) (fisherInformation (s θ))).symm
  have hi' (i : ι) : Integrable (fun θ =>
      ‖fisherInformation (F.siteScore θ i)‖) πq := by
    simp_rw [he]
    exact hi i
  have h := hP.testHeterogeneousVanTrees q hc hI hρ hcompact F hi'
    (fun θ hθ _ _ => hs θ hθ) f hf
  simp_rw [he, heterogeneousTraceBudget_iid] at h
  exact h

end IsPrivateTranscript
end FormalDP
end
