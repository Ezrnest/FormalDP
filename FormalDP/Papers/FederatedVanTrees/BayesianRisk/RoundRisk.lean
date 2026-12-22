import FormalDP.Papers.FederatedVanTrees.Allocation.CommutingDesign
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.RawExperiment
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.RoundInformation
import FormalDP.Statistics.VanTrees.KernelRisk

/-!
# Bayes risk in the original multi-round model

Start with individual densities and local scores. The only protocol
condition is privacy of the original public history. Neither a dominating
law for the transcript nor hypotheses on its density or score are needed.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol

namespace FederatedSample
variable {p : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {U : Set (E p)} (F : FederatedSample U X n)

/-- Assumption 1(iii) suffices for Bochner integrability of the matrix field. -/
theorem integrable_matrix (π : Measure (E p)) (hi : ∀ i, Integrable (fun θ =>
    ‖fisherInformation ((RegularExperiment.independent (F i)).score θ)‖) π)
    (i : ι) : Integrable (fun θ => F.info θ i) π := by
  let μ := fun i j => (F i j).law
  let s := fun θ i j => (F i j).score θ
  have hm := FederatedProtocol.clientFisher_stronglyMeasurable μ s
    (fun i j => (F i j).measurable_score) i
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp
    (FederatedProtocol.integrable_clientFisher μ s (fun i j => (F i j).measurable_score) π hi i)

variable [Fintype ι]

/-- Joint experiment of all records before any interaction. -/
def input : RegularExperiment U ((i : ι) → Dataset (X i) (n i)) :=
  RegularExperiment.independent (fun i => RegularExperiment.independent (F i))

theorem input_trace_integrable (π : Measure (E p)) (hi : ∀ i, Integrable (fun θ =>
    ‖fisherInformation ((RegularExperiment.independent (F i)).score θ)‖) π) :
    Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (F.input.score θ)))) π := by
  have he (θ : E p) : operatorMatrix p (fisherInformation (F.input.score θ)) =
      ∑ i, F.info θ i := by
    rw [input, RegularExperiment.independent_fisher, map_sum]
    rfl
  simp_rw [he, Matrix.trace_sum]
  exact integrable_finsetSum _ fun i _ =>
    (Matrix.traceLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap.integrable_comp
      (F.integrable_matrix π hi i)

end FederatedSample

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
variable {U : Set (E p)} (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (hs : tsupport q ⊆ U) (hρ : ∀ i, 0 ≤ ρ i)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))
section Heterogeneous
variable (hP : P.IsPrivate T ρ) (F : FederatedSample U X n)
    (hi : ∀ i, Integrable (fun θ =>
      ‖fisherInformation ((RegularExperiment.independent (F i)).score θ)‖) (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))

/-- Canonical allocation of this protocol, formed from the marginal
channels of the original public history, parameter by parameter. -/
def realizedAllocation (T : RoundHorizon) (θ : E p) :=
  P.siteAllocation (fun i j => (F i j).law θ) (fun i j => (F i j).score θ) T

include hρ hP hi in
/-- The measured allocation is feasible and reproduces exactly the prior
plus the integrated conditional Fisher information of the public record. -/
theorem realizedAllocation_spec :
    let D := F.problem q hc hI hρ (F.integrable_matrix πq hi)
    P.realizedAllocation F T ∈ D.feasible ∧
      D.total (P.realizedAllocation F T) = Jπ + F.input.outputInformation (P.releaseKernel T) πq := by
  intro D
  have ha (θ : E p) := P.matrix_allocation (fun i j => (F i j).law θ)
    (fun i j => (F i j).score θ) hρ hP
  constructor
  · intro i
    exact ⟨P.siteAllocation_stronglyMeasurable (fun i j => (F i j).law) (fun θ i j => (F i j).score θ)
      (fun i j => (F i j).measurable_score) T i, fun θ => (ha θ).2 i⟩
  · have he (θ : E p) : allocatedFisher D.J (P.realizedAllocation F T) θ =
        operatorMatrix p (fisherInformation (kernelScore (F.input.score θ) (P.releaseKernel T))) :=
      (ha θ).1.symm
    unfold AllocationData.total allocationInformation
    simp_rw [he]
    rfl

include hs hi in
/-- B.1 on the original public law. The statistical assertion is independent
of the privacy condition and holds for arbitrary finite interaction. -/
theorem observed_matrix (T : RoundHorizon) (ψ : E p → E d)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ)
    (hD : Integrable (fderiv ℝ ψ) πq)
    (f : RoundHorizon.Output G (Batch ι M A) T → E d) (hf : Measurable f)
    (he : MemLp (fun z : E p × RoundHorizon.Output G (Batch ι M A) T => f z.2 - ψ z.1)
      2 (πq ⊗ₘ (P.releaseKernel T ∘ₖ F.input.law))) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    (operatorMatrix d (secondMoment
       (fun z : E p × RoundHorizon.Output G (Batch ι M A) T => f z.2 - ψ z.1) he) -
      L * (Jπ + F.input.outputInformation (P.releaseKernel T) πq)⁻¹ * Lᵀ).PosSemidef :=
  F.input.vanTrees_kernel_matrix (P.releaseKernel T) q hc hI hs (F.input_trace_integrable πq hi)
    ψ hψ hD f hf he

include hs hi in
/-- Extended version of B.1 on the original public law, valid for every
linear contrast even when other directions have infinite risk. -/
theorem observed_contrast (T : RoundHorizon) (ψ : E p → E d)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq)
    (f : RoundHorizon.Output G (Batch ι M A) T → E d) (hf : Measurable f) {r : ℕ} (C : E d →L[ℝ] E r) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    let A := rectangularOperatorMatrix C
    ENNReal.ofReal (Matrix.trace (A *
      (L * (Jπ + F.input.outputInformation (P.releaseKernel T) πq)⁻¹ * Lᵀ) * Aᵀ)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖C (f g - ψ θ)‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq :=
  F.input.vanTrees_kernel_contrast (P.releaseKernel T) q hc hI hs (F.input_trace_integrable πq hi)
    ψ hψ hD f hf hm C

include hs hP hi hρ

/-- B.2 in the original observation model with a rectangular target. -/
theorem functionalVanTrees (ψ : E p → E d)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : Hist → E d) (hf : Measurable f) :
    let D := F.problem q hc hI hρ (F.integrable_matrix πq hi)
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq := by
  intro D L
  obtain ⟨hb, he⟩ := P.realizedAllocation_spec q hc hI hρ hP F hi
  refine le_trans (iInf₂_le _ hb) ?_
  unfold AllocationData.loss
  rw [he]
  exact F.input.vanTrees_kernel_trace (P.releaseKernel T) q hc hI hs (F.input_trace_integrable πq hi)
    ψ hψ hD f hf hm

/-- The attained finite-dimensional dual value of the functional bound. -/
theorem functionalVanTrees_dual (ψ : E p → E d)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : Hist → E d) (hf : Measurable f) :
    let D := F.problem q hc hI hρ (F.integrable_matrix πq hi)
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    ENNReal.ofReal (⨆ Y, D.dual L Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq := by
  intro D L
  rw [← D.functional_dual (c1Prior_fisher_posDef q hc hI) L]
  exact P.functionalVanTrees q hc hI hs hρ hP F hi ψ hψ hm hD f hf

/-- B.3, retaining the rank-one closed form and a scalar decision. -/
theorem scalarVanTrees (ψ : E p → E 1)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (f : Hist → ℝ) (hf : Measurable f) :
    let D := F.problem q hc hI hρ (F.integrable_matrix πq hi)
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    ENNReal.ofReal (Matrix.trace (L * D.scalarInformation⁻¹ * Lᵀ)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ 0)^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq := by
  intro D L
  let g := fun x => WithLp.toLp 2 (fun _ : Fin 1 => f x)
  have hg : Measurable g := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_lambda _ fun _ => hf)
  have he (θ : E p) (x : Hist) : ‖g x - ψ θ‖^2 = (f x - ψ θ 0)^2 := by
    simp [g, EuclideanSpace.norm_sq_eq]
  rw [← D.scalar_closed (c1Prior_fisher_posDef q hc hI) L]
  simp_rw [← he]
  exact P.functionalVanTrees q hc hI hs hρ hP F hi ψ hψ hm hD g hg

/-- III.4 with the extended trace inverse and the paper's original transcript. -/
theorem matrixVanTrees (f : Hist → E p) (hf : Measurable f) :
    let D := F.problem q hc hI hρ (F.integrable_matrix πq hi)
    federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq := by
  intro D
  let I := ContinuousLinearMap.id ℝ (E p)
  have he : fderiv ℝ I = fun _ => I := funext fun _ => I.hasFDerivAt.fderiv
  have hu := P.functionalVanTrees_dual q hc hI hs hρ hP F hi I
    (fun θ _ => I.differentiableAt) I.continuous.measurable
    (by rw [he]; exact integrable_const _) f hf
  rw [(D.exact_matrix_dual (c1Prior_fisher_posDef q hc hI)).1]
  have hid : rectangularOperatorMatrix I = 1 := LinearMap.toMatrix_id _
  have hi' (θ : E p) : I θ = θ := rfl
  simpa only [he, integral_const, probReal_univ, one_smul, hid, hi'] using hu

/-- The heterogeneous trace inequality, including empty local samples. -/
theorem heterogeneousVanTrees (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂πq) + (Jπ).trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq := by
  exact ((F.problem q hc hI hρ (F.integrable_matrix πq hi)).trace_lower (c1Prior_fisher_posDef q hc hI)).trans
    (P.matrixVanTrees q hc hI hs hρ hP F hi f hf)

end Heterogeneous

variable {W : Type*} [MeasurableSpace W]
    (P₀ : RoundProtocol G (fun i => Dataset W (n i)) H M A)

include hs hρ in
/-- III.2 directly from a single regular record law and Assumption 1(iii). -/
theorem vanTrees (hP : P₀.IsPrivate T ρ) (M₀ : RegularExperiment U W)
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • fisherInformation (M₀.score θ)‖) πq)
    (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (fisherInformation (M₀.score θ)) ∂πq) + (Jπ).trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (M₀.law θ) (n i))).bind (P₀.releaseKernel T) ∂πq := by
  let F : FederatedSample U (fun _ : ι => W) n := fun _ _ => M₀
  have he (θ : E p) (i : ι) :
      fisherInformation ((RegularExperiment.independent (F i)).score θ) =
        (n i : ℝ) • fisherInformation (M₀.score θ) := by
    rw [RegularExperiment.independent_fisher]
    simp only [F, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ (n i) (fisherInformation (M₀.score θ))).symm
  have hi' (i : ι) : Integrable (fun θ =>
      ‖fisherInformation ((RegularExperiment.independent (F i)).score θ)‖) πq := by
    simp_rw [he]
    exact hi i
  have he' (θ : E p) : F.info θ =
      fun i => operatorMatrix p ((n i : ℝ) • fisherInformation (M₀.score θ)) := by
    funext i
    rw [FederatedSample.info, he]
  have h := P₀.heterogeneousVanTrees q hc hI hs hρ hP F hi' f hf
  simp_rw [he', heterogeneousTraceBudget_iid] at h
  exact h

section Balanced
variable (hP : P.IsPrivate T ρ) (F : FederatedSample U X n)
    (V : Finset (Fin p)) (S : ι → Finset (Fin p)) {r count : ℕ}
    {j₀ σ ρ₀ : ℝ} {n₀ : ℕ} (hj : 0 < j₀) (hσ : 0 < σ)
    (hprior : (j₀ • (1 : Matrix (Fin p) (Fin p) ℝ) -
      operatorMatrix p (fisherInformation (c1PriorScore q hc hI))).PosSemidef)
    (hsize : ∀ i, n i ≤ n₀) (hcost : ∀ i, ρ i ≤ ρ₀)
    (hv : V.Nonempty) (hr : 0 < r)
    (hwidth : ∀ i, (V ∩ S i).Nonempty → (V ∩ S i).card = r)
    (hcount : ∀ j ∈ V, (Finset.univ.filter fun i => j ∈ S i).card = count)
    (hraw : ∀ᵐ θ ∂(volume.withDensity (fun θ => (q θ : ℝ≥0∞))), ∀ i,
      (((n₀ : ℝ) / σ^2) • coordinateMask (S i) - F.info θ i).PosSemidef)
include hs hρ hP hj hσ hprior hsize hcost hv hr hwidth hcount hraw

/-- Corollary III.7 on the original histories. Upper bounds on the client
sizes, costs and raw information suffice. The raw matrices can vary with
the parameter, and no separate integrability hypothesis is needed. -/
theorem balancedTarget (f : Hist → E V.card) (hf : Measurable f) :
    ENNReal.ofReal ((V.card : ℝ) /
      (j₀ + (n₀ : ℝ) / σ^2 * count * min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq := by
  have hi (i : ι) := F.integrable_info_of_ae_bound πq i
    (((n₀ : ℝ) / σ^2) • coordinateMask (S i)) (hraw.mono fun _ h => h i)
  let D := F.problem q hc hI hρ hi
  let L := coordinateRestriction V
  have he : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  have h := P.functionalVanTrees q hc hI hs hρ hP F (F.integrable_operator q hi)
    L (fun _ _ => L.differentiableAt) L.continuous.measurable
    (by rw [he]; exact integrable_const _) f hf
  simp only [he, integral_const, probReal_univ, one_smul] at h
  have hρ₀ : 0 ≤ ρ₀ := let i := Classical.arbitrary ι; (hρ i).trans (hcost i)
  have ht : 0 ≤ Real.exp (2 * ρ₀) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  apply le_trans _ h
  refine D.balanced_coverage V S (c1Prior_fisher_posDef q hc hI) hj hprior (by positivity)
    (mul_nonneg ht (Nat.cast_nonneg _)) ?_ hv hr hwidth hcount hraw
  intro i
  change (Real.exp (2 * ρ i) - 1) * (n i : ℝ) ≤ _
  refine mul_le_mul (sub_le_sub ?_ le_rfl) (Nat.cast_le.mpr (hsize i)) (Nat.cast_nonneg _) ht
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcost i) (by norm_num))

/-- When the prior term is dominated, the second display of III.7 holds
with constant one half. Dominance forces positive coverage and a positive sample size cap. -/
theorem balancedTarget_rate (hdom : j₀ ≤ (n₀ : ℝ) / σ^2 * count *
    min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r)) (f : Hist → E V.card) (hf : Measurable f) :
    ENNReal.ofReal (σ^2 / 2 * max ((V.card : ℝ) / (count * (n₀ : ℝ)))
      ((V.card : ℝ) * r / (count * (Real.exp (2 * ρ₀) - 1) * (n₀ : ℝ)^2))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq := by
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
    (P.balancedTarget q hc hI hs hρ hP F V S hj hσ hprior hsize hcost hv hr hwidth hcount hraw f hf)

end Balanced

section Diagonal
variable (hP : P.IsPrivate T ρ) (F : FederatedSample U X n)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

include hs hρ hP

/-- Isotropic Bayes bound, retaining the exact client penalties even for
different sample sizes and unbounded budgets. -/
theorem isotropicVanTrees (hp : 0 < p) {r : ℝ} (hr : 0 < r)
    (hj : Jπ = r • (1 : Mat)) (c : ι → ℝ) (hc' : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂πq, ∀ i, F.info θ i = c i • (1 : Mat))
    (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ) /
      (r + ∑ i, c i * min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ) / p))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq := by
  have hi (i : ι) := F.integrable_info_of_ae_bound πq i (c i • (1 : Mat))
    (he.mono fun _ h => by rw [h i, sub_self]; exact Matrix.PosSemidef.zero)
  let D := F.problem q hc hI hρ hi
  exact (D.isotropic_value hp hr hj c hc' he).symm.trans_le
    (P.matrixVanTrees q hc hI hs hρ hP F (F.integrable_operator q hi) f hf)

/-- Identity target with a common diagonal basis. The prior entries
are positive by prior regularity and the data entries are nonnegative
by positivity of information. -/
theorem coordinatewiseVanTrees (u : Fin p → ℝ) (hj : Jπ = Matrix.diagonal u)
    (a : ι → Fin p → ℝ) (he : ∀ᵐ θ ∂πq, ∀ i, F.info θ i = Matrix.diagonal (a i))
    (f : Hist → E p) (hf : Measurable f) :
    (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
      (∀ j, 0 ≤ b i j ∧ b i j ≤ if 0 < a i j then 1 else 0) ∧
        ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
      ENNReal.ofReal (∑ j, 1 / (u j + ∑ i, a i j * b i j))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq := by
  have hi (i : ι) := F.integrable_info_of_ae_bound πq i (Matrix.diagonal (a i))
    (he.mono fun _ h => by rw [h i, sub_self]; exact Matrix.PosSemidef.zero)
  let D := F.problem q hc hI hρ hi
  have hu (j : Fin p) : 0 < u j := by
    simpa [hj] using (c1Prior_fisher_posDef q hc hI).diag_pos (i := j)
  obtain ⟨θ,hθ⟩ := he.exists
  have ha (i : ι) (j : Fin p) : 0 ≤ a i j := by
    simpa [hθ i] using (F.info_posSemidef θ i).diag_nonneg (i := j)
  have hx := (D.coordinatewise_value u hu hj a ha he).symm.trans_le
    (P.matrixVanTrees q hc hI hs hρ hP F (F.integrable_operator q hi) f hf)
  simp only [AllocationData.fractions, Set.mem_setOf, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx
  exact hx

/-- The target allocation preceding III.7 without any balance conditions. -/
theorem coordinateTarget (u : Fin p → ℝ) (hj : Jπ = Matrix.diagonal u)
    (V : Finset (Fin p)) (S : ι → Finset (Fin p)) (c : ι → ℝ) (hc' : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂πq, ∀ i, F.info θ i = c i • coordinateMask (S i))
    (f : Hist → E V.card) (hf : Measurable f) :
    (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
      (∀ j, 0 ≤ b i j ∧ b i j ≤ if j ∈ S i then 1 else 0) ∧
        ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
      ENNReal.ofReal (∑ j ∈ V,
        1 / (u j + ∑ i ∈ Finset.univ.filter (fun i => j ∈ S i), c i * b i j))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂πq := by
  have hi (i : ι) := F.integrable_info_of_ae_bound πq i (c i • coordinateMask (S i))
    (he.mono fun _ h => by rw [h i, sub_self]; exact Matrix.PosSemidef.zero)
  let D := F.problem q hc hI hρ hi
  have hu (j : Fin p) : 0 < u j := by
    simpa [hj] using (c1Prior_fisher_posDef q hc hI).diag_pos (i := j)
  let L := coordinateRestriction V
  have hd : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  have h := P.functionalVanTrees q hc hI hs hρ hP F (F.integrable_operator q hi)
    L (fun _ _ => L.differentiableAt) L.continuous.measurable
    (by rw [hd]; exact integrable_const _) f hf
  simp only [hd, integral_const, probReal_univ, one_smul] at h
  exact (D.target_value u hu hj V S c hc' he).symm.trans_le h

end Diagonal


end RoundProtocol
end FormalDP
end
