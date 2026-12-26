import FormalDP.Statistics.DensityModels.BoundaryRisk
import FormalDP.Statistics.DensityModels.RegularSubmodel
import FormalDP.Papers.FederatedVanTrees.Regression.HeterogeneousRegression

/-!
# Prediction by restriction to a linear parameter subspace

A reduction preserves all recorded data, including the original design
variables. Only the unknown parameter and desired output are restricted.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
variable {r p : ℕ}

theorem adjoint_leftInverse_of_orthonormal (L : E r →L[ℝ] E p)
    (h : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) :
    Function.LeftInverse L.adjoint L := by
  have he : gram L = ContinuousLinearMap.id ℝ (E r) :=
    (operatorMatrix r).injective ((operatorMatrix_rectangular_gram L).trans
      (h.trans (LinearMap.toMatrix_id _).symm))
  intro x
  exact congrArg (fun A : E r →L[ℝ] E r => A x) he

theorem norm_of_orthonormal (L : E r →L[ℝ] E p)
    (h : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) (x : E r) :
    ‖L x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← L.adjoint_inner_right, adjoint_leftInverse_of_orthonormal L h x]

theorem adjoint_norm_le_of_orthonormal (L : E r →L[ℝ] E p)
    (h : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) (y : E p) :
    ‖L.adjoint y‖ ≤ ‖y‖ := by
  have hu := real_inner_le_norm (L (L.adjoint y)) y
  rw [← L.adjoint_inner_right, real_inner_self_eq_norm_sq, norm_of_orthonormal _ h] at hu
  nlinarith [norm_nonneg y, norm_nonneg (L.adjoint y)]

/-- Squared loss after projecting the error of an ambient estimator.
The optimization still ranges over all p-dimensional readouts. -/
def projectedMinimaxRisk {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (n : ι → ℕ) (ρ : ι → ℝ)
    (U : Set (E p)) (μ : E p → (i : ι) → Measure (Dataset (X i) (n i)))
    (R : E p →L[ℝ] E r) : ℝ≥0∞ :=
  ⨅ P : InteractiveEstimator X n ρ (E p), ⨆ θ ∈ U,
    ∫⁻ g, ENNReal.ofReal (‖R (P.read g - θ)‖^2)
      ∂(Measure.pi (μ θ)).bind (P.protocol.releaseKernel P.rounds)

/-- The target loss in IV.5 is the quadratic form of the orthogonal
projection whenever the columns of L are orthonormal. -/
theorem target_loss (L : E r →L[ℝ] E p) (x θ : E p) :
    ‖L.adjoint (x - θ)‖^2 = ⟪x - θ, L (L.adjoint (x - θ))⟫ := by
  rw [← real_inner_self_eq_norm_sq, real_inner_comm _ (x - θ), ← L.adjoint_inner_right]

/-- IV.5, `eq:app-target-domain-loss`. Composing the readout with
the embedding or its adjoint preserves both the transcript and the
loss. The two minimax risks agree even when they are infinite. -/
theorem projectedMinimaxRisk_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (n : ι → ℕ) (ρ : ι → ℝ)
    (U : Set (E p)) (μ : E p → (i : ι) → Measure (Dataset (X i) (n i)))
    (L : E r →L[ℝ] E p) (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) :
    projectedMinimaxRisk n ρ U μ L.adjoint = federatedMinimaxRisk n ρ U μ L.adjoint := by
  unfold projectedMinimaxRisk federatedMinimaxRisk
  apply le_antisymm
  · refine le_iInf fun P => iInf_le_of_le (P.map L L.continuous.measurable) ?_
    refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ hθ ?_
    apply lintegral_mono
    intro g
    change ENNReal.ofReal (‖L.adjoint (L (P.read g) - θ)‖^2) ≤ _
    rw [map_sub, adjoint_leftInverse_of_orthonormal L hL (P.read g)]
  refine le_iInf fun P => iInf_le_of_le (P.map L.adjoint L.adjoint.continuous.measurable) ?_
  refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ hθ ?_
  apply lintegral_mono
  intro g
  change ENNReal.ofReal (‖L.adjoint (P.read g) - L.adjoint θ‖^2) ≤
    ENNReal.ofReal (‖L.adjoint (P.read g - θ)‖^2)
  rw [map_sub]

/-- The empty target has identically zero loss, independent of the
observation law, the number of records and the admissible budgets. -/
theorem projectedMinimaxRisk_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (n : ι → ℕ) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i)
    (U : Set (E p)) (μ : E p → (i : ι) → Measure (Dataset (X i) (n i)))
    (R : E p →L[ℝ] E 0) : projectedMinimaxRisk n ρ U μ R = 0 := by
  have hz (v : E p) : R v = 0 := Subsingleton.elim _ _
  refine le_antisymm (iInf_le_of_le (InteractiveEstimator.constant n hρ 0) ?_) bot_le
  simp [hz]

namespace FederatedSample
variable {p d : ℕ} {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {U : Set (E p)}
    (F : FederatedSample U X n)
variable {V : Set (E r)} (L : E r →L[ℝ] E p) (hL : Set.MapsTo L V U)

def restrictParameter : FederatedSample V X n :=
  fun i j => (F i j).submodel L hL

omit [Fintype ι] in
theorem restrict_info (θ : E r) (i : ι) :
    (F.restrictParameter L hL).info θ i =
      (rectangularOperatorMatrix L)ᵀ * F.info (L θ) i * rectangularOperatorMatrix L := by
  simp only [info_eq_sum, restrictParameter, RegularExperiment.submodel_matrix,
    Matrix.mul_sum, Matrix.sum_mul]

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

include L hL in
theorem restrict_minimax {Y : Type*} [MeasurableSpace Y] [NormedAddCommGroup Y]
    (ψ : E p → Y) (φ : E r → Y) (h : ∀ u ∈ V, ψ (L u) = φ u) :
    federatedMinimaxRisk n ρ V (F.restrictParameter L hL).law φ ≤
      federatedMinimaxRisk n ρ U F.law ψ := by
  apply federatedMinimaxRisk_mono
  intro u hu
  exact ⟨L u, hL hu, rfl, (h u hu).symm⟩

open Filter Topology in
/-- Removing the sphere has no effect on the projected minimax risk.
The two suprema agree for each protocol before taking the infimum. -/
theorem projected_ball_eq {a : ℝ} (ha : 0 < a)
    (F : FederatedSample (Metric.closedBall (0 : E p) a) X n)
    (ρ : ι → ℝ) (R : E p →L[ℝ] E r) :
    projectedMinimaxRisk n ρ (Metric.ball 0 a) F.law R =
      projectedMinimaxRisk n ρ (Metric.closedBall 0 a) F.law R := by
  let M := RegularExperiment.independent (fun i => RegularExperiment.independent (F i))
  have hr : ∀ θ ∈ Metric.closedBall (0 : E p) a,
      ∃ v, ∀ᶠ t : ℝ in 𝓝[>] 0, θ + t • v ∈ Metric.ball 0 a := by
    intro θ hθ
    refine ⟨-θ,?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hθ
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
    change 0 < t at ht
    change t < (1 : ℝ) at ht'
    rw [Metric.mem_ball,dist_zero_right,smul_neg,← sub_eq_add_neg,← one_smul ℝ θ,
      smul_smul,mul_one,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht')]
    exact (mul_le_mul_of_nonneg_left hθ (sub_nonneg.mpr ht'.le)).trans_lt
      (by nlinarith [mul_pos ht ha])
  unfold projectedMinimaxRisk
  refine iInf_congr fun P => ?_
  exact (M.sup_risk_eq_of_rays (P.protocol.releaseKernel P.rounds)
    (fun θ g => ‖R (P.read g - θ)‖^2)
    (fun _ => (R.continuous.measurable.comp (P.measurable.sub measurable_const)).norm.pow_const _)
    Metric.ball_subset_closedBall hr (fun _ => by fun_prop)).symm

end FederatedSample

open CosinePrior FedRate

namespace FedGaussian
variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ι → ℕ} {ρ : ι → ℝ}
variable (P : (i : ι) → Fin (n i) → Measure (E p)) [∀ i j, IsProbabilityMeasure (P i j)]
    (hP : ∀ i j, MemLp id 2 (P i j))
    (S : ι → Matrix (Fin p) (Fin p) ℝ)
    (hS : ∀ i, (S i).PosSemidef) (hcov : ∀ i j, designMoment (P i j) = S i)
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (hρ : ∀ i, 0 ≤ ρ i)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

private theorem restrict_design (L : Matrix (Fin p) (Fin r) ℝ) (hL : Lᵀ * L = 1)
    (J : Mat) (h : L * Lᵀ * J * (L * Lᵀ) = 0) : Lᵀ * J * L = 0 := by
  have he := congrArg (fun A : Mat => Lᵀ * A * L) h
  have h₁ : Lᵀ * (L * Lᵀ) = Lᵀ := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
  have h₂ : (L * Lᵀ) * L = L := by rw [Matrix.mul_assoc, hL, Matrix.mul_one]
  rw [← Matrix.mul_assoc Lᵀ, ← Matrix.mul_assoc Lᵀ, h₁,
    Matrix.mul_assoc _ (L * Lᵀ), h₂, Matrix.mul_zero, Matrix.zero_mul] at he
  exact he

include hP hcov hσ hρ in
/-- IV.5, `prop:app-target-domain-prediction`. L is the isometric
embedding in the appendix. Its adjoint is the row map of the main text.
The readout is allowed to be any estimator of the r target coordinates. -/
theorem target (L : E r →L[ℝ] E p) (hr : 0 < r)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    (A : Finset ι) {N : ℕ} {s β C : ℝ} (hs : 0 < s) (hβ : 0 ≤ β) (hC : β ≤ C)
    (hrel : ∀ i ∈ A, S i = rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ ∧
      n i = N ∧ ρ i = β ∧ σ i = s)
    (hother : ∀ i ∉ A,
      let W := rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ
      W * S i * W = 0) :
    ENNReal.ofReal (capped 1 (s^2) (A.card * precision r N β) /
      (Real.pi^2 + factor C)) ≤
      federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ
        (Metric.closedBall 0 1) (regressionLaw P σ) L.adjoint := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let a := (Real.sqrt r)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have he : (r : ℝ) * a^2 = 1 := by
    rw [show a = (Real.sqrt r)⁻¹ from rfl, inv_pow, Real.sq_sqrt hr'.le, mul_inv_cancel₀ hr'.ne']
  have hm : Set.MapsTo L (cube r a) (Metric.closedBall 0 1) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, norm_of_orthonormal L hL]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    exact (norm_sq_le r a hu).trans_eq he
  let F := regressionSample P hP hσ (Metric.closedBall 0 1)
  let R := F.restrictParameter L hm
  let c (i : ι) := if i ∈ A then (s^2)⁻¹ * (N : ℝ) else 0
  have hj (θ : E r) (i : ι) :
      R.info θ i = c i • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have hu := client_info P hP S hcov hσ (Metric.closedBall 0 1) (L θ) i
    unfold R
    rw [FederatedSample.restrict_info, show F.info (L θ) i = _ from hu, Matrix.mul_smul, Matrix.smul_mul]
    by_cases hi : i ∈ A
    · obtain ⟨h1,h2,_,h4⟩ := hrel i hi
      rw [h1,h2,h4, ← Matrix.mul_assoc, hL, Matrix.one_mul, hL, show c i = _ from ite_eq_left hi,
        inv_pow, mul_comm]
    · rw [restrict_design _ hL _ (hother i hi), smul_zero, show c i = _ from ite_eq_right hi, zero_smul]
  have hf := factor_pos C
  have hp := precision_nonneg hr' (Nat.cast_nonneg N) hβ
  have he' := capped_lower hr' ha (pow_pos hs 2) hf.le
    (mul_nonneg (Nat.cast_nonneg A.card) hp)
  rw [he] at he'
  refine (ENNReal.ofReal_le_ofReal he').trans ?_
  refine le_trans ?_ (F.restrict_minimax L hm (ρ := ρ) L.adjoint id
    (fun u _ => adjoint_leftInverse_of_orthonormal L hL u))
  apply R.trace_minimax ha hρ hr (Set.Subset.refl _) c (by intro i; unfold c; split <;> positivity)
    (fun θ _ i => by rw [hj, sub_self]; exact Matrix.PosSemidef.zero) (by positivity)
  have heq : ∀ i, c i * min (r : ℝ) ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) =
      if i ∈ A then (s^2)⁻¹ * ((N : ℝ) * min (r : ℝ) ((Real.exp (2 * β) - 1) * (N : ℝ))) else 0 := by
    intro i
    unfold c
    split
    · rename_i hi
      rw [(hrel i hi).2.1, (hrel i hi).2.2.1, mul_assoc]
    · exact zero_mul _
  simp_rw [heq]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hb := client_bound hr' (Nat.cast_nonneg N) hβ hC
  convert! mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (A.card : ℝ) * (s^2)⁻¹ by positivity) using 1 <;> ring

include hP hcov hσ hρ in
/-- IV.5 with the original ambient estimator and projected loss. -/
theorem target_ambient (L : E r →L[ℝ] E p) (hr : 0 < r)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    (A : Finset ι) {N : ℕ} {s β C : ℝ} (hs : 0 < s) (hβ : 0 ≤ β) (hC : β ≤ C)
    (hrel : ∀ i ∈ A, S i = rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ ∧
      n i = N ∧ ρ i = β ∧ σ i = s)
    (hother : ∀ i ∉ A,
      let W := rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ
      W * S i * W = 0) :
    ENNReal.ofReal (capped 1 (s^2) (A.card * precision r N β) /
      (Real.pi^2 + factor C)) ≤
      projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ
        (Metric.closedBall 0 1) (regressionLaw P σ) L.adjoint := by
  rw [projectedMinimaxRisk_eq _ _ _ _ L hL]
  exact target P hP S hcov hσ hρ L hr hL A hs hβ hC hrel hother

include hP hσ in
/-- Both interpretations of the parameter ball in IV.5 give the same
risk, including the zero-information and zero-rank cases. -/
theorem target_ball_eq (ρ : ι → ℝ) (R : E p →L[ℝ] E r) :
    projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ
      (Metric.ball 0 1) (regressionLaw P σ) R =
    projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ
      (Metric.closedBall 0 1) (regressionLaw P σ) R :=
  FederatedSample.projected_ball_eq zero_lt_one (regressionSample P hP hσ _) ρ R

include hP hcov hσ hρ in
/-- Proposition IV.5 on the open unit ball, with the same constant. -/
theorem target_open (L : E r →L[ℝ] E p) (hr : 0 < r)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    (A : Finset ι) {N : ℕ} {s β C : ℝ} (hs : 0 < s) (hβ : 0 ≤ β) (hC : β ≤ C)
    (hrel : ∀ i ∈ A, S i = rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ ∧
      n i = N ∧ ρ i = β ∧ σ i = s)
    (hother : ∀ i ∉ A,
      let W := rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ
      W * S i * W = 0) :
    ENNReal.ofReal (capped 1 (s^2) (A.card * precision r N β) /
      (Real.pi^2 + factor C)) ≤
      projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ
        (Metric.ball 0 1) (regressionLaw P σ) L.adjoint := by
  rw [target_ball_eq P hP hσ]
  exact target_ambient P hP S hcov hσ hρ L hr hL A hs hβ hC hrel hother

include hP hcov hρ hσ in
/-- Even one unobserved target direction gives the exact capped
risk on the unit ball. Other target directions may be fully observed. -/
theorem target_null_direction (L : E r →L[ℝ] E p)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    (u : E r) (hu : ‖u‖ = 1)
    (hv : ∀ i, 0 < n i → 0 < ρ i → S i *ᵥ (L u).ofLp = 0) :
    projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ
      (Metric.closedBall 0 1) (regressionLaw P σ) L.adjoint = 1 := by
  rw [projectedMinimaxRisk_eq _ _ _ _ L hL]
  letI := regressionLaw_probability P hσ
  have hv' : ‖L u‖ = 1 := (norm_of_orthonormal L hL u).trans hu
  apply le_antisymm
  · rw [← ENNReal.ofReal_one]
    apply federatedMinimaxRisk_le_const hρ (0 : E r)
    intro θ hθ
    rw [zero_sub, norm_neg]
    rw [Metric.mem_closedBall, dist_zero_right] at hθ
    exact pow_le_one₀ (norm_nonneg _) ((adjoint_norm_le_of_orthonormal L hL θ).trans hθ)
  · have hh := regression_active_null_lower P hP S hcov hσ hρ L.adjoint
      (U := Metric.closedBall 0 1) (L u) hv (by simp [hv']) (by simp [hv'])
    rwa [adjoint_leftInverse_of_orthonormal L hL u, hu, one_pow, ENNReal.ofReal_one] at hh

include hP hcov hρ hσ in
/-- Exact IV.5 endpoint if no relevant client has both records and a
positive budget. Empty targets have risk zero. -/
theorem target_no_information (L : E r →L[ℝ] E p)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    (h : ∀ i, 0 < n i → 0 < ρ i →
      let W := rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ
      W * S i * W = 0) :
    projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ
      (Metric.closedBall 0 1) (regressionLaw P σ) L.adjoint =
        if r = 0 then 0 else 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [ite_eq_left rfl]
    exact projectedMinimaxRisk_zero n hρ _ _ _
  rw [ite_eq_right hr.ne']
  let u := EuclideanSpace.single (⟨0,hr⟩ : Fin r) (1:ℝ)
  apply target_null_direction P hP S hcov hσ hρ L hL u (by simp [u])
  intro i hn hb
  have hs : (S i).PosSemidef := by
    rw [← hcov i ⟨0,hn⟩]
    exact designMoment_posSemidef _ (hP _ _)
  have he := restrict_design _ hL (S i) (h i hn hb)
  apply (hs.dotProduct_mulVec_zero_iff).mp
  rw [star_trivial, ← rectangularOperatorMatrix_mulVec,
    ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, he, Matrix.zero_mulVec, dotProduct_zero]

include hP hcov hρ hσ in
/-- In the notation of IV.5, each way of making the target precision
zero has the same exact risk. Irrelevant clients retain their budgets. -/
theorem target_endpoint (L : E r →L[ℝ] E p)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    (A : Finset ι) {N : ℕ} {β : ℝ} (hrel : ∀ i ∈ A, n i = N ∧ ρ i = β)
    (hother : ∀ i ∉ A,
      let W := rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ
      W * S i * W = 0)
    (hz : A.card = 0 ∨ N = 0 ∨ β = 0) :
    projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ
      (Metric.closedBall 0 1) (regressionLaw P σ) L.adjoint =
        if r = 0 then 0 else 1 := by
  apply target_no_information P hP S hcov hσ hρ L hL
  intro i hn hb
  apply hother
  intro hi
  rcases hz with h | h | h
  · exact (Finset.card_pos.mpr ⟨i,hi⟩).ne' h
  · exact hn.ne' ((hrel i hi).1.trans h)
  · exact hb.ne' ((hrel i hi).2.trans h)

end FedGaussian
end FormalDP
end
