import FormalDP.Analysis.ConvexSelection
import FormalDP.LinearAlgebra.MeasurableKyFan
import FormalDP.Probability.MatrixMoments
import FormalDP.Papers.FederatedVanTrees.Information.MatrixBound

/-!
# Geometry of integrated Fisher information

The attainable set in III.5 is compact and convex even when the raw
Fisher field changes rank and has no square-integrable norm. All limits
are represented by measurable allocations feasible at every parameter.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise ENNReal
namespace FormalDP
variable {Θ ι : Type*} [MeasurableSpace Θ] {p : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => Θ → ι → Matrix (Fin p) (Fin p) ℝ

/-- Inputs to the allocation problems of III.4–6 and B.2.
Only the duality statements will require positive prior information. -/
structure AllocationData (Θ ι : Type*) [MeasurableSpace Θ] (p : ℕ) where
  prior : Measure Θ
  probability : IsProbabilityMeasure prior
  J₀ : Matrix (Fin p) (Fin p) ℝ
  J : Θ → ι → Matrix (Fin p) (Fin p) ℝ
  psd : ∀ θ i, (J θ i).PosSemidef
  measurable : ∀ i, StronglyMeasurable (fun θ => J θ i)
  integrable : ∀ i, Integrable (fun θ => ‖J θ i‖) prior
  n : ι → ℕ
  ρ : ι → ℝ
  nonneg : ∀ i, 0 ≤ ρ i

namespace AllocationData
scoped instance matrixContinuousENorm : ContinuousENorm (Matrix (Fin p) (Fin p) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

variable (D : AllocationData Θ ι p)

def budget (i : ι) := (Real.exp (2 * D.ρ i) - 1) * (D.n i : ℝ)

theorem budget_nonneg (i : ι) : 0 ≤ D.budget i :=
  mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (D.nonneg i))))
    (Nat.cast_nonneg _)

def feasible : Set (Θ → ι → Matrix (Fin p) (Fin p) ℝ) :=
  {B | IsFeasibleAllocation D.psd D.n D.ρ B}

theorem zero_mem : (0 : Alloc) ∈ D.feasible := by
  intro i
  refine ⟨stronglyMeasurable_const, fun θ => ⟨Matrix.PosSemidef.zero, ?_, ?_⟩⟩
  · simp only [Pi.zero_apply, sub_zero]
    exact (projection_bounds (informationProjection_hermitian _) (informationProjection_idempotent _)).1
  · simp only [Pi.zero_apply, Matrix.trace_zero]
    exact D.budget_nonneg i

theorem feasible_convex : Convex ℝ D.feasible := by
  intro A hA B hB a b ha hb he i
  exact ⟨((hA i).1.const_smul a).add ((hB i).1.const_smul b), fun θ =>
    spectralAllocations_convex (informationProjection (D.psd θ i)) (D.budget i)
      ((hA i).2 θ) ((hB i).2 θ) ha hb he⟩

theorem contribution_bounds {B : Alloc} (hb : B ∈ D.feasible) (θ : Θ) (i : ι) :
    let A := CFC.sqrt (D.J θ i) * B θ i * CFC.sqrt (D.J θ i)
    A.PosSemidef ∧ (D.J θ i - A).PosSemidef := by
  obtain ⟨hl, hu, ht⟩ := (hb i).2 θ
  have ha := (informationAllocation_iff (A := CFC.sqrt (D.J θ i) * B θ i * CFC.sqrt (D.J θ i))
    (D.psd θ i) _).mpr ⟨B θ i, hl, hu, ht, rfl⟩
  exact ⟨ha.1, ha.2.1⟩

theorem contribution_integrable {B : Alloc} (hb : B ∈ D.feasible) (i : ι) :
    Integrable (fun θ => CFC.sqrt (D.J θ i) * B θ i * CFC.sqrt (D.J θ i)) D.prior := by
  have hr := informationSqrt_stronglyMeasurable (fun θ => D.psd θ i) (D.measurable i)
  apply (D.integrable i).mono' ((hr.mul (hb i).1).mul hr).aestronglyMeasurable
  filter_upwards [] with θ
  exact posSemidef_norm_le_of_difference (D.contribution_bounds hb θ i).1
    (D.contribution_bounds hb θ i).2

variable [Fintype ι]

/-- The same M(B) as the entrywise version in III.4. -/
def total (B : Alloc) := allocationInformation D.prior D.J₀ D.J B

theorem integrable_field {B : Alloc} (hb : B ∈ D.feasible) :
    Integrable (allocatedFisher D.J B) D.prior :=
  Integrable.of_eval fun a => Integrable.of_eval fun b =>
    allocatedFisher_integrable D.psd D.n D.ρ B D.prior D.integrable D.measurable hb a b

theorem total_eq {B : Alloc} (hb : B ∈ D.feasible) :
    D.total B = D.J₀ + ∫ θ, allocatedFisher D.J B θ ∂D.prior := by
  have hi := D.integrable_field hb
  unfold total allocationInformation
  congr 1
  ext i j
  exact ((congrArg (fun f => f j) (eval_integral (fun i => hi.eval i) i)).trans
    (eval_integral (fun j => (hi.eval i).eval j) j)).symm

theorem total_posDef (h : D.J₀.PosDef) {B : Alloc} (hb : B ∈ D.feasible) :
    (D.total B).PosDef := by
  letI := D.probability
  rw [D.total_eq hb]
  apply h.add_posSemidef
  exact matrix_integral_posSemidef _ (D.integrable_field hb) (Eventually.of_forall fun θ =>
    Matrix.posSemidef_sum _ fun i _ => (D.contribution_bounds hb θ i).1)

theorem total_affine {A B : Alloc} (hA : A ∈ D.feasible) (hB : B ∈ D.feasible)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) :
    D.total (a • A + b • B) = a • D.total A + b • D.total B := by
  have hl : allocatedFisher D.J (a • A + b • B) = fun θ =>
      a • allocatedFisher D.J A θ + b • allocatedFisher D.J B θ := by
    funext θ
    simp [allocatedFisher, Matrix.mul_add, Matrix.add_mul,
      Finset.sum_add_distrib, Finset.smul_sum]
  have hi : Integrable (fun θ => a • allocatedFisher D.J A θ) D.prior :=
    (D.integrable_field hA).smul a
  have hj : Integrable (fun θ => b • allocatedFisher D.J B θ) D.prior :=
    (D.integrable_field hB).smul b
  rw [D.total_eq (D.feasible_convex hA hB ha hb he), hl, integral_add hi hj,
    integral_smul, integral_smul, D.total_eq hA, D.total_eq hB, smul_add, smul_add,
    add_add_add_comm (a • D.J₀), ← add_smul, he, one_smul]

theorem total_convex : Convex ℝ (D.total '' D.feasible) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ a b ha hb he
  exact ⟨_, D.feasible_convex hA hB ha hb he, D.total_affine hA hB ha hb he⟩


local notation "Coord" => ι × Fin p × Fin p
local notation "Vec" => EuclideanSpace ℝ (ι × Fin p × Fin p)

private def pack (B : Alloc) (θ : Θ) : Vec :=
  WithLp.toLp 2 (fun k : Coord => B θ k.1 k.2.1 k.2.2)

private def unpack (w : Vec) (i : ι) : Mat :=
  Matrix.of (fun a b => w (i,a,b))

omit [Fintype ι] in
private theorem unpack_continuous (i : ι) : Continuous (fun w : Vec => unpack w i) :=
  continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (i,a,b)

private theorem pack_measurable {B : Alloc} (hb : B ∈ D.feasible) :
    StronglyMeasurable (pack B) := by
  apply (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro k
  have hc : Continuous (fun A : Mat => A k.2.1 k.2.2) :=
    (continuous_apply k.2.2).comp (continuous_apply k.2.1)
  exact (hc.comp_stronglyMeasurable (hb k.1).1).measurable

private theorem pack_bounded {B : Alloc} (hb : B ∈ D.feasible) (θ : Θ) :
    ‖pack B θ‖ ≤ Real.sqrt (∑ _ : Coord, ‖(1 : Mat)‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro k _
  have hu := spectralAllocations_le_one (informationProjection_hermitian (D.psd θ k.1))
    (informationProjection_idempotent _) (t := D.budget k.1) ((hb k.1).2 θ)
  have he := posSemidef_norm_le_of_difference hu.1 hu.2.1
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_le_pi_norm (B θ k.1 k.2.1) k.2.2).trans
    ((norm_le_pi_norm (B θ k.1) k.2.1).trans he)

private def envelope (θ : Θ) := ∑ i, ‖D.J θ i‖

private theorem envelope_integrable : Integrable D.envelope D.prior :=
  integrable_finsetSum _ (fun i _ => D.integrable i)

private theorem norm_field_le {B : Alloc} (hb : B ∈ D.feasible) (θ : Θ) :
    ‖allocatedFisher D.J B θ‖ ≤ D.envelope θ := by
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i _ =>
    posSemidef_norm_le_of_difference (D.contribution_bounds hb θ i).1
      (D.contribution_bounds hb θ i).2


private theorem limit_feasible {u : ℕ → Alloc} {w : Θ → Vec}
    (hu : ∀ n, u n ∈ D.feasible) (hw : StronglyMeasurable w)
    (ht : ∀ᵐ θ ∂D.prior, Tendsto (fun n => pack (u n) θ) atTop (𝓝 (w θ))) :
    ∃ B ∈ D.feasible, Tendsto (fun n => D.total (u n)) atTop (𝓝 (D.total B)) := by
  obtain ⟨N, hN, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ht)
  let B := fun θ i => Nᶜ.indicator (fun x => unpack (w x) i) θ
  have hl (θ : Θ) (hθ : θ ∉ N) (i : ι) :
      Tendsto (fun n => u n θ i) atTop (𝓝 (B θ i)) := by
    have h : Tendsto (fun n => pack (u n) θ) atTop (𝓝 (w θ)) := by
      by_contra hf
      exact hθ (hN hf)
    rw [show B θ i = unpack (w θ) i from Set.indicator_of_mem hθ _]
    exact ((unpack_continuous i).tendsto _).comp h
  have hb : B ∈ D.feasible := by
    intro i
    refine ⟨((unpack_continuous i).comp_stronglyMeasurable hw).indicator hm.compl, fun θ => ?_⟩
    by_cases h : θ ∈ N
    · have h0 : B θ i = 0 := Set.indicator_of_notMem (not_not.mpr h) _
      rw [h0]
      exact (D.zero_mem i).2 θ
    · exact (spectralAllocations_isClosed (informationProjection (D.psd θ i)) (D.budget i)).mem_of_tendsto
        (hl θ h i) (Eventually.of_forall fun n => (hu n i).2 θ)
  have he : ∀ᵐ θ ∂D.prior, Tendsto (fun n => allocatedFisher D.J (u n) θ) atTop
      (𝓝 (allocatedFisher D.J B θ)) := by
    filter_upwards [show ∀ᵐ θ ∂D.prior, θ ∉ N from by simp [ae_iff, hz]] with θ hθ
    exact tendsto_finsetSum _ (fun i _ =>
      (tendsto_const_nhds.mul (hl θ hθ i)).mul tendsto_const_nhds)
  refine ⟨B, hb, ?_⟩
  simp_rw [fun n => D.total_eq (hu n), D.total_eq hb]
  exact tendsto_const_nhds.add (tendsto_integral_of_dominated_convergence D.envelope
    (fun n => (D.integrable_field (hu n)).aestronglyMeasurable) D.envelope_integrable
    (fun n => Eventually.of_forall (D.norm_field_le (hu n))) he)

/-- Compactness in III.5, without a uniform rank or eigenvalue assumption.
The representation uses all measurable allocations in the primal problem. -/
theorem total_compact : IsCompact (D.total '' D.feasible) := by
  letI := D.probability
  have hc : IsClosed (D.total '' D.feasible) := by
    refine isClosed_affine_image_of_ae_tendsto D.prior D.feasible_convex pack ?_
      (fun _ hb => D.pack_measurable hb) (Real.sqrt_nonneg _) (fun _ hb => D.pack_bounded hb)
      D.total (fun _ hA _ hB _ _ ha hb he => D.total_affine hA hB ha hb he)
      (fun _ _ => D.limit_feasible)
    intro A B a b θ
    ext k
    rfl
  apply (isCompact_closedBall D.J₀ (∫ θ, D.envelope θ ∂D.prior)).of_isClosed_subset hc
  rintro _ ⟨B, hb, rfl⟩
  rw [Metric.mem_closedBall, D.total_eq hb, dist_eq_norm, add_sub_cancel_left]
  exact norm_integral_le_of_norm_le D.envelope_integrable (Eventually.of_forall (D.norm_field_le hb))

/-- Primal attainment for any rectangular target, including the identity. -/
theorem exists_minimizer (h : D.J₀.PosDef) {q : ℕ} (L : Matrix (Fin q) (Fin p) ℝ) :
    ∃ B ∈ D.feasible, ∀ A ∈ D.feasible,
      Matrix.trace (L * (D.total B)⁻¹ * Lᵀ) ≤ Matrix.trace (L * (D.total A)⁻¹ * Lᵀ) := by
  let f := fun M : Mat => Matrix.trace (L * M⁻¹ * Lᵀ)
  have he (M : Mat) : f M = finiteInverseLoss (Lᵀ * L) M := Matrix.trace_mul_cycle _ _ _
  have hc : ContinuousOn f (D.total '' D.feasible) := by
    rw [funext he]
    rintro _ ⟨B,hB,rfl⟩
    exact (finiteInverseLoss_continuousAt _ (D.total_posDef h hB)).continuousWithinAt
  obtain ⟨_, ⟨B, hb, rfl⟩, ho⟩ :=
    D.total_compact.exists_isMinOn ⟨_, 0, D.zero_mem, rfl⟩ hc
  exact ⟨B, hb, fun A ha => ho (Set.mem_image_of_mem _ ha)⟩


end AllocationData
end FormalDP
end
