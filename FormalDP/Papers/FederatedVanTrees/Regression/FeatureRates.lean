import FormalDP.Papers.FederatedVanTrees.Design.FeatureUpper
import FormalDP.Papers.FederatedVanTrees.Regression.TargetRegression

/-!
# Balanced signs and prediction on a target subspace

The ancillary sites may have arbitrary joint distributions within each
site. We freeze their entire data sets in the lower bound. For the upper
bound we replace their records by constants before running the protocol.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate

variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ι → ℕ} {ρ : ι → ℝ}

theorem federatedMinimaxRisk_orthonormal {d : ℕ} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (U : Set (E p)) (μ : E p → (i : ι) → Measure (Dataset (X i) (n i)))
    (L : E p →L[ℝ] E d) (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) :
    federatedMinimaxRisk n ρ U μ L = federatedMinimaxRisk n ρ U μ id := by
  apply le_antisymm
  · apply federatedMinimaxRisk_submodel L L.continuous.measurable
    exact fun θ hθ => ⟨θ,hθ,rfl,fun x => by rw [id_eq, ← map_sub, norm_of_orthonormal _ hL]⟩
  apply federatedMinimaxRisk_submodel L.adjoint L.adjoint.continuous.measurable
  intro θ hθ
  refine ⟨θ,hθ,rfl,fun x => ?_⟩
  simpa only [id_eq, map_sub, adjoint_leftInverse_of_orthonormal L hL θ] using
    adjoint_norm_le_of_orthonormal L hL (x - L θ)

namespace FeatureRecords

/-- A single message of dimension s per client attains the upper bound
for the original sign observations, including zero coverage. -/
theorem missing_achieves {s q : ℕ} (S : ι → Finset (Fin p))
    (hs : ∀ i, (S i).card = s)
    (hq : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card = q)
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    OneRound.Achieves (X := fun i => Record (S i)) (E s)
      (fun _ => N) (fun _ => β) (cube p (1/2)) (fun θ i => iidLaw (law (S i) θ) N) id
      (ENNReal.ofReal (2 * rate p s q N β)) := by
  let M := fun i => signs (S i)
  have he : (fun θ i => iidLaw (law (S i) θ) N) = (sample S M (fun _ => N)).law := by
    funext θ i
    simp only [FederatedSample.law, sample, M, signs, experiment_law, iidLaw]
  rw [he]
  exact vector_achieves S M (fun _ => hβ) (fun i _ => ⟨hs i,rfl,rfl⟩) hq _
    (fun _ _ _ _ => rfl)

/-- IV.3, `prop:app-bounded-missing-features`. Lower bound for the product of observed signs. -/
theorem missing_lower {s q : ℕ} (S : ι → Finset (Fin p))
    (hs : ∀ i, (S i).card = s)
    (hq : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card = q)
    (N : ℕ) {β C : ℝ} (hβ : 0 ≤ β) (hC : β ≤ C) :
    let R := federatedMinimaxRisk (X := fun i => Record (S i))
      (fun _ => N) (fun _ => β) (cube p (1/2)) (fun θ i => iidLaw (law (S i) θ) N) id
    ENNReal.ofReal (rate p s q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤ R := by
  let M := fun i => signs (S i)
  have he : (fun θ i => iidLaw (law (S i) θ) N) = (sample S M (fun _ => N)).law := by
    funext θ i
    simp only [FederatedSample.law, sample, M, signs, experiment_law, iidLaw]
  dsimp only
  rw [he]
  have ht (i : ι) (_ : (S i).Nonempty) :
      (S i).card = s ∧ N = N ∧ β = β := ⟨hs i,rfl,rfl⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [rate]
  rcases Nat.eq_zero_or_pos s with rfl | hs'
  · have hj : ∀ i, S i = ∅ := fun i => Finset.card_eq_zero.mp (hs i)
    have hq' := hq ⟨0,hp⟩
    simp only [hj, Finset.notMem_empty, Finset.filter_false, Finset.card_empty] at hq'
    have hz : rate p 0 q N β = rate p 1 q N β := by rw [← hq']; simp [rate]
    rw [hz]
    exact lower S M (fun _ => hβ) hβ (fun i h => False.elim (by simp [hj] at h))
      hq hp (by decide : 0 < 1) hC
  exact lower S M (fun _ => hβ) hβ ht hq hp hs' hC

/-- IV.3, `prop:app-bounded-missing-features`. The two bounds apply to
the literal product of partially observed sign vectors. -/
theorem missing {s q : ℕ} (S : ι → Finset (Fin p))
    (hs : ∀ i, (S i).card = s)
    (hq : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card = q)
    (N : ℕ) {β C : ℝ} (hβ : 0 ≤ β) (hC : β ≤ C) :
    let R := federatedMinimaxRisk (X := fun i => Record (S i))
      (fun _ => N) (fun _ => β) (cube p (1/2)) (fun θ i => iidLaw (law (S i) θ) N) id
    ENNReal.ofReal (rate p s q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤ R ∧
      R ≤ ENNReal.ofReal (2 * rate p s q N β) := by
  exact ⟨missing_lower S hs hq N hβ hC, (missing_achieves S hs hq N hβ).minimax_le⟩

omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The matrix coverage condition in IV.3 is exactly the coordinate
count condition, including both empty dimensions and zero coverage. -/
theorem balanced_iff (S : ι → Finset (Fin p)) (q : ℕ) :
    (∑ i, coordinateMask (S i)) = (q:ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) ↔
      ∀ j, (Finset.univ.filter fun i => j ∈ S i).card = q := by
  constructor
  · intro he j
    have h := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A j j) he
    simp only [Matrix.sum_apply, coordinateMask, Matrix.diagonal_apply_eq, Finset.sum_boole,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  · intro h
    ext j k
    by_cases hj : j = k
    · subst k
      simp only [Matrix.sum_apply, coordinateMask, Matrix.diagonal_apply_eq, Finset.sum_boole,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, h]
    · simp [Matrix.sum_apply, coordinateMask, hj]

omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem balanced_size {s q : ℕ} (S : ι → Finset (Fin p))
    (hs : ∀ i, (S i).card = s)
    (hq : (∑ i, coordinateMask (S i)) = (q:ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) :
    Fintype.card ι * s = p * q := by
  have he := congrArg Matrix.trace hq
  rw [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, mul_comm (q:ℝ)] at he
  simp only [coordinateMask_trace, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  exact_mod_cast he

/-- IV.3 directly from balanced projection coverage, including the count identity. -/
theorem missing_matrix_lower {s q : ℕ} (S : ι → Finset (Fin p))
    (hs : ∀ i, (S i).card = s)
    (hq : (∑ i, coordinateMask (S i)) = (q:ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ))
    (N : ℕ) {β C : ℝ} (hβ : 0 ≤ β) (hC : β ≤ C) :
    let R := federatedMinimaxRisk (X := fun i => Record (S i))
      (fun _ => N) (fun _ => β) (cube p (1/2)) (fun θ i => iidLaw (law (S i) θ) N) id
    Fintype.card ι * s = p * q ∧
      ENNReal.ofReal (rate p s q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤ R := by
  exact ⟨balanced_size S hs hq, missing_lower S hs ((balanced_iff S q).mp hq) N hβ hC⟩

/-- IV.3 in its original projection notation. The counting identity
is a consequence of the hypotheses, and the witness transmits only
the observed coordinates. -/
theorem missing_matrix {s q : ℕ} (S : ι → Finset (Fin p))
    (hs : ∀ i, (S i).card = s)
    (hq : (∑ i, coordinateMask (S i)) = (q:ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ))
    (N : ℕ) {β C : ℝ} (hβ : 0 ≤ β) (hC : β ≤ C) :
    let R := federatedMinimaxRisk (X := fun i => Record (S i))
      (fun _ => N) (fun _ => β) (cube p (1/2)) (fun θ i => iidLaw (law (S i) θ) N) id
    Fintype.card ι * s = p * q ∧
      ENNReal.ofReal (rate p s q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤ R ∧
      R ≤ ENNReal.ofReal (2 * rate p s q N β) ∧
      OneRound.Achieves (X := fun i => Record (S i)) (E s) (fun _ => N) (fun _ => β)
        (cube p (1/2)) (fun θ i => iidLaw (law (S i) θ) N) id
        (ENNReal.ofReal (2 * rate p s q N β)) := by
  have hc := (balanced_iff S q).mp hq
  have hh := missing S hs hc N hβ hC
  exact ⟨balanced_size S hs hq, hh.1, hh.2, missing_achieves S hs hc N hβ⟩

section Unobserved
variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : E p → (i : ι) → Measure (Dataset (X i) (n i))) [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (hρ : ∀ i, 0 ≤ ρ i)
include hρ

private theorem half_cube_unobserved (T : Finset (Fin p))
    (ht : ∀ i, 0 < n i → 0 < ρ i → ∀ θ ξ, (∀ j ∉ T, θ j = ξ j) → μ θ i = μ ξ i) :
    ENNReal.ofReal ((T.card:ℝ)/4) ≤ federatedMinimaxRisk n ρ (cube p (1/2)) μ id := by
  let v : E p := WithLp.toLp 2 fun j => if j ∈ T then (1/2 : ℝ) else 0
  have hv : v ∈ cube p (1/2) := by
    intro j
    by_cases h : j ∈ T <;> norm_num [v,h]
  have hn : -v ∈ cube p (1/2) := by intro i; simpa using hv i
  have he : ‖v‖^2 = (T.card:ℝ)/4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [v, ite_pow, zero_pow (by decide : 2 ≠ 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hh := federatedMinimaxRisk_two_point_active (μ := μ) n id hρ hv hn
    (fun i hni hri => ht i hni hri v (-v) (by intro j hj; simp [v,hj]))
  rw [id_eq, id_eq, sub_neg_eq_add, ← two_smul ℝ v, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    show (2 * ‖v‖)^2 / 4 = ‖v‖^2 by ring, he] at hh
  exact hh

private theorem half_cube_no_information
    (ht : ∀ i, 0 < n i → 0 < ρ i → ∀ θ ξ, μ θ i = μ ξ i) :
    federatedMinimaxRisk n ρ (cube p (1/2)) μ id = ENNReal.ofReal ((p:ℝ)/4) := by
  apply le_antisymm
  · apply federatedMinimaxRisk_le_const hρ (0 : E p)
    intro θ hθ
    rw [id_eq, zero_sub, norm_neg]
    exact (norm_sq_le p (1/2) hθ).trans_eq (by ring)
  simpa using half_cube_unobserved μ hρ Finset.univ
    (fun i hn hr θ ξ _ => ht i hn hr θ ξ)

end Unobserved

/-- Each coordinate absent at every informative client costs at least
one quarter of squared risk, including in an unbalanced design. -/
theorem missing_unobserved (S : ι → Finset (Fin p)) (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (T : Finset (Fin p)) (ht : ∀ i, 0 < n i → 0 < ρ i → ∀ j ∈ S i, j ∉ T) :
    ENNReal.ofReal ((T.card:ℝ)/4) ≤ federatedMinimaxRisk (X := fun i => Record (S i))
      n ρ (cube p (1/2)) (fun θ i => iidLaw (law (S i) θ) (n i)) id := by
  apply half_cube_unobserved _ hρ
  intro i hn hr θ ξ he
  suffices law (S i) θ = law (S i) ξ by rw [this]
  unfold law
  refine congrArg Measure.pi (funext fun j => ?_)
  rw [he j (ht i hn hr j j.property)]

theorem missing_no_information (S : ι → Finset (Fin p)) (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (ht : ∀ i, 0 < n i → 0 < ρ i → S i = ∅) :
    federatedMinimaxRisk (X := fun i => Record (S i)) n ρ (cube p (1/2))
      (fun θ i => iidLaw (law (S i) θ) (n i)) id = ENNReal.ofReal ((p:ℝ)/4) := by
  apply half_cube_no_information _ hρ
  intro i hn hr θ ξ
  suffices law (S i) θ = law (S i) ξ by rw [this]
  unfold law
  refine congrArg Measure.pi (funext fun j => ?_)
  exact False.elim (by simpa [ht i hn hr] using j.property)

/-- Exact IV.3 risk if the coverage, sample size or budget vanishes. -/
theorem missing_endpoint {q : ℕ} (S : ι → Finset (Fin p))
    (hq : (∑ i, coordinateMask (S i)) = (q:ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ))
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hz : q = 0 ∨ N = 0 ∨ β = 0) :
    federatedMinimaxRisk (X := fun i => Record (S i))
      (fun _ => N) (fun _ => β) (cube p (1/2)) (fun θ i => iidLaw (law (S i) θ) N) id =
        ENNReal.ofReal ((p:ℝ)/4) := by
  apply missing_no_information S _ (fun _ => hβ)
  intro i hn hr
  have h0 := hz.resolve_right (not_or.mpr ⟨hn.ne',hr.ne'⟩)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have he := Finset.card_eq_zero.mp (((balanced_iff S q).mp hq j).trans h0)
  exact Finset.notMem_empty i (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

variable {q : ℕ} {κ : Type} (Z : κ → Type) [∀ i, MeasurableSpace (Z i)]

/-- A full target sign vector, or a record at an unrelated client. -/
def TargetX (p : ℕ) : Fin q ⊕ κ → Type
  | .inl _ => Record (Finset.univ : Finset (Fin p))
  | .inr i => Z i

instance (i : Fin q ⊕ κ) : MeasurableSpace (TargetX Z p i) := by
  cases i with
  | inl i => exact inferInstanceAs (MeasurableSpace (Record (Finset.univ : Finset (Fin p))))
  | inr i => exact inferInstanceAs (MeasurableSpace (Z i))

def targetSet (p : ℕ) : Fin q ⊕ κ → Finset (Fin p)
  | .inl _ => Finset.univ
  | .inr _ => ∅

variable {Z} {m : κ → ℕ} (ν : (i : κ) → Fin (m i) → Measure (Z i))
    [hν : ∀ i j, IsProbabilityMeasure (ν i j)] (N : ℕ)

def targetLaw (θ : E p) : (i : Fin q ⊕ κ) →
    Measure (Dataset (TargetX Z p i) (Sum.elim (fun _ => N) m i))
  | .inl _ => iidLaw (law Finset.univ θ) N
  | .inr i => Measure.pi (ν i)

def targetSample (p : ℕ) : FederatedSample (cube p (1/2)) (TargetX (q := q) Z p)
    (Sum.elim (fun _ => N) m)
  | .inl _, _ => experiment Finset.univ
  | .inr i, j =>
    letI : IsProbabilityMeasure (ν i j) := hν i j
    (ancillary (p := p) (X := Z i) (ν i j)).model

def targetSites (p : ℕ) (Z : κ → Type) [∀ i, MeasurableSpace (Z i)] [∀ i, Nonempty (Z i)] :
    (i : Fin q ⊕ κ) → Site (targetSet p i) (TargetX Z p i)
  | .inl _ => signs Finset.univ
  | .inr i => ancillary (X := Z i) (Measure.dirac (Classical.arbitrary (Z i)))

theorem targetSample_law :
    (targetSample (q := q) ν N p).law = targetLaw (p := p) ν N := by
  funext θ i
  cases i with
  | inl _ =>
    change Measure.pi (fun _ : Fin N => (experiment Finset.univ).law θ) = iidLaw (law Finset.univ θ) N
    simp only [experiment_law, iidLaw]
  | inr _ => rfl

theorem target_info (θ : E p) (hθ : θ ∈ cube p (1/2)) (i : Fin q ⊕ κ) :
    ((4/3 * ((Sum.elim (fun _ => N) m i : ℕ) : ℝ)) • coordinateMask (targetSet p i) -
      (targetSample ν N p).info θ i).PosSemidef := by
  have he (k : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) :
      (4/3 * (k : ℝ)) • A = ∑ _ : Fin k, (4/3 : ℝ) • A := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm, ← smul_smul,
      Nat.cast_smul_eq_nsmul]
  rw [FederatedSample.info_eq_sum, he, ← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro j _
  cases i with
  | inl _ => exact fisher_bound Finset.univ θ hθ
  | inr i =>
    letI : IsProbabilityMeasure (ν i j) := hν i j
    exact (ancillary (X := Z i) (ν i j)).bound θ hθ

section Joint
variable (ξ : (i : κ) → Measure (Dataset (Z i) (m i))) [∀ i, IsProbabilityMeasure (ξ i)] (N : ℕ)

/-- The parameter only affects the clients that observe the target.
Each other client may have any fixed joint law for all its data. -/
def targetJointLaw (θ : E p) : (i : Fin q ⊕ κ) →
    Measure (Dataset (TargetX Z p i) (Sum.elim (fun _ => N) m i))
  | .inl _ => iidLaw (law Finset.univ θ) N
  | .inr i => ξ i

instance (θ : E p) (i : Fin q ⊕ κ) : IsProbabilityMeasure (targetJointLaw ξ N θ i) := by
  cases i with
  | inl i => exact inferInstanceAs (IsProbabilityMeasure (iidLaw (law Finset.univ θ) N))
  | inr i => exact inferInstanceAs (IsProbabilityMeasure (ξ i))

omit [∀ i, IsProbabilityMeasure (ξ i)] in
private theorem targetJointLaw_measurable (i : Fin q ⊕ κ) :
    Measurable fun θ : E p => targetJointLaw ξ N θ i := by
  cases i with
  | inl i =>
    change Measurable (fun θ : E p => iidLaw (law Finset.univ θ) N)
    simp_rw [← experiment_law]
    exact measurable_pi_probability (fun θ (_ : Fin N) => (experiment Finset.univ).law θ)
      (fun _ => Kernel.measurable _)
  | inr _ => exact measurable_const

private theorem fixed_dataset {Y : Type*} [MeasurableSpace Y] {k : ℕ} (x : Dataset Y k) :
    Measure.pi (fun j => Measure.dirac (x j)) = Measure.dirac x := by
  classical
  apply Measure.pi_eq
  intro S hS
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hS)]
  simp only [Measure.dirac_apply' _ (hS _),Set.indicator,Pi.one_apply,
    Set.mem_univ_pi,Finset.prod_boole,Finset.mem_univ,forall_true_left]

variable [Fintype κ] [DecidableEq κ] [MeasurableSpace (Fin q ⊕ κ)]
    [MeasurableSingletonClass (Fin q ⊕ κ)]
    [Nonempty (Fin q ⊕ κ)]

omit [DecidableEq κ] [MeasurableSpace (Fin q ⊕ κ)] [MeasurableSingletonClass (Fin q ⊕ κ)]
    [Nonempty (Fin q ⊕ κ)] in
private theorem target_count (j : Fin p) :
    (Finset.univ.filter fun i : Fin q ⊕ κ => j ∈ targetSet p i).card = q := by
  rw [← Nat.cast_id (Finset.card _), ← Finset.sum_boole, Fintype.sum_sum_type]
  simp [targetSet]

private theorem target_size {κ : Type} {q : ℕ} (m : κ → ℕ) (β : ℝ)
    (i : Fin q ⊕ κ) (hi : (targetSet p i).Nonempty) :
    (targetSet p i).card = p ∧ Sum.elim (fun _ : Fin q => N) m i = N ∧ β = β := by
  cases i with
  | inl i => exact ⟨by simp [targetSet],rfl,rfl⟩
  | inr i => simp [targetSet] at hi

/-- Conditional Bayes argument for arbitrary joint ancillary data. -/
theorem targetJoint_lower (hp : 0 < p) {β C : ℝ} (hβ : 0 ≤ β) (hC : β ≤ C) :
    ENNReal.ofReal (rate p p q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤
      federatedMinimaxRisk (X := TargetX (q := q) Z p) (Sum.elim (fun _ => N) m)
        (fun _ => β) (cube p (1/2)) (targetJointLaw ξ N) id := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  letI := probability p ha
  refine federatedMinimaxRisk_lower_of_ancillary (prior p (1/2))
    (prior_ae_mem_of_tsupport_subset (density p (1/2)) (measurable_density p ha) (support p ha))
    (targetJointLaw_measurable ξ N) measurable_id (fun i => i.isLeft) 0 ?_ ?_
  · intro θ _ i hi
    cases i with
    | inl _ => simp at hi
    | inr _ => rfl
  intro x P
  let δ : (i : κ) → Fin (m i) → Measure (Z i) := fun i j => Measure.dirac (x (.inr i) j)
  haveI : ∀ i j, IsProbabilityMeasure (δ i j) := by
    intro i j
    exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (x (.inr i) j : Z i)))
  have he (θ : E p) : (fun i : Fin q ⊕ κ =>
      if i.isLeft then targetJointLaw ξ N θ i else Measure.dirac (x i)) =
      (targetSample δ N p).law θ := by
    rw [targetSample_law]
    funext i
    cases i with
    | inl _ => rfl
    | inr i => exact (fixed_dataset (Y := Z i) (k := m i) (x (.inr i))).symm
  simp_rw [he]
  exact bayes_of_info (targetSet p) (fun _ => hβ) hβ (target_size N m β)
    target_count _ (target_info δ N) hp hp hC P

private def ignoreAncillary (Z : κ → Type) {q p : ℕ} (i : Fin q ⊕ κ) :
    TargetX Z p i → TargetX (fun _ => Unit) p i :=
  match i with
  | .inl _ => id
  | .inr _ => fun _ => ()

omit [Fintype κ] [DecidableEq κ] in
private theorem ignoreAncillary_measurable (Z : κ → Type) [∀ i, MeasurableSpace (Z i)]
    (p : ℕ) {q : ℕ} (i : Fin q ⊕ κ) : Measurable (ignoreAncillary (p := p) Z i) := by
  cases i with
  | inl _ => exact measurable_id
  | inr _ => exact measurable_const

/-- A one-round protocol attaining the prediction rate. The ancillary
clients use a constant observation map, regardless of their sample sizes. -/
theorem targetJoint_achieves {d : ℕ} (L : E p →L[ℝ] E d)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    {β : ℝ} (hβ : 0 ≤ β) :
    OneRound.Achieves (X := TargetX (q := q) Z p) (E p)
      (Sum.elim (fun _ => N) m) (fun _ => β) (cube p (1/2)) (targetJointLaw ξ N) L
      (ENNReal.ofReal (2 * rate p p q N β)) := by
  let S := targetSet (q := q) (κ := κ) p
  let n' := Sum.elim (fun _ : Fin q => N) m
  let M := targetSites (q := q) p (fun _ : κ => Unit)
  let f := ignoreAncillary (p := p) (q := q) Z
  let R (θ : E p) (i : Fin q ⊕ κ) : Measure (Dataset (TargetX (fun _ => Unit) p i) (n' i)) :=
    (targetJointLaw ξ N θ i).map (fun x j => f i (x j))
  haveI : ∀ θ i, IsProbabilityMeasure (R θ i) := by
    intro θ i
    refine (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
    exact (Measurable.of_eval fun j =>
      (ignoreAncillary_measurable Z p i).comp (measurable_pi_apply j)).aemeasurable
  have he (θ : E p) (_ : θ ∈ cube p (1/2)) (i : Fin q ⊕ κ) (hi : (S i).Nonempty) :
      R θ i = (sample S M n').law θ i := by
    cases i with
    | inl i =>
      change (iidLaw (law Finset.univ θ) N).map id =
        Measure.pi (fun _ : Fin N => (experiment Finset.univ).law θ)
      rw [Measure.map_id, experiment_law]
      rfl
    | inr i => simp [S,targetSet] at hi
  have h := vector_achieves S M (fun _ => hβ) (target_size N m β) target_count R he
  refine (h.mapRecords f (ignoreAncillary_measurable Z p) (fun _ => hβ)
    (ν := targetJointLaw ξ N) (fun _ _ _ => rfl)).map L L.continuous.measurable ?_
  intro θ _ y
  rw [id_eq, ← map_sub, norm_of_orthonormal L hL]

/-- C.1 for prediction on an orthonormal image of the coefficient space.
The argument also applies when the target dimension is zero. -/
theorem targetJoint_projection_lower {d : ℕ} (L : E p →L[ℝ] E d)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    {β C : ℝ} (hβ : 0 ≤ β) (hC : β ≤ C) :
    let R := federatedMinimaxRisk (X := TargetX (q := q) Z p)
      (Sum.elim (fun _ => N) m) (fun _ => β) (cube p (1/2)) (targetJointLaw ξ N) L
    ENNReal.ofReal (rate p p q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤ R := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [rate]
  rw [federatedMinimaxRisk_orthonormal _ _ L hL]
  exact targetJoint_lower ξ N hp hβ hC

/-- C.1, `cor:app-bounded-target-subspace`. The clients on the left
observe every target feature. Those on the right can have arbitrary
joint ancillary laws. The identity map gives coefficient loss. -/
theorem targetJoint {d : ℕ} (L : E p →L[ℝ] E d)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    (hp : 0 < p) {β C : ℝ} (hβ : 0 ≤ β) (hC : β ≤ C) :
    let R := federatedMinimaxRisk (X := TargetX (q := q) Z p)
      (Sum.elim (fun _ => N) m) (fun _ => β) (cube p (1/2)) (targetJointLaw ξ N) L
    ENNReal.ofReal (rate p p q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤ R ∧
      R ≤ ENNReal.ofReal (2 * rate p p q N β) := by
  dsimp only
  refine ⟨?_,(targetJoint_achieves ξ N L hL hβ).minimax_le⟩
  rw [federatedMinimaxRisk_orthonormal _ _ L hL]
  exact targetJoint_lower ξ N hp hβ hC

/-- The extra sites in C.1 cannot change the exact no-information
risk even when they have nonzero budgets and arbitrarily many records. -/
theorem targetJoint_endpoint {d : ℕ} (L : E p →L[ℝ] E d)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    {β : ℝ} (hβ : 0 ≤ β) (hz : q = 0 ∨ N = 0 ∨ β = 0) :
    federatedMinimaxRisk (X := TargetX (q := q) Z p) (Sum.elim (fun _ => N) m)
      (fun _ => β) (cube p (1/2)) (targetJointLaw ξ N) L = ENNReal.ofReal ((p:ℝ)/4) := by
  rw [federatedMinimaxRisk_orthonormal _ _ L hL]
  apply half_cube_no_information _ (fun _ => hβ)
  intro i hn hr θ θ'
  cases i with
  | inl i =>
    have h0 := hz.resolve_right (not_or.mpr ⟨hn.ne',hr.ne'⟩)
    exact False.elim ((Nat.ne_of_gt (Fin.pos i)) h0)
  | inr i => rfl

end Joint

variable [Fintype κ] [DecidableEq κ] [MeasurableSpace (Fin q ⊕ κ)]
    [MeasurableSingletonClass (Fin q ⊕ κ)]
    [Nonempty (Fin q ⊕ κ)]

/-- Specialization of C.1 to independent, possibly nonidentical records
at the ancillary clients. -/
theorem target {d : ℕ} (L : E p →L[ℝ] E d)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    (hp : 0 < p) {β C : ℝ} (hβ : 0 ≤ β) (hC : β ≤ C) :
    let R := federatedMinimaxRisk (X := TargetX (q := q) Z p)
      (Sum.elim (fun _ => N) m) (fun _ => β) (cube p (1/2)) (targetLaw ν N) L
    ENNReal.ofReal (rate p p q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤ R ∧
      R ≤ ENNReal.ofReal (2 * rate p p q N β) := by
  have he : targetLaw (p := p) (q := q) ν N =
      targetJointLaw (Z := Z) (p := p) (q := q) (m := m) (fun i => Measure.pi (ν i)) N := by
    funext θ i
    cases i <;> rfl
  rw [he]
  exact targetJoint (Z := Z) (m := m) (fun i => Measure.pi (ν i)) N L hL hp hβ hC

end FeatureRecords
end FormalDP
end
