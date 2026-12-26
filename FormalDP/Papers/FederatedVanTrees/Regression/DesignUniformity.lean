import FormalDP.PrivateStatistics.FederatedOverlap
import FormalDP.Statistics.Models.RareDesign
import FormalDP.Papers.FederatedVanTrees.Regression.TargetRegression

/-!
# What second moments alone imply for uniform regression rates

The lower bounds IV.2, IV.4 and IV.5 apply separately to every design.
For fixed sample sizes the supremum of the optimized risks over centered
design laws with the prescribed second moments is the risk of a constant
decision. The law is known when choosing the protocol, and can even be
identical across all clients in IV.2.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open RareDesign CosinePrior

namespace FedGaussian
variable {p r : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ι → ℕ} {ρ σ : ι → ℝ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

def centeredDesign (S : Mat) : Set (Measure (E p)) :=
  {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ x, x ∂P) = 0 ∧ designMoment P = S}

def rare (S : Mat) (m : ℕ) := RareDesign.law (canonical S) m

instance (S : Mat) (m : ℕ) : IsProbabilityMeasure (rare S m) := by
  unfold rare
  infer_instance

theorem rare_mem {S : Mat} (hS : S.PosSemidef) (m : ℕ) : rare S m ∈ centeredDesign S :=
  ⟨inferInstance,RareDesign.memLp (canonical_memLp _) _,
    centered (canonical_memLp _) (canonical_centered _) _,
    (moment (canonical_memLp _) _).trans (canonical_moment hS)⟩

variable (U : Set (E p)) (ψ : E p → E r)

def designRisk (n : ι → ℕ) (ρ σ : ι → ℝ) (P : ι → Measure (E p)) :=
  federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ U
    (regressionLaw (n := n) (fun i _ => P i) σ) ψ

theorem designRisk_lower (n : ι → ℕ) (ρ : ι → ℝ) (hσ : ∀ i, 0 < σ i)
    (P : ι → Measure (E p)) [∀ i, IsProbabilityMeasure (P i)] :
    (∏ i, (P i {0})^(n i)) * noDataRisk U ψ ≤ designRisk U ψ n ρ σ P := by
  let W (θ : E p) (i : ι) (_ : Fin (n i)) := gaussianRegressionLaw (P i) (σ i) θ
  haveI hw (θ : E p) (i : ι) : IsProbabilityMeasure (gaussianRegressionLaw (P i) (σ i) θ) :=
    gaussianRegressionLaw_probability (hσ i) (P i) θ
  let Q (i : ι) (j : Fin (n i)) := (W 0 i j).restrict (zeroEvent p)
  have he (i : ι) (j : Fin (n i)) : Q i j Set.univ = P i {0} := by
    rw [show Q i j = _ from rfl, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact mass_zero (hσ i) _
  have hl := federatedMinimaxRisk_record_overlap (X := fun _ => E p × E 1)
    (P := W) (U := U) (ψ := ψ) (ρ := ρ) (fun _ _ => zeroEvent p) Q
    (fun θ _ i _ => restrict_zero (hσ i) θ)
  simp only [he,Finset.prod_const, Finset.card_univ,Fintype.card_fin] at hl
  exact hl

theorem designRisk_upper (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ i, 0 < σ i)
    (P : ι → Measure (E p)) [∀ i, IsProbabilityMeasure (P i)] :
    designRisk U ψ n ρ σ P ≤ noDataRisk U ψ := by
  let Q (i : ι) (_ : Fin (n i)) := P i
  haveI hprob (θ : E p) (i : ι) : IsProbabilityMeasure (regressionLaw Q σ θ i) :=
    regressionLaw_probability Q hσ θ i
  exact federatedMinimaxRisk_le_noData (μ := regressionLaw Q σ) hρ

theorem rare_lower (n : ι → ℕ) (ρ : ι → ℝ) (hσ : ∀ i, 0 < σ i)
    (S : ι → Mat) (m : ℕ) :
    ENNReal.ofReal ((silent m)^(∑ i, n i)) * noDataRisk U ψ ≤
      designRisk U ψ n ρ σ (fun i => rare (S i) m) := by
  apply le_trans _ (designRisk_lower U ψ n ρ hσ _)
  rw [ENNReal.ofReal_pow (silent_nonneg m),← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  exact mass _ _

theorem rare_limit (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ i, 0 < σ i)
    (S : ι → Mat) :
    Tendsto (fun m => designRisk U ψ n ρ σ (fun i => rare (S i) m)) atTop (𝓝 (noDataRisk U ψ)) := by
  have ht := ENNReal.Tendsto.mul_const (b := noDataRisk U ψ)
    (show Tendsto (fun m => ENNReal.ofReal ((silent m)^(∑ i, n i))) atTop (𝓝 1) by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
        (silent_limit.pow (∑ i, n i))) (Or.inl one_ne_zero)
  rw [one_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (rare_lower U ψ n ρ hσ S) (fun _ => designRisk_upper U ψ n hρ hσ _)

/-- The order is supremum over design laws, then infimum over
protocols, then supremum over parameters. -/
theorem design_sup (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ i, 0 < σ i)
    {S : ι → Mat} (hS : ∀ i, (S i).PosSemidef) :
    (⨆ P : ι → Measure (E p), ⨆ _ : ∀ i, P i ∈ centeredDesign (S i),
      designRisk U ψ n ρ σ P) = noDataRisk U ψ := by
  refine le_antisymm (iSup₂_le fun P hP => ?_) (le_of_tendsto
    (rare_limit U ψ n hρ hσ S) (Eventually.of_forall fun m =>
      le_iSup₂_of_le (fun i => rare (S i) m) (fun i => rare_mem (hS i) m) le_rfl))
  haveI hp (i : ι) : IsProbabilityMeasure (P i) := (hP i).1
  exact designRisk_upper U ψ n hρ hσ _

theorem design_sup_identical (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ i, 0 < σ i)
    {S : Mat} (hS : S.PosSemidef) :
    (⨆ P ∈ centeredDesign S, designRisk U ψ n ρ σ (fun _ => P)) = noDataRisk U ψ := by
  refine le_antisymm (iSup₂_le fun P hP => ?_) (le_of_tendsto
    (rare_limit U ψ n hρ hσ (fun _ => S)) (Eventually.of_forall fun m =>
      le_iSup₂_of_le (rare S m) (rare_mem hS m) le_rfl))
  haveI hp : IsProbabilityMeasure P := hP.1
  exact designRisk_upper U ψ n hρ hσ _

theorem noData_cube (p : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    noDataRisk (cube p a) id = ENNReal.ofReal (p * a^2) := by
  have hs : ∀ θ ∈ cube p a, ∃ ξ ∈ cube p a, id ξ = -id θ := by
    intro θ hθ
    exact ⟨-θ,fun i => by simpa using hθ i,rfl⟩
  rw [noDataRisk_symmetric hs]
  refine le_antisymm (iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [id_eq,EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin p, a^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hθ i) _
      _ = _ := by simp
  · let x : E p := WithLp.toLp 2 fun _ => a
    refine le_iSup₂_of_le x (show x ∈ cube p a from fun i => (abs_of_nonneg ha).le) ?_
    simp [x, EuclideanSpace.norm_sq_eq]

theorem noData_projection (L : E r →L[ℝ] E p)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) :
    noDataRisk (Metric.closedBall 0 1) L.adjoint = if r = 0 then 0 else 1 := by
  have hs : ∀ θ ∈ Metric.closedBall (0 : E p) 1, ∃ ξ ∈ Metric.closedBall (0 : E p) 1,
      L.adjoint ξ = -L.adjoint θ := by
    intro θ hθ
    exact ⟨-θ,by simpa [Metric.mem_closedBall] using hθ,map_neg _ _⟩
  rw [noDataRisk_symmetric hs]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [show ∀ x : E 0, x = 0 from fun _ => Subsingleton.elim _ _]
  rw [ite_eq_right hr.ne']
  refine le_antisymm (iSup₂_le fun θ hθ => ?_) ?_
  · have hb := adjoint_norm_le_of_orthonormal L hL θ
    rw [Metric.mem_closedBall,dist_zero_right] at hθ
    simpa using ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb.trans hθ) 2)
  · let u := EuclideanSpace.single (⟨0,hr⟩ : Fin r) (1:ℝ)
    have hu : ‖u‖ = 1 := by simp [u]
    refine le_iSup₂_of_le (L u) (by simp [Metric.mem_closedBall,norm_of_orthonormal L hL,hu]) ?_
    rw [adjoint_leftInverse_of_orthonormal L hL u,hu]
    simp

/-- IV.2 has maximal worst-case risk over centered isotropic
designs, independent of sample sizes and privacy. -/
theorem regression_design_sup (p : ℕ) (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    {s : ℝ} (hs : 0 < s) :
    (⨆ P ∈ centeredDesign (1 : Matrix (Fin p) (Fin p) ℝ),
      designRisk (cube p 1) id n ρ (fun _ => s) (fun _ => P)) = p := by
  rw [design_sup_identical _ _ n hρ (fun _ => hs) Matrix.PosSemidef.one,
    noData_cube _ zero_le_one]
  simp

/-- IV.4 permits any collection of second moment matrices. -/
theorem heterogeneous_design_sup (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (hσ : ∀ i, 0 < σ i) {S : ι → Mat} (hS : ∀ i, (S i).PosSemidef) :
    (⨆ P : ι → Measure (E p), ⨆ _ : ∀ i, P i ∈ centeredDesign (S i),
      designRisk (cube p 1) id n ρ σ P) = p := by
  rw [design_sup _ _ n hρ hσ hS,noData_cube _ zero_le_one]
  simp

/-- IV.5 with the original ambient estimator and projected loss.
The result applies in particular to the stated relevance condition. -/
theorem target_design_sup (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (hσ : ∀ i, 0 < σ i) {S : ι → Mat} (hS : ∀ i, (S i).PosSemidef)
    (L : E r →L[ℝ] E p) (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) :
    (⨆ P : ι → Measure (E p), ⨆ _ : ∀ i, P i ∈ centeredDesign (S i),
      projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ (Metric.closedBall 0 1)
        (regressionLaw (n := n) (fun i _ => P i) σ) L.adjoint) = if r = 0 then 0 else 1 := by
  simp_rw [projectedMinimaxRisk_eq _ _ _ _ L hL]
  exact (design_sup _ _ n hρ hσ hS).trans (noData_projection L hL)

/-- The target-relevant clients have exactly the prescribed projection
as their second moment. Every other client has zero design. -/
theorem target_relevant_design_sup (A : Finset ι) (N : ℕ) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 < s)
    (L : E r →L[ℝ] E p) (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) :
    let W := rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ
    (⨆ P : ι → Measure (E p), ⨆ _ : ∀ i, P i ∈ centeredDesign (if i ∈ A then W else 0),
      projectedMinimaxRisk (X := fun _ => E p × E 1) (fun _ => N) (fun _ => β)
        (Metric.closedBall 0 1) (regressionLaw (n := fun _ => N) (fun i _ => P i)
          (fun _ => s)) L.adjoint) = if r = 0 then 0 else 1 := by
  intro W
  refine target_design_sup _ (fun _ => hβ) (fun _ => hs)
    (S := fun i => if i ∈ A then W else 0) (fun i => ?_) L hL
  split_ifs
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (rectangularOperatorMatrix L)
  · exact Matrix.PosSemidef.zero

end FedGaussian
end FormalDP
end
