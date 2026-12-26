import FormalDP.Probability.RefiningPartitions
import FormalDP.Statistics.Experiments.FinitePartitionZeroMass
import FormalDP.LinearAlgebra.InverseLoss

/-!
# Positive refining partitions and Fisher approximation

Actual finite observations for `lem:score-approximating-partitions` and
`eq:partition-information-convergence`. Null atoms are merged by global
measurable label maps; refinement and the score identities hold almost
surely under the reference law.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {p : ℕ}

section FiniteObservation
variable {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]

/-- The score of a positive finite observation, represented by actual normalized
cell integrals on the original sample space. -/
def finitePartitionScore (s : Score P p) (f : X → C) (hf : Measurable f)
    (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) : Score P p where
  toFun := fun x => finiteCellMean P f s.toFun (f x)
  memLp := (memLp_congr_ae (finiteCellMean_eq_condExp f hf hp s.toFun
    (s.memLp.integrable (by norm_num)))).mpr (s.memLp.condExp (by norm_num))
  centered := (integral_congr_ae (finiteCellMean_eq_condExp f hf hp s.toFun
    (s.memLp.integrable (by norm_num)))).trans (conditionalScore s hf.comap_le).centered

theorem finitePartitionScore_eq_conditionalScore (s : Score P p) (f : X → C)
    (hf : Measurable f) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) :
    (finitePartitionScore s f hf hp).toFun =ᵐ[P] (conditionalScore s hf.comap_le).toFun :=
  finiteCellMean_eq_condExp f hf hp s.toFun (s.memLp.integrable (by norm_num))

/-- The full cell-by-score matrix B, before any choice of free count coordinates
or half-L¹ norm representation. -/
def finitePartitionScoreMatrix (s : Score P p) (f : X → C) : Matrix C (Fin p) ℝ :=
  fun c i => (∫ x in f ⁻¹' {c}, s.toFun x ∂P) i

/-- The manuscript information matrix Bᵀ diag(π)⁻¹ B. -/
def finitePartitionInformationMatrix (s : Score P p) (f : X → C) :
    Matrix (Fin p) (Fin p) ℝ := by
  classical
  exact (finitePartitionScoreMatrix s f).transpose *
    Matrix.diagonal (fun c => (P.real (f ⁻¹' {c}))⁻¹) * finitePartitionScoreMatrix s f

/-- Cellwise second moments give precisely Bᵀ diag(π)⁻¹ B. -/
theorem finitePartitionScore_fisherMatrix (s : Score P p) (f : X → C)
    (hf : Measurable f) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) :
    operatorMatrix p (fisherInformation (finitePartitionScore s f hf hp)) =
      finitePartitionInformationMatrix s f := by
  classical
  ext i k
  rw [fisherInformation_matrix_apply]
  simp only [EuclideanSpace.inner_basisFun_real, finitePartitionScore]
  rw [integral_comp_finite_fibers f hf
    (fun c => finiteCellMean P f s.toFun c i * finiteCellMean P f s.toFun c k)]
  rw [finitePartitionInformationMatrix, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro c _
  have hm : P.real (f ⁻¹' {c}) ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨hp c, measure_ne_top _ _⟩
  simp only [finiteCellMean, PiLp.smul_apply, smul_eq_mul, finitePartitionScoreMatrix]
  change (P.real (f ⁻¹' {c}))⁻¹ * _ * ((P.real (f ⁻¹' {c}))⁻¹ * _) *
    P.real (f ⁻¹' {c}) = _
  field_simp

/-- Every positive-cell partition has a positive-semidefinite information matrix. -/
theorem finitePartitionInformationMatrix_posSemidef (s : Score P p) (f : X → C)
    (hf : Measurable f) (hp : ∀ c, P (f ⁻¹' {c}) ≠ 0) :
    (finitePartitionInformationMatrix s f).PosSemidef := by
  rw [← finitePartitionScore_fisherMatrix s f hf hp, operatorMatrix_posSemidef_iff]
  exact fisherInformation_positiveSemidefinite _

end FiniteObservation

section CountablyGenerated
variable [MeasurableSpace.CountablyGenerated X]

/-- A single positive-cell refining sequence preserves conditional expectations
for all finite-dimensional functions, independently of moment assumptions. -/
theorem exists_positive_refining_partition_sequence_condExp :
    ∃ (d : ℕ → ℕ) (f : (j : ℕ) → X → Option (Fin (d j)))
      (_hf : ∀ j, Measurable (f j)),
      (∀ j c, P (f j ⁻¹' {c}) ≠ 0) ∧
      (∀ j k, j ≤ k → ∃ r : Option (Fin (d k)) → Option (Fin (d j)),
        f j =ᵐ[P] r ∘ f k) ∧
      ∀ (p : ℕ) (s : X → E p) j,
        P[s | MeasurableSpace.comap (f j) inferInstance] =ᵐ[P]
          P[s | refiningMeasurableSpace X j] := by
  classical
  choose d f hf hp r t hforward hback using fun j =>
    exists_positive_finite_partition_equivalent (P := P)
      (refiningPartitionMap X j) (refiningPartitionMap_measurable j)
  refine ⟨d, f, hf, hp, ?_, ?_⟩
  · intro j k hjk
    refine ⟨r j ∘ (fun v : Fin k → Bool => fun i : Fin j => v (Fin.castLE hjk i)) ∘ t k, ?_⟩
    filter_upwards [hback k] with x hx
    rw [hforward j, refiningPartitionMap_refines hjk]
    change r j (fun i => refiningPartitionMap X k x (Fin.castLE hjk i)) =
      r j (fun i => t k (f k x) (Fin.castLE hjk i))
    rw [hx]
    rfl
  · intro q s j
    have he := condExp_eq_of_observation_equiv_ae s
      (refiningPartitionMap_measurable j) (hf j)
      (measurable_of_finite (r j)) (measurable_of_finite (t j))
      (hforward j) (hback j)
    simpa only [refiningPartitionMap_comap] using he


/-- `lem:ambient-kernel-implementation`, integrable-score partition step:
one positive-cell sequence refines modulo null sets and approximates every
integrable finite-dimensional function in L¹. The sequence is chosen before the function. -/
theorem exists_L1_approximating_positive_refining_partitions :
    ∃ (d : ℕ → ℕ) (f : (j : ℕ) → X → Option (Fin (d j)))
      (_hf : ∀ j, Measurable (f j)),
      (∀ j c, P (f j ⁻¹' {c}) ≠ 0) ∧
      (∀ j k, j ≤ k → ∃ r : Option (Fin (d k)) → Option (Fin (d j)),
        f j =ᵐ[P] r ∘ f k) ∧
      ∀ (p : ℕ) (s : X → E p), Integrable s P →
        Tendsto (fun j => ∫ x, ‖P[s | MeasurableSpace.comap (f j) inferInstance] x - s x‖ ∂P)
          atTop (𝓝 0) := by
  obtain ⟨d, f, hf, hp, hr, he⟩ :=
    exists_positive_refining_partition_sequence_condExp (P := P)
  refine ⟨d, f, hf, hp, hr, ?_⟩
  intro p s hs
  have h : ∀ j, (∫ x, ‖P[s | MeasurableSpace.comap (f j) inferInstance] x - s x‖ ∂P) =
      ∫ x, ‖P[s | refiningMeasurableSpace X j] x - s x‖ ∂P := by
    intro j
    apply integral_congr_ae
    filter_upwards [he p s j] with x hx
    rw [hx]
  simp_rw [h]
  exact tendsto_condExp_L1_euclidean hs

/-- Positive-cell representatives of a single refining sequence, selected
independently of the score. Their conditional scores agree with those of the
raw finite sigma-algebras for every finite-dimensional score. -/
theorem exists_positive_refining_partition_sequence :
    ∃ (d : ℕ → ℕ) (f : (j : ℕ) → X → Option (Fin (d j)))
      (hf : ∀ j, Measurable (f j)),
      (∀ j c, P (f j ⁻¹' {c}) ≠ 0) ∧
      (∀ j k, j ≤ k → ∃ r : Option (Fin (d k)) → Option (Fin (d j)),
        f j =ᵐ[P] r ∘ f k) ∧
      ∀ (p : ℕ) (s : Score P p) j,
        (conditionalScore s (hf j).comap_le).toFun =ᵐ[P]
          (conditionalScore s (refiningMeasurableSpace_le j)).toFun := by
  obtain ⟨d, f, hf, hp, hr, he⟩ :=
    exists_positive_refining_partition_sequence_condExp (P := P)
  refine ⟨d, f, hf, hp, hr, ?_⟩
  intro p s j
  simpa only [conditionalScore] using he p s.toFun j

/-- Coordinate-wise conditional scores on the generator filtration. -/
theorem refining_conditionalScore_coord (s : Score P p) (j : ℕ) (i : Fin p) :
    (fun x => (conditionalScore s (refiningMeasurableSpace_le j)).toFun x i) =ᵐ[P]
      P[(fun x => s.toFun x i) | refiningMeasurableSpace X j] := by
  simpa only [EuclideanSpace.inner_basisFun_real] using
    conditionalScore_inner s (refiningMeasurableSpace_le j)
      (EuclideanSpace.basisFun (Fin p) ℝ i)

/-- The actual vector L² error tends to zero, including dimension zero. -/
theorem refining_conditionalScore_L2_tendsto (s : Score P p) :
    Tendsto (fun j => ∫ x,
      ‖(conditionalScore s (refiningMeasurableSpace_le j)).toFun x - s.toFun x‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hcoord (i : Fin p) : MemLp (fun x => s.toFun x i) 2 P := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      s.memLp.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ i)
  have he (j : ℕ) :
      (∫ x, ‖(conditionalScore s (refiningMeasurableSpace_le j)).toFun x - s.toFun x‖ ^ 2 ∂P) =
      ∑ i, ∫ x, (P[(fun y => s.toFun y i) | refiningMeasurableSpace X j] x - s.toFun x i)^2 ∂P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [refining_conditionalScore_coord s j i] with x hx
      simp only [PiLp.sub_apply]
      rw [hx]
    · intro i _
      have hi := ((conditionalScore s (refiningMeasurableSpace_le j)).memLp.sub s.memLp).inner_const (𝕜 := ℝ)
        (EuclideanSpace.basisFun (Fin p) ℝ i)
      simpa only [EuclideanSpace.inner_basisFun_real, Pi.sub_apply] using hi.integrable_sq
  simp_rw [he]
  simpa using tendsto_finsetSum Finset.univ fun i _ => tendsto_condExp_sq (hcoord i)

/-- Refining the observation increases the actual conditional Fisher operator. -/
theorem refining_conditionalScore_fisher_mono (s : Score P p) {j k : ℕ} (hjk : j ≤ k) :
    LoewnerLE (fisherInformation (conditionalScore s (refiningMeasurableSpace_le j)))
      (fisherInformation (conditionalScore s (refiningMeasurableSpace_le k))) := by
  refine ⟨?_, fun h => ?_⟩
  · simp [fisherInformation_selfAdjoint]
  · change 0 ≤ ⟪h, fisherInformation (conditionalScore s (refiningMeasurableSpace_le k)) h -
      fisherInformation (conditionalScore s (refiningMeasurableSpace_le j)) h⟫
    rw [inner_sub_right, sub_nonneg, fisherInformation_quadratic, fisherInformation_quadratic]
    have he (l : ℕ) :
        (∫ x, ⟪(conditionalScore s (refiningMeasurableSpace_le l)).toFun x, h⟫^2 ∂P) =
        ∫ x, (P[(fun y => ⟪s.toFun y, h⟫) | refiningMeasurableSpace X l] x)^2 ∂P := by
      apply integral_congr_ae
      filter_upwards [conditionalScore_inner s (refiningMeasurableSpace_le l) h] with x hx
      rw [hx]
    rw [he, he]
    exact integral_condExp_sq_mono (s.memLp.inner_const h) hjk

/-- Entrywise, hence finite-dimensional matrix, convergence to the original Fisher information. -/
theorem refining_conditionalScore_fisherMatrix_tendsto (s : Score P p) :
    Tendsto (fun j => operatorMatrix p (fisherInformation
      (conditionalScore s (refiningMeasurableSpace_le j)))) atTop
      (𝓝 (operatorMatrix p (fisherInformation s))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro k
  simp only [fisherInformation_matrix_apply, EuclideanSpace.inner_basisFun_real]
  have he (j : ℕ) :
      (∫ x, (conditionalScore s (refiningMeasurableSpace_le j)).toFun x i *
        (conditionalScore s (refiningMeasurableSpace_le j)).toFun x k ∂P) =
      ∫ x, P[(fun y => s.toFun y i) | refiningMeasurableSpace X j] x *
        P[(fun y => s.toFun y k) | refiningMeasurableSpace X j] x ∂P :=
    integral_congr_ae ((refining_conditionalScore_coord s j i).mul
      (refining_conditionalScore_coord s j k))
  simp_rw [he]
  apply tendsto_condExp_gram
  intro l
  simpa only [EuclideanSpace.inner_basisFun_real] using
    s.memLp.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ l)

/-- `lem:score-approximating-partitions`, including the actual positive labels,
mod-null refinement, L² cell-score approximation, Loewner monotonicity,
matrix convergence, and eventual positive definiteness. All properties refer
to the same partition sequence. -/
theorem exists_score_approximating_positive_partitions (s : Score P p)
    (hI : PositiveDefinite (fisherInformation s)) :
    ∃ (d : ℕ → ℕ) (f : (j : ℕ) → X → Option (Fin (d j)))
      (hf : ∀ j, Measurable (f j)) (hp : ∀ j c, P (f j ⁻¹' {c}) ≠ 0),
      (∀ j k, j ≤ k → ∃ r : Option (Fin (d k)) → Option (Fin (d j)),
        f j =ᵐ[P] r ∘ f k) ∧
      Tendsto (fun j => ∫ x, ‖finiteCellMean P (f j) s.toFun (f j x) - s.toFun x‖^2 ∂P)
        atTop (𝓝 0) ∧
      (∀ j k, j ≤ k → LoewnerLE
        (fisherInformation (finitePartitionScore s (f j) (hf j) (hp j)))
        (fisherInformation (finitePartitionScore s (f k) (hf k) (hp k)))) ∧
      Tendsto (fun j => finitePartitionInformationMatrix s (f j)) atTop
        (𝓝 (operatorMatrix p (fisherInformation s))) ∧
      (∀ᶠ j in atTop, (finitePartitionInformationMatrix s (f j)).PosDef) := by
  obtain ⟨d, f, hf, hp, hrefine, hcond⟩ :=
    exists_positive_refining_partition_sequence (P := P)
  have hae (j : ℕ) : (finitePartitionScore s (f j) (hf j) (hp j)).toFun =ᵐ[P]
      (conditionalScore s (refiningMeasurableSpace_le j)).toFun :=
    (finitePartitionScore_eq_conditionalScore s (f j) (hf j) (hp j)).trans (hcond p s j)
  have hF (j : ℕ) : fisherInformation (finitePartitionScore s (f j) (hf j) (hp j)) =
      fisherInformation (conditionalScore s (refiningMeasurableSpace_le j)) :=
    fisherInformation_congr_ae _ _ (hae j)
  have hmat (j : ℕ) : finitePartitionInformationMatrix s (f j) =
      operatorMatrix p (fisherInformation (conditionalScore s (refiningMeasurableSpace_le j))) := by
    rw [← finitePartitionScore_fisherMatrix s (f j) (hf j) (hp j), hF]
  have hlim : Tendsto (fun j => finitePartitionInformationMatrix s (f j)) atTop
      (𝓝 (operatorMatrix p (fisherInformation s))) := by
    simp_rw [hmat]
    exact refining_conditionalScore_fisherMatrix_tendsto s
  refine ⟨d, f, hf, hp, hrefine, ?_, ?_, hlim, ?_⟩
  · have he (j : ℕ) :
        (∫ x, ‖finiteCellMean P (f j) s.toFun (f j x) - s.toFun x‖^2 ∂P) =
        ∫ x, ‖(conditionalScore s (refiningMeasurableSpace_le j)).toFun x - s.toFun x‖^2 ∂P := by
      apply integral_congr_ae
      filter_upwards [hae j] with x hx
      change finiteCellMean P (f j) s.toFun (f j x) = _ at hx
      rw [hx]
    simp_rw [he]
    exact refining_conditionalScore_L2_tendsto s
  · intro j k hjk
    rw [hF, hF]
    exact refining_conditionalScore_fisher_mono s hjk
  · have hd := (continuous_id.matrix_det.tendsto _).comp hlim
    have hpos := (operatorMatrix_posDef_iff (fisherInformation s)).mpr hI
    filter_upwards [hd.eventually (eventually_gt_nhds hpos.det_pos)] with j hj
    exact (finitePartitionInformationMatrix_posSemidef s (f j) (hf j) (hp j)).posDef_iff_det_ne_zero.mpr hj.ne'

/-- Remove the finite singular prefix once, preserving the same refining
sequence for every target and weight. Inverse Fisher information and all
finite-dimensional target trace constants then converge on this sequence.
This is the partition-selection step in `lem:influence-estimator-attainment`;
it does not yet construct a private release or prove its risk. -/
theorem exists_nonsingular_score_partitions (s : Score P p)
    (hI : PositiveDefinite (fisherInformation s)) :
    ∃ (d : ℕ → ℕ) (f : (j : ℕ) → X → Option (Fin (d j)))
      (hf : ∀ j, Measurable (f j)) (hp : ∀ j c, P (f j ⁻¹' {c}) ≠ 0),
      (∀ j, (finitePartitionInformationMatrix s (f j)).PosDef) ∧
      (∀ j k, j ≤ k → ∃ r : Option (Fin (d k)) → Option (Fin (d j)),
        f j =ᵐ[P] r ∘ f k) ∧
      Tendsto (fun j => ∫ x, ‖finiteCellMean P (f j) s.toFun (f j x) - s.toFun x‖^2 ∂P)
        atTop (𝓝 0) ∧
      (∀ j k, j ≤ k → LoewnerLE
        (fisherInformation (finitePartitionScore s (f j) (hf j) (hp j)))
        (fisherInformation (finitePartitionScore s (f k) (hf k) (hp k)))) ∧
      Tendsto (fun j => finitePartitionInformationMatrix s (f j)) atTop
        (𝓝 (operatorMatrix p (fisherInformation s))) ∧
      Tendsto (fun j => (finitePartitionInformationMatrix s (f j))⁻¹) atTop
        (𝓝 (operatorMatrix p (fisherInformation s))⁻¹) ∧
      ∀ (m : ℕ) (J : Matrix (Fin m) (Fin p) ℝ) (W : Matrix (Fin m) (Fin m) ℝ),
        Tendsto (fun j => Matrix.trace (W * J *
          (finitePartitionInformationMatrix s (f j))⁻¹ * J.transpose)) atTop
          (𝓝 (Matrix.trace (W * J * (operatorMatrix p (fisherInformation s))⁻¹ * J.transpose))) := by
  obtain ⟨d, f, hf, hp, hrefine, hL2, hmono, hlim, hpos⟩ :=
    exists_score_approximating_positive_partitions s hI
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  have hshift : Tendsto (fun j : ℕ => N + j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j N) tendsto_id
  have hI' := (operatorMatrix_posDef_iff (fisherInformation s)).mpr hI
  have hinv : Tendsto (fun j => (finitePartitionInformationMatrix s (f (N + j)))⁻¹)
      atTop (𝓝 (operatorMatrix p (fisherInformation s))⁻¹) :=
    (posDef_inverse_continuousAt hI').tendsto.comp (hlim.comp hshift)
  refine ⟨(fun j => d (N + j)), (fun j => f (N + j)),
    (fun j => hf (N + j)), (fun j => hp (N + j)),
    (fun j => hN (N + j) (Nat.le_add_right N j)),
    (fun j k hjk => hrefine _ _ (Nat.add_le_add_left hjk N)),
    hL2.comp hshift, (fun j k hjk => hmono _ _ (Nat.add_le_add_left hjk N)),
    hlim.comp hshift, hinv, ?_⟩
  intro m J W
  have htrace : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ =>
      Matrix.trace (W * J * A * J.transpose)) := by fun_prop
  exact htrace.continuousAt.tendsto.comp hinv

end CountablyGenerated
end FormalDP
