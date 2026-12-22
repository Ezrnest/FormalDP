import FormalDP.Papers.FederatedVanTrees.Allocation.TargetTrace
import FormalDP.Papers.FederatedVanTrees.Information.Homogeneous

/-!
# The heterogeneous trace consequence of III.3–4

The norm in the information cap is the operator norm of the raw Fisher
map. Taking the trace before integration gives a parameter-dependent
budget. For a common record law the expression reduces to III.1–2.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
variable {p : ℕ} {ι Θ : Type*}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

def clientTraceCap (J : Mat) (t : ℝ) :=
  min (t * ‖(operatorMatrix p).symm J‖) J.trace

theorem raw_opNorm_bound {J : Mat} (hJ : J.PosSemidef) :
    (‖(operatorMatrix p).symm J‖ • (1 : Mat) - J).PosSemidef := by
  let L := (operatorMatrix p).symm J
  have he : operatorMatrix p L = J := (operatorMatrix p).apply_symm_apply _
  have hL : PositiveSemidefinite L := (operatorMatrix_posSemidef_iff L).mp (he.symm ▸ hJ)
  have h := (loewnerLE_iff_matrix _ _).mp (loewnerLE_add_id_of_norm_sub_le 0 L (by simp)
    hL.1 (show ‖L - 0‖ ≤ ‖L‖ by simp))
  rw [zero_add, map_smul, he,
    show operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 from LinearMap.toMatrix_id _] at h
  exact h

theorem clientTraceCap_bound {J A : Mat} {t : ℝ} (hJ : J.PosSemidef)
    (hA : A.PosSemidef) (hu : (J - A).PosSemidef)
    (ht : Matrix.trace (rangeInverse hJ.isHermitian * A) ≤ t) :
    A.trace ≤ clientTraceCap J t := by
  refine le_min ?_ (by simpa only [Matrix.trace_sub, sub_nonneg] using hu.trace_nonneg)
  obtain ⟨B,hB,_,hb,he⟩ := (informationAllocation_iff hJ t).mp ⟨hA,hu,ht⟩
  have h := trace_mul_mono_right hB (raw_opNorm_bound hJ)
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at h
  rw [← he, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self _ hJ.nonneg, Matrix.trace_mul_comm,
    mul_comm t]
  exact h.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

def heterogeneousTraceBudget [Fintype ι] (n : ι → ℕ) (ρ : ι → ℝ) (J : ι → Mat) :=
  ∑ i, clientTraceCap (J i) ((Real.exp (2 * ρ i) - 1) * (n i : ℝ))

theorem heterogeneousTraceBudget_iid [Fintype ι] (n : ι → ℕ) (ρ : ι → ℝ)
    (I : E p →L[ℝ] E p) :
    heterogeneousTraceBudget n ρ (fun i => operatorMatrix p ((n i : ℝ) • I)) =
      federatedTraceBudget n ρ I := by
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [clientTraceCap, ContinuousLinearEquiv.symm_apply_apply, norm_smul, Real.norm_natCast,
    map_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  ring

namespace FederatedProtocol
variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
    {n : ι → ℕ} {ρ : ι → ℝ} {X PrivateSeed : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (PrivateSeed i)]
    {G M : Type*} [MeasurableSpace G] [MeasurableSpace M] (P : FederatedProtocol G PrivateSeed X M n)
    (μ : (i : ι) → Fin (n i) → Measure (X i)) [∀ i j, IsProbabilityMeasure (μ i j)]
    (s : ∀ i j, Score (μ i j) p)

/-- The unnumbered heterogeneous trace bound immediately following III.3. -/
theorem heterogeneous_trace (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsTranscriptZCDP ρ)
    {Q : Measure (G × (ℕ → ι × M))} (t : Score Q p) (ht : P.IsIndependentTranscriptScore μ s t) :
    Matrix.trace (operatorMatrix p (fisherInformation t)) ≤
      heterogeneousTraceBudget n ρ (clientFisher μ s) := by
  obtain ⟨he,h⟩ := P.matrix_contraction μ s hρ hP t ht
  rw [he, Matrix.trace_sum]
  exact Finset.sum_le_sum fun i _ => clientTraceCap_bound (clientFisher_posSemidef μ s i)
    (h i).1 (h i).2.1 (h i).2.2

end FederatedProtocol


namespace AllocationData
variable [Fintype ι] [MeasurableSpace Θ] (D : AllocationData Θ ι p)

def traceBudget (θ : Θ) := heterogeneousTraceBudget D.n D.ρ (D.J θ)

theorem traceBudget_nonneg (θ : Θ) : 0 ≤ D.traceBudget θ :=
  Finset.sum_nonneg fun i _ => le_min (mul_nonneg (D.budget_nonneg i) (norm_nonneg _))
    (D.psd θ i).trace_nonneg

theorem traceBudget_integrable : Integrable D.traceBudget D.prior := by
  apply integrable_finsetSum
  intro i _
  have hJ := (integrable_norm_iff (D.measurable i).aestronglyMeasurable).mp (D.integrable i)
  exact ((((operatorMatrix p).symm.integrable_comp_iff.mpr hJ).norm).const_mul
    (D.budget i)).inf ((Matrix.traceLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap.integrable_comp hJ)

theorem field_trace {B : Θ → ι → Mat} (hb : B ∈ D.feasible) (θ : Θ) :
    (allocatedFisher D.J B θ).trace ≤ D.traceBudget θ := by
  rw [allocatedFisher, Matrix.trace_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hl,hu,ht⟩ := (hb i).2 θ
  have h := (informationAllocation_iff (A := CFC.sqrt (D.J θ i) * B θ i * CFC.sqrt (D.J θ i))
    (D.psd θ i) (D.budget i)).mpr ⟨B θ i,hl,hu,ht,rfl⟩
  exact clientTraceCap_bound (D.psd θ i) h.1 h.2.1 h.2.2

theorem total_trace {B : Θ → ι → Mat} (hb : B ∈ D.feasible) :
    (D.total B).trace ≤ (∫ θ, D.traceBudget θ ∂D.prior) + D.J₀.trace := by
  let tr := (Matrix.traceLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap
  have he := (tr.integral_comp_comm (D.integrable_field hb)).symm
  change Matrix.trace (∫ θ, allocatedFisher D.J B θ ∂D.prior) =
    ∫ θ, Matrix.trace (allocatedFisher D.J B θ) ∂D.prior at he
  rw [D.total_eq hb, Matrix.trace_add, he, add_comm]
  exact add_le_add_left (integral_mono (tr.integrable_comp (D.integrable_field hb))
    D.traceBudget_integrable (D.field_trace hb)) _

theorem trace_lower (h : D.J₀.PosDef) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, D.traceBudget θ ∂D.prior) + D.J₀.trace)) ≤
      federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · simp [hp]
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have ht := add_pos_of_nonneg_of_pos
    (integral_nonneg (μ := D.prior) (D.traceBudget_nonneg)) h.trace_pos
  refine le_iInf fun B => le_iInf fun hb => ?_
  have hd := D.total_posDef h hb
  change _ ≤ extendedInverseLoss 1 (D.total B)
  rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hd]
  apply ENNReal.ofReal_le_ofReal
  simpa [finiteInverseLoss] using inverseTrace_ray hd (1 : Mat) (1 : Mat) ht
    (by simpa [traceQuadratic] using D.total_trace hb)

end AllocationData
end FormalDP
end
