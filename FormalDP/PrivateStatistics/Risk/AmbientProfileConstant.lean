import Mathlib.LinearAlgebra.Isomorphisms
import FormalDP.Analysis.ScalarSliceDuality
import FormalDP.Privacy.LinearProfileNoise
import FormalDP.PrivateStatistics.Risk.ProfileNoise
import FormalDP.PrivateStatistics.ProfileRisk
import FormalDP.Statistics.Decision.OnePointRisk
import FormalDP.PrivateStatistics.DPExpandingWindowConcrete

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators RealInnerProductSpace
namespace FormalDP

/-! The ambient profile objective keeps the profile input space separate from
the finite-dimensional action space.  This is the exact score-slice object:
the kernel is evaluated at `A h` and the target is `J h`. -/

def ambientScoreSliceRisk
    {κ : ℝ} {V Θ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V]
    (K : ProfileKernel κ V (E d))
    (A : Θ → V) (J : Θ → E d) (W : E d →L[ℝ] E d) : ℝ≥0∞ :=
  ⨆ h : Θ, ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h)

def ambientProfileConstant
    (κ : ℝ) {V Θ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V]
    (A : Θ → V) (J : Θ → E d) (W : E d →L[ℝ] E d) : ℝ≥0∞ :=
  ⨅ K : ProfileKernel κ V (E d), ambientScoreSliceRisk K A J W

/-- Positive rescaling of the loss preserves the full extended minimax value. -/
theorem ambientProfileConstant_smul_weight
    {V Θ : Type*} [MeasurableSpace V] [PseudoMetricSpace V] {d : ℕ}
    (κ : ℝ) (A : Θ → V) (J : Θ → E d) (W : E d →L[ℝ] E d)
    (w : ℝ) (hw : 0 < w) :
    ambientProfileConstant κ A J (w • W) = ENNReal.ofReal w * ambientProfileConstant κ A J W := by
  have hl (t z : E d) : quadraticLoss (w • W) t z = ENNReal.ofReal w * quadraticLoss W t z := by
    simp only [quadraticLoss, smul_apply, real_inner_smul_right,
      ENNReal.ofReal_mul hw.le]
  unfold ambientProfileConstant ambientScoreSliceRisk
  simp_rw [hl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ENNReal.mul_iSup, ← ENNReal.mul_iInf_of_ne (ne_of_gt (ENNReal.ofReal_pos.mpr hw)) ENNReal.ofReal_ne_top]

/-- `eq:abstract-extension-constant`, finiteness paragraph: construct the actual
profile kernel by coordinatewise Hahn–Banach extension and centered Laplace
noise. The same noise law gives uniform finite risk on the entire slice. -/
theorem exists_ambientProfileKernel_finite_risk
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : ℕ}
    (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d) (hA : Function.Injective A)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (T : V →L[ℝ] E d) (N : FiniteDimensionalCenteredNoise d)
      (K : ProfileKernel κ V (E d)),
      (∀ h, T (A h) = J h) ∧
      (∀ x, K.kernel x = N.translatedLaw (T x)) ∧
      ambientScoreSliceRisk K A J W = ENNReal.ofReal (N.weightedSecondMoment W) := by
  classical
  let Ac := A.toContinuousLinearMap
  let Jc := J.toContinuousLinearMap
  have hex (i : Fin d) : ∃ L : V →L[ℝ] ℝ, ∀ h, L (A h) = J h i := by
    obtain ⟨_, _, L, hL, _⟩ := scalarSliceDualNorm_duality Ac
      ((PiLp.proj 2 (fun _ : Fin d => ℝ) i).comp Jc) hA
    exact ⟨L, hL⟩
  choose L hL using hex
  let T : V →L[ℝ] E d := ∑ i : Fin d,
    (L i).smulRight ((EuclideanSpace.basisFun (Fin d) ℝ) i)
  have hT (h : H) : T (A h) = J h := by
    ext i
    simp [T, hL, EuclideanSpace.basisFun_apply, Pi.single_apply]
  let N := linearProfileNoise T κ
  let K := linearProfileKernel T κ hκ
  refine ⟨T, N, K, hT, fun x => linearProfileKernel_apply T κ hκ x, ?_⟩
  have hr (h : H) : (∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h)) =
      ENNReal.ofReal (N.weightedSecondMoment W) := by
    rw [linearProfileKernel_apply, hT]
    simpa only [sub_self, map_zero, inner_zero_left, zero_add] using
      N.translatedLaw_quadraticLoss W hW (J h) (J h)
  simp only [ambientScoreSliceRisk, hr, iSup_const]

/-- `eq:abstract-extension-constant`: the complete ambient minimax constant is finite. -/
theorem ambientProfileConstant_ne_top_of_injective
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : ℕ}
    (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d) (hA : Function.Injective A)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) : ambientProfileConstant κ A J W ≠ ∞ := by
  obtain ⟨T, N, K, _, _, hK⟩ := exists_ambientProfileKernel_finite_risk A J hA W hW hκ
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((iInf_le (fun K : ProfileKernel κ V (E d) => ambientScoreSliceRisk K A J W) K).trans hK.le)

/-- The full ambient profile class optimized on a fixed parameter window. -/
def ambientWindowProfileConstant
    (κ : ℝ) {V Θ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V]
    (A : Θ → V) (J : Θ → E d) (W : E d →L[ℝ] E d) (H : Set Θ) : ℝ≥0∞ :=
  ⨅ K : ProfileKernel κ V (E d), ⨆ h ∈ H,
    ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h)

/-- Countable expanding windows exhaust the full ambient score-slice value.
Compactness selects one common kernel; this is not a formal interchange of
infimum and supremum. Infinite values and arbitrary score maps are retained. -/
theorem ambientProfileConstant_eq_iSup_window
    (κ : ℝ) {V Θ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V] [BorelSpace V] [SecondCountableTopology V]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : Θ → V) (J : Θ → E d) (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (window : ℕ → Set Θ) (hm : Monotone window) (hcover : (⋃ j, window j) = Set.univ) :
    ambientProfileConstant κ A J W =
      ⨆ j, ambientWindowProfileConstant κ A J W (window j) := by
  let input : Θ → ProbabilityMeasure V := fun h => ⟨Measure.dirac (A h), inferInstance⟩
  have hp (K : ProfileKernel κ V (E d)) (h : Θ) :
      dpExpandingWindowPointRisk κ K input (fun h z => quadraticLoss W (J h) z) h =
        ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h) := by
    change (∫⁻ z, quadraticLoss W (J h) z ∂((Measure.dirac (A h)).bind K.kernel)) = _
    rw [Measure.dirac_bind K.kernel.measurable]
  have hv := dpExpandingWindow_iSup_window_eq_iInf_quadratic κ hκ hκ1 J W hW
    input window hm hcover
  unfold dpExpandingWindowValue dpExpandingWindowRisk at hv
  simp_rw [hp] at hv
  simpa only [ambientProfileConstant, ambientScoreSliceRisk, ambientWindowProfileConstant,
    Set.mem_univ, iSup_true] using hv.symm

theorem ambientScoreSliceRisk_le_of_pointwise
    {κ : ℝ} {V Θ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V]
    (K : ProfileKernel κ V (E d))
    (A : Θ → V) (J : Θ → E d) (W : E d →L[ℝ] E d)
    (C : ℝ≥0∞)
    (hK : ∀ h : Θ, (∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h)) ≤ C) :
    ambientScoreSliceRisk K A J W ≤ C := by
  unfold ambientScoreSliceRisk
  exact iSup_le hK

theorem ambientProfileConstant_le_of_kernel_risk
    {κ : ℝ} {V Θ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V]
    (A : Θ → V) (J : Θ → E d) (W : E d →L[ℝ] E d)
    (K : ProfileKernel κ V (E d)) (C : ℝ≥0∞)
    (hK : ∀ h : Θ, (∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h)) ≤ C) :
    ambientProfileConstant κ A J W ≤ C := by
  exact (iInf_le (fun K : ProfileKernel κ V (E d) => ambientScoreSliceRisk K A J W) K).trans
    (ambientScoreSliceRisk_le_of_pointwise K A J W C hK)

/-! A compactified common limit is consumed only after the cemetery point is
restored.  This lemma is deliberately pointwise in the restored limit risk;
the preceding actual-law LSC theorem supplies those inequalities, including
infinite finite-sample risks and without a UI hypothesis. -/

theorem ambientProfileConstant_le_of_restored_kernel
    {κ : ℝ} {V Θ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V]
    (A : Θ → V) (J : Θ → E d) (W : E d →L[ℝ] E d)
    (K : ProfileKernel κ V (OnePoint (E d))) (fallback : E d)
    (C : ℝ≥0∞)
    (hK : ∀ h : Θ,
      (∫⁻ z, quadraticLoss W (J h) z ∂
        ((K.kernel (A h) : Measure (OnePoint (E d))).map
          (onePointRestore fallback))) ≤ C) :
    ambientProfileConstant κ A J W ≤ C := by
  let K' : ProfileKernel κ V (E d) :=
    K.postprocess (onePointRestore fallback : OnePoint (E d) → E d)
      (measurable_onePointRestore fallback)
  apply ambientProfileConstant_le_of_kernel_risk A J W K' C
  intro h
  simpa [K', ProfileKernel.postprocess_kernel] using hK h

/-! This is the order-theoretic closure used by the actual lower bound.  The
input `R h n` is the original normalized risk, while `hLSC` is supplied by
the actual compactified weak-limit theorem (for example, the normalized iid
bridge).  Thus the statement consumes an actual-risk liminf rather than a
supplied Bayes risk. -/

theorem ambientProfileConstant_le_of_restored_kernel_liminf
    {κ : ℝ} {V Θ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V]
    (A : Θ → V) (J : Θ → E d) (W : E d →L[ℝ] E d)
    (K : ProfileKernel κ V (OnePoint (E d))) (fallback : E d)
    (R : Θ → ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hLSC : ∀ h : Θ,
      (∫⁻ z, quadraticLoss W (J h) z ∂
        ((K.kernel (A h) : Measure (OnePoint (E d))).map
          (onePointRestore fallback))) ≤ liminf (R h) atTop)
    (hbound : ∀ h : Θ, liminf (R h) atTop ≤ C) :
    ambientProfileConstant κ A J W ≤ C := by
  apply ambientProfileConstant_le_of_restored_kernel A J W K fallback C
  intro h
  exact (hLSC h).trans (hbound h)

/-! Concrete composition with the actual centered iid output.  The common
compactified kernel is only used through its fiber weak-limit hypothesis;
the right side remains the original mechanism's quadratic risk. -/

theorem ambientProfileConstant_le_of_actual_iid_liminf
    {X V : Type*} [MeasurableSpace X]
    [MeasurableSpace V] [PseudoMetricSpace V]
    {p d : ℕ}
    (A : E p → V) (ψ : E p → E d) (L : E p →L[ℝ] E d)
    (θ₀ : E p) (N : ℕ → ℕ)
    (M : ∀ n, EstimatorKernel X (N n) d)
    (P : E p → ℕ → ProbabilityMeasure X) (τ : ℕ → ℝ)
    (hψ : HasFDerivAt ψ L θ₀) (hτ : Tendsto τ atTop atTop)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    {κ : ℝ} (K : ProfileKernel κ V (OnePoint (E d)))
    (fallback : E d) (C : ℝ≥0∞)
    (hweak : ∀ h : E p, Tendsto (fun n => onePointMap
      (⟨iidOutputLaw ((M n).postprocess
        (centeredScaledReadout (ψ θ₀) (τ n))
        (centeredScaledReadout_measurable (ψ θ₀) (τ n)))
        (P h n : Measure X), inferInstance⟩ : ProbabilityMeasure (E d)))
      atTop (𝓝 (⟨K.kernel (A h), inferInstance⟩ :
        ProbabilityMeasure (OnePoint (E d)))))
    (hbound : ∀ h : E p,
      liminf (fun n => ENNReal.ofReal ((τ n)^2) *
        quadraticRisk (M n) (iidLaw (P h n : Measure X) (N n)) W
          (ψ (θ₀ + (τ n)⁻¹ • h))) atTop ≤ C) :
    ambientProfileConstant κ A (fun h => L h) W ≤ C := by
  apply ambientProfileConstant_le_of_restored_kernel_liminf
    A (fun h => L h) W K fallback
    (fun h n => ENNReal.ofReal ((τ n)^2) *
      quadraticRisk (M n) (iidLaw (P h n : Measure X) (N n)) W
        (ψ (θ₀ + (τ n)⁻¹ • h))) C
  · intro h
    exact normalized_iid_quadraticRisk_liminf_of_compactified_output_indexed
      N M (P h) ψ L θ₀ h hψ τ hτ hW
        (⟨K.kernel (A h), inferInstance⟩ : ProbabilityMeasure (OnePoint (E d)))
        fallback (hweak h)
  · exact hbound

end FormalDP

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP
variable {V X : Type*} [MeasurableSpace V] [PseudoMetricSpace V]
  [MeasurableSpace X] {p d n : ℕ} {κ : ℝ}
/-- Transfer a bounded readout of an arbitrary ambient kernel from its ideal
score input to an actual dataset query. No additive representation is used. -/
theorem ambientScoreSliceRisk_query_transfer
    (K : ProfileKernel κ V (E d)) (A : E p → V)
    (J : E p → E d) (W : E d →L[ℝ] E d)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → V) (hq : Measurable q)
    (h : E p) (r : ℝ) (readout : E d → E d) (hr : Measurable readout)
    (B : ℝ≥0) (c : ℝ≥0∞)
    (hbound : ∀ z, quadraticLoss W (J h) (readout z) ≤ B)
    (hcontract : ∀ z, quadraticLoss W (J h) (readout z) ≤
      c * quadraticLoss W (J (r • h)) z) :
    mechanismRisk (K.mechanism q hq) P
        (fun z => quadraticLoss W (J h) (readout z)) ≤
      ∫⁻ S, profileFactor κ (dist (q S) (A (r • h))) *
          (c * ambientScoreSliceRisk K A J W) +
        (B : ℝ≥0∞) * profileDefect κ (dist (q S) (A (r • h))) ∂P := by
  have hloss : Measurable (fun z => quadraticLoss W (J h) (readout z)) :=
    (measurable_quadraticLoss W (J h)).comp hr
  have hideal : (∫⁻ z, quadraticLoss W (J h) (readout z)
      ∂K.kernel (A (r • h))) ≤ c * ambientScoreSliceRisk K A J W := by
    calc
      _ ≤ ∫⁻ z, c * quadraticLoss W (J (r • h)) z ∂K.kernel (A (r • h)) :=
        lintegral_mono hcontract
      _ = c * ∫⁻ z, quadraticLoss W (J (r • h)) z ∂K.kernel (A (r • h)) :=
        lintegral_const_mul _ (measurable_quadraticLoss _ _)
      _ ≤ _ := mul_le_mul_right (le_iSup (fun h =>
        ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h)) (r • h)) c
  unfold mechanismRisk
  simp_rw [ProfileKernel.mechanism_apply]
  apply lintegral_mono
  intro S
  exact (K.loss_lintegral_le_of_profile (q S) (A (r • h)) _ hloss B hbound).trans
    (add_le_add (mul_le_mul_right hideal _) le_rfl)

/-! Identifiable-quotient reduction for the original ambient experiment. -/


/-- A surjective parameter change preserves the risk of the same ambient kernel. -/
theorem ambientScoreSliceRisk_surjective_reparam
    {κ : ℝ} {V Θ Ξ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V]
    (K : ProfileKernel κ V (E d)) (A : Ξ → V) (J : Ξ → E d)
    (W : E d →L[ℝ] E d) (f : Θ → Ξ) (hf : Function.Surjective f) :
    ambientScoreSliceRisk K (A ∘ f) (J ∘ f) W = ambientScoreSliceRisk K A J W := by
  exact hf.iSup_comp (fun h => ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h))

/-- The competing kernels still have the full original ambient input space. -/
theorem ambientProfileConstant_surjective_reparam
    (κ : ℝ) {V Θ Ξ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V]
    (A : Ξ → V) (J : Ξ → E d) (W : E d →L[ℝ] E d)
    (f : Θ → Ξ) (hf : Function.Surjective f) :
    ambientProfileConstant κ (A ∘ f) (J ∘ f) W = ambientProfileConstant κ A J W := by
  unfold ambientProfileConstant
  simp_rw [ambientScoreSliceRisk_surjective_reparam _ A J W f hf]

/-- Any parameter window maps exactly, including windows with invisible fibers. -/
theorem ambientWindowProfileConstant_image_reparam
    (κ : ℝ) {V Θ Ξ : Type*} {d : ℕ}
    [MeasurableSpace V] [PseudoMetricSpace V]
    (A : Ξ → V) (J : Ξ → E d) (W : E d →L[ℝ] E d)
    (f : Θ → Ξ) (H : Set Θ) :
    ambientWindowProfileConstant κ (A ∘ f) (J ∘ f) W H =
      ambientWindowProfileConstant κ A J W (f '' H) := by
  simp only [ambientWindowProfileConstant, iSup_image, Function.comp_apply]

section Identifiable
variable {H V : Type*} [AddCommGroup H] [Module ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- The quotient target realized on the score range with its original ambient norm.
The algebraic identification is `H / ker A ≃ range A`; no Euclidean quotient
norm is substituted for the privacy seminorm. -/
def ambientIdentifiableTarget (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d)
    (hker : LinearMap.ker A ≤ LinearMap.ker J) : A.range →ₗ[ℝ] E d :=
  ((LinearMap.ker A).liftQ J hker).comp A.quotKerEquivRange.symm.toLinearMap

@[simp] theorem ambientIdentifiableTarget_apply_rangeRestrict
    (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d)
    (hker : LinearMap.ker A ≤ LinearMap.ker J) (h : H) :
    ambientIdentifiableTarget A J hker (A.rangeRestrict h) = J h := by
  change (A.ker.liftQ J hker) (A.quotKerEquivRange.symm ⟨A h, _⟩) = J h
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- The precise algebraic condition for the target to descend. -/
theorem ambientIdentifiableTarget_exists_iff
    (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d) :
    (∃ T : A.range →ₗ[ℝ] E d, ∀ h, T (A.rangeRestrict h) = J h) ↔
      LinearMap.ker A ≤ LinearMap.ker J := by
  constructor
  · rintro ⟨T, hT⟩ h hh
    rw [LinearMap.mem_ker] at hh ⊢
    rw [← hT h]
    have hz : A.rangeRestrict h = 0 := Subtype.ext hh
    rw [hz, map_zero]
  · intro hker
    exact ⟨ambientIdentifiableTarget A J hker,
      ambientIdentifiableTarget_apply_rangeRestrict A J hker⟩

/-- The range realization identifies precisely the invisible parameter fibers. -/
theorem ambientIdentifiableRange_eq_iff (A : H →ₗ[ℝ] V) (h k : H) :
    A.rangeRestrict h = A.rangeRestrict k ↔ h-k ∈ LinearMap.ker A := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact Subtype.ext_iff

/-- The range target is exactly the usual target on the algebraic quotient. -/
theorem ambientIdentifiableTarget_apply_quotient
    (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d)
    (hker : LinearMap.ker A ≤ LinearMap.ker J) (q : H ⧸ LinearMap.ker A) :
    ambientIdentifiableTarget A J hker (A.quotKerEquivRange q) =
      (LinearMap.ker A).liftQ J hker q := by
  simp [ambientIdentifiableTarget]

/-- The induced norm is exactly the original score seminorm. -/
theorem ambientIdentifiableRange_norm (A : H →ₗ[ℝ] V) (h : H) :
    ‖A.rangeRestrict h‖ = ‖A h‖ := rfl

/-- Parameter distances retain the privacy seminorm without an equivalence factor. -/
theorem ambientIdentifiableRange_dist (A : H →ₗ[ℝ] V) (h k : H) :
    dist (A.rangeRestrict h) (A.rangeRestrict k) = ‖A (h-k)‖ := by
  simp only [dist_eq_norm, map_sub]
  rfl

/-- Every original seminorm ball maps onto the whole identifiable norm ball. -/
theorem ambientIdentifiableRange_image_ball (A : H →ₗ[ℝ] V) (R : ℝ) :
    A.rangeRestrict '' {h | ‖A h‖ ≤ R} = {x : A.range | ‖x‖ ≤ R} := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact hh
  · intro hx
    obtain ⟨h, rfl⟩ := A.surjective_rangeRestrict x
    exact ⟨h, hx, rfl⟩

variable [MeasurableSpace V]

/-- Each unchanged ambient kernel has the same full extended risk after quotienting. -/
theorem ambientScoreSliceRisk_identifiable
    {κ : ℝ} (K : ProfileKernel κ V (E d))
    (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d)
    (hker : LinearMap.ker A ≤ LinearMap.ker J) (W : E d →L[ℝ] E d) :
    ambientScoreSliceRisk K A J W =
      ambientScoreSliceRisk K A.range.subtype (ambientIdentifiableTarget A J hker) W := by
  have h := ambientScoreSliceRisk_surjective_reparam K A.range.subtype
    (ambientIdentifiableTarget A J hker) W A.rangeRestrict A.surjective_rangeRestrict
  simpa only [Function.comp_def, ambientIdentifiableTarget_apply_rangeRestrict,
    LinearMap.rangeRestrict, LinearMap.codRestrict_apply, Submodule.subtype_apply] using h

/-- `ass:local-identifiability`, following paragraph: the full ambient constant
is invariant under the identifiable-quotient reduction. -/
theorem ambientProfileConstant_identifiable
    (κ : ℝ) (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d)
    (hker : LinearMap.ker A ≤ LinearMap.ker J) (W : E d →L[ℝ] E d) :
    ambientProfileConstant κ A J W =
      ambientProfileConstant κ A.range.subtype (ambientIdentifiableTarget A J hker) W := by
  unfold ambientProfileConstant
  simp_rw [ambientScoreSliceRisk_identifiable _ A J hker W]

/-- The original seminorm window and the quotient norm window have equal values. -/
theorem ambientWindowProfileConstant_identifiable_ball
    (κ : ℝ) (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d)
    (hker : LinearMap.ker A ≤ LinearMap.ker J) (W : E d →L[ℝ] E d) (R : ℝ) :
    ambientWindowProfileConstant κ A J W {h | ‖A h‖ ≤ R} =
      ambientWindowProfileConstant κ A.range.subtype (ambientIdentifiableTarget A J hker) W
        {x : A.range | ‖x‖ ≤ R} := by
  have h := ambientWindowProfileConstant_image_reparam κ A.range.subtype
    (ambientIdentifiableTarget A J hker) W A.rangeRestrict {h | ‖A h‖ ≤ R}
  simpa only [ambientIdentifiableRange_image_ball, Function.comp_def,
    ambientIdentifiableTarget_apply_rangeRestrict, LinearMap.rangeRestrict, LinearMap.codRestrict_apply,
    Submodule.subtype_apply] using h

end Identifiable

/-- The quotient argument constructs one actual full-input finite-risk kernel,
with a linear extension of the original possibly noninjective score slice. -/
theorem exists_ambientProfileKernel_finite_risk_of_ker_le
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : ℕ}
    (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d)
    (hker : LinearMap.ker A ≤ LinearMap.ker J)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (T : V →L[ℝ] E d) (N : FiniteDimensionalCenteredNoise d)
      (K : ProfileKernel κ V (E d)),
      (∀ h, T (A h) = J h) ∧
      (∀ x, K.kernel x = N.translatedLaw (T x)) ∧
      ambientScoreSliceRisk K A J W = ENNReal.ofReal (N.weightedSecondMoment W) := by
  obtain ⟨T, N, K, hT, hLaw, hRisk⟩ := exists_ambientProfileKernel_finite_risk
    A.range.subtype (ambientIdentifiableTarget A J hker) Subtype.val_injective W hW hκ
  refine ⟨T, N, K, ?_, hLaw, ?_⟩
  · intro h
    simpa only [Submodule.subtype_apply, LinearMap.rangeRestrict,
      LinearMap.codRestrict_apply, ambientIdentifiableTarget_apply_rangeRestrict] using
      hT (A.rangeRestrict h)
  · rw [ambientScoreSliceRisk_identifiable K A J hker W]
    exact hRisk

/-- Finiteness needs identifiability of the target, not injectivity of the score map. -/
theorem ambientProfileConstant_ne_top_of_ker_le
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : ℕ}
    (A : H →ₗ[ℝ] V) (J : H →ₗ[ℝ] E d)
    (hker : LinearMap.ker A ≤ LinearMap.ker J)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) : ambientProfileConstant κ A J W ≠ ∞ := by
  rw [ambientProfileConstant_identifiable κ A J hker W]
  exact ambientProfileConstant_ne_top_of_injective A.range.subtype
    (ambientIdentifiableTarget A J hker) Subtype.val_injective W hW hκ

end FormalDP
