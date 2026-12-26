import FormalDP.Probability.Kernels
import FormalDP.LinearAlgebra.Operators
import FormalDP.Probability.IID
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Quadratic risk for randomized estimators

An arbitrary nonnegative loss defines extended risk under any sample law.
The quadratic specialization covers singular weights, iid sampling, measurable
readouts, binary testing and scalar interval projection.
-/

section

/-! Nonnegative extended risks and loss-preserving conversion to estimator kernels.
These equalities do not assume finite loss or a particular sampling law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP
variable {X Z W : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace W]
  {n p : ℕ}

/-- The sample law can later be instantiated by an iid product experiment. -/
def mechanismRisk (M : Mechanism X Z n) (P : Measure (Dataset X n)) (loss : Z → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ S, ∫⁻ z, loss z ∂M.kernel S ∂P

/-- Scaling a measurable loss scales its extended risk, including infinite risk. -/
theorem mechanismRisk_const_mul (M : Mechanism X Z n) (P : Measure (Dataset X n))
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) (c : ℝ≥0∞) :
    mechanismRisk M P (fun z => c * loss z) = c * mechanismRisk M P loss := by
  unfold mechanismRisk
  simp_rw [lintegral_const_mul c hloss]
  exact lintegral_const_mul c hloss.lintegral_kernel

/-- Postprocessing transfers the loss back to the original output, without integrability assumptions. -/
theorem mechanismRisk_postprocess (M : Mechanism X Z n) (f : Z → W) (hf : Measurable f)
    (P : Measure (Dataset X n)) (loss : W → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (M.postprocess f hf) P loss = mechanismRisk M P (loss ∘ f) := by
  unfold mechanismRisk Mechanism.postprocess
  apply lintegral_congr
  intro S
  exact Kernel.lintegral_map M.kernel hf S hloss

theorem mechanismRisk_deterministic (f : Dataset X n → Z) (hf : Measurable f)
    (P : Measure (Dataset X n)) (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (Mechanism.deterministic f hf) P loss = ∫⁻ S, loss (f S) ∂P := by
  unfold mechanismRisk
  apply lintegral_congr
  intro S
  rw [Mechanism.deterministic_apply, lintegral_dirac' _ hloss]

/-- Any mechanism followed by a measurable estimator has an estimator-kernel representation
with identical laws and risks for every sample distribution and measurable nonnegative loss. -/
theorem exists_estimatorKernel_representation (M : Mechanism X Z n) (a : Z → E p)
    (ha : Measurable a) :
    ∃ K : EstimatorKernel X n p,
      (∀ S, K.kernel S = (M.kernel S).map a) ∧
      ∀ (P : Measure (Dataset X n)) (loss : E p → ℝ≥0∞), Measurable loss →
        mechanismRisk K P loss = mechanismRisk M P (loss ∘ a) := by
  exact ⟨M.postprocess a ha, M.postprocess_apply a ha,
    fun P loss hloss => mechanismRisk_postprocess M a ha P loss hloss⟩

/-- Conversely, an estimator kernel is itself a mechanism with the identity estimator. -/
theorem estimatorKernel_identity_risk (K : EstimatorKernel X n p)
    (P : Measure (Dataset X n)) (loss : E p → ℝ≥0∞) :
    mechanismRisk (K.postprocess id measurable_id) P loss = mechanismRisk K P loss := by
  unfold mechanismRisk
  rw [Mechanism.postprocess_id]

theorem measurable_conditionalRisk (M : Mechanism X Z n) (loss : Z → ℝ≥0∞)
    (hloss : Measurable loss) : Measurable (fun S => ∫⁻ z, loss z ∂M.kernel S) :=
  hloss.lintegral_kernel

/-- Randomized output processing transfers loss to its conditional expectation. -/
theorem mechanismRisk_postprocessKernel (M : Mechanism X Z n)
    (K : Kernel Z W) [IsMarkovKernel K] (P : Measure (Dataset X n))
    (loss : W → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (M.postprocessKernel K) P loss =
      mechanismRisk M P (fun z => ∫⁻ w, loss w ∂K z) := by
  unfold mechanismRisk Mechanism.postprocessKernel
  apply lintegral_congr
  intro S
  exact Kernel.lintegral_comp K M.kernel S hloss

/-- Bounded nonnegative loss yields a finite risk, for every randomized mechanism
and every probability sampling law. -/
theorem mechanismRisk_le_bound {n : ℕ} (K : Mechanism X Z n)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (loss : Z → ℝ≥0∞) (B : ℝ≥0) (hB : ∀ z, loss z ≤ B) :
    mechanismRisk K P loss ≤ B := by
  unfold mechanismRisk
  calc
    _ ≤ ∫⁻ _ : Dataset X n, (B : ℝ≥0∞) ∂P := by
      apply lintegral_mono
      intro S
      calc
        _ ≤ ∫⁻ _ : Z, (B : ℝ≥0∞) ∂K.kernel S := lintegral_mono hB
        _ = _ := by simp
    _ = _ := by simp
end FormalDP
end

end

section

/-! Weighted quadratic loss used in `thm:private-minimax` and `thm:local-minimax`.
Risks remain extended nonnegative integrals; no finite second moment is assumed. -/
noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace Matrix
namespace FormalDP
variable {p n : ℕ} {X : Type*} [MeasurableSpace X]

/-- On PSD weights this is exactly the manuscript's squared weighted seminorm. -/
def quadraticLoss (W : E p →L[ℝ] E p) (θ z : E p) : ℝ≥0∞ :=
  ENNReal.ofReal ⟪z - θ, W (z - θ)⟫

theorem continuous_quadraticLoss (W : E p →L[ℝ] E p) (θ : E p) :
    Continuous (quadraticLoss W θ) := by
  unfold quadraticLoss
  apply ENNReal.continuous_ofReal.comp
  fun_prop

theorem measurable_quadraticLoss (W : E p →L[ℝ] E p) (θ : E p) :
    Measurable (quadraticLoss W θ) := (continuous_quadraticLoss W θ).measurable

theorem quadraticLoss_toReal (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (θ z : E p) : (quadraticLoss W θ z).toReal = ⟪z - θ, W (z - θ)⟫ :=
  ENNReal.toReal_ofReal (hW.2 _)

theorem quadraticLoss_matrix (W : E p →L[ℝ] E p) (θ z : E p) :
    quadraticLoss W θ z = ENNReal.ofReal
      (star (WithLp.ofLp (z - θ)) ⬝ᵥ ((operatorMatrix p W) *ᵥ WithLp.ofLp (z - θ))) := by
  rw [operatorMatrix_quadratic]
  rfl

theorem quadraticLoss_eq_zero_iff (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (θ z : E p) : quadraticLoss W θ z = 0 ↔ W (z - θ) = 0 := by
  rw [quadraticLoss, ENNReal.ofReal_eq_zero]
  rw [← positiveSemidefinite_quadratic_zero_iff hW (z - θ)]
  exact ⟨fun h => le_antisymm h (hW.2 _), fun h => le_of_eq h⟩

theorem quadraticLoss_mono {W V : E p →L[ℝ] E p} (hWV : LoewnerLE W V)
    (θ z : E p) : quadraticLoss W θ z ≤ quadraticLoss V θ z := by
  apply ENNReal.ofReal_le_ofReal
  have h := hWV.2 (z - θ)
  simp only [sub_apply, inner_sub_right] at h
  linarith

/-- Unnormalized quadratic risk under an arbitrary sample law. -/
def quadraticRisk (K : EstimatorKernel X n p) (P : Measure (Dataset X n))
    (W : E p →L[ℝ] E p) (θ : E p) : ℝ≥0∞ :=
  mechanismRisk K P (quadraticLoss W θ)

theorem quadraticRisk_mono (K : EstimatorKernel X n p) (P : Measure (Dataset X n))
    {W V : E p →L[ℝ] E p} (hWV : LoewnerLE W V) (θ : E p) :
    quadraticRisk K P W θ ≤ quadraticRisk K P V θ := by
  apply lintegral_mono
  intro S
  exact lintegral_mono (quadraticLoss_mono hWV θ)

theorem quadraticRisk_zero_weight (K : EstimatorKernel X n p)
    (P : Measure (Dataset X n)) (θ : E p) : quadraticRisk K P 0 θ = 0 := by
  simp [quadraticRisk, mechanismRisk, quadraticLoss]

theorem quadraticRisk_deterministic (f : Dataset X n → E p) (hf : Measurable f)
    (P : Measure (Dataset X n)) (W : E p →L[ℝ] E p) (θ : E p) :
    quadraticRisk (Mechanism.deterministic f hf) P W θ =
      ∫⁻ S, quadraticLoss W θ (f S) ∂P :=
  mechanismRisk_deterministic f hf P _ (measurable_quadraticLoss W θ)

theorem quadraticRisk_postprocess {Z : Type*} [MeasurableSpace Z]
    (M : Mechanism X Z n) (a : Z → E p) (ha : Measurable a)
    (P : Measure (Dataset X n)) (W : E p →L[ℝ] E p) (θ : E p) :
    quadraticRisk (M.postprocess a ha) P W θ =
      mechanismRisk M P (fun z => quadraticLoss W θ (a z)) :=
  mechanismRisk_postprocess M a ha P _ (measurable_quadraticLoss W θ)
/-- Zero weighted risk permits errors exactly in the null space of a singular weight. -/
theorem quadraticRisk_eq_zero_iff (K : EstimatorKernel X n p)
    (P : Measure (Dataset X n)) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) (θ : E p) :
    quadraticRisk K P W θ = 0 ↔
      ∀ᵐ S ∂P, ∀ᵐ z ∂K.kernel S, W (z - θ) = 0 := by
  unfold quadraticRisk mechanismRisk
  rw [lintegral_eq_zero_iff (measurable_conditionalRisk K _ (measurable_quadraticLoss W θ))]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro S
  change (∫⁻ z, quadraticLoss W θ z ∂K.kernel S) = 0 ↔ _
  rw [lintegral_eq_zero_iff (measurable_quadraticLoss W θ)]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro z
  exact quadraticLoss_eq_zero_iff W hW θ z

/-- Addition of PSD loss weights commutes with risk, including infinite risks. -/
theorem quadraticRisk_add (K : EstimatorKernel X n p)
    (P : Measure (Dataset X n)) (W V : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) (hV : PositiveSemidefinite V) (θ : E p) :
    quadraticRisk K P (W + V) θ = quadraticRisk K P W θ + quadraticRisk K P V θ := by
  have hl : quadraticLoss (W + V) θ = fun z => quadraticLoss W θ z + quadraticLoss V θ z := by
    funext z
    simpa only [quadraticLoss, add_apply, inner_add_right] using
      ENNReal.ofReal_add (hW.2 (z - θ)) (hV.2 (z - θ))
  unfold quadraticRisk mechanismRisk
  rw [hl]
  simp_rw [lintegral_add_left (measurable_quadraticLoss W θ)]
  exact lintegral_add_left (measurable_conditionalRisk K _ (measurable_quadraticLoss W θ)) _
end FormalDP
end

end

section

/-! The iid experiment and the marginal output expectation in the risk appearing
in `thm:private-minimax` and `thm:local-minimax`. Privacy classes and asymptotic
minimax quantifiers are not asserted by this probability interface. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {n p : ℕ}

/-- Marginal output law after drawing the iid dataset and applying a fixed mechanism. -/
def iidOutputLaw (M : Mechanism X Z n) (P : Measure X) : Measure Z :=
  M.kernel ∘ₘ iidLaw P n

theorem Mechanism.castSize_iidOutputLaw {m n : ℕ} (Q : Mechanism X Z m) (h : m = n)
    (P : Measure X) : iidOutputLaw (Q.castSize h) P = iidOutputLaw Q P := by
  subst n
  rfl

/-- Exact sample-size transport also preserves arbitrary extended iid risk. -/
theorem Mechanism.castSize_iidRisk {m n : ℕ} (Q : Mechanism X Z m) (h : m = n)
    (P : Measure X) (loss : Z → ℝ≥0∞) :
    mechanismRisk (Q.castSize h) (iidLaw P n) loss = mechanismRisk Q (iidLaw P m) loss := by
  subst n
  rfl

instance iidOutputLaw_isProbability (M : Mechanism X Z n) (P : Measure X)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (iidOutputLaw M P) := by
  unfold iidOutputLaw
  infer_instance

theorem iidOutputLaw_event (M : Mechanism X Z n) (P : Measure X)
    (A : Set Z) (hA : MeasurableSet A) :
    iidOutputLaw M P A = ∫⁻ S, M.kernel S A ∂iidLaw P n :=
  Measure.bind_apply hA M.kernel.aemeasurable

/-- The nested definition of risk equals expectation under the marginal output law. -/
theorem mechanismRisk_iidOutputLaw (M : Mechanism X Z n) (P : Measure X)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk M (iidLaw P n) loss = ∫⁻ z, loss z ∂iidOutputLaw M P :=
  (Measure.lintegral_bind M.kernel.aemeasurable hloss.aemeasurable).symm

/-- Parameter-indexed risk; the estimator kernel is fixed independently of the true parameter.
No joint measurability or regularity in the parameter is imposed at this stage. -/
def iidQuadraticRisk {Θ : Type*} (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) (θ : Θ) : ℝ≥0∞ :=
  quadraticRisk K (iidLaw (P θ) n) W (target θ)

theorem iidQuadraticRisk_output {Θ : Type*} (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) (θ : Θ) :
    iidQuadraticRisk P target K W θ =
      ∫⁻ z, quadraticLoss W (target θ) z ∂iidOutputLaw K (P θ) :=
  mechanismRisk_iidOutputLaw K (P θ) _ (measurable_quadraticLoss W (target θ))

theorem iidQuadraticRisk_zero_sample {Θ : Type*} (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X 0 p) (W : E p →L[ℝ] E p) (θ : Θ) :
    iidQuadraticRisk P target K W θ =
      ∫⁻ z, quadraticLoss W (target θ) z ∂K.kernel (fun i => Fin.elim0 i) := by
  unfold iidQuadraticRisk quadraticRisk mechanismRisk
  rw [iidLaw_zero]
  exact lintegral_dirac' _ (measurable_conditionalRisk K _ (measurable_quadraticLoss W _))

/-- The zero-risk criterion is valid without finite-risk assumptions or invertible weights. -/
theorem iidQuadraticRisk_eq_zero_iff {Θ : Type*} (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) (θ : Θ) :
    iidQuadraticRisk P target K W θ = 0 ↔
      ∀ᵐ z ∂iidOutputLaw K (P θ), W (z - target θ) = 0 := by
  rw [iidQuadraticRisk_output, lintegral_eq_zero_iff (measurable_quadraticLoss W _)]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall (fun z => quadraticLoss_eq_zero_iff W hW _ z)

/-- Computing risk on any probability-space realization of the iid observations gives
exactly the canonical dataset risk. Only almost-everywhere measurability is needed. -/
theorem mechanismRisk_iid_realization {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (P : Measure X) (V : Fin n → Ω → X)
    (hV : ∀ i, AEMeasurable (V i) Q) (hind : iIndepFun V Q)
    (hlaw : ∀ i, Q.map (V i) = P) (M : Mechanism X Z n)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk M (iidLaw P n) loss =
      ∫⁻ ω, ∫⁻ z, loss z ∂M.kernel (fun i => V i ω) ∂Q := by
  unfold mechanismRisk
  rw [← iidLaw_of_independent Q P V hV hind hlaw]
  exact lintegral_map' (measurable_conditionalRisk M loss hloss).aemeasurable
    (AEMeasurable.of_eval hV)

/-- Actual iid output expectations commute with a measurable readout. -/
theorem iidOutputLaw_postprocess_lintegral {n : ℕ} (M : Mechanism X Y n)
    (P : Measure X) (F : Y → Z) (hF : Measurable F)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    (∫⁻ z, loss z ∂iidOutputLaw (M.postprocess F hF) P) =
      ∫⁻ y, loss (F y) ∂iidOutputLaw M P := by
  rw [iidOutputLaw, Mechanism.postprocess, ← Measure.map_comp _ _ hF,
    lintegral_map hloss hF]
  rfl

/-- A readout with uniformly bounded loss has bounded actual iid risk. -/
theorem iidOutputLaw_postprocess_risk_le {n : ℕ} (M : Mechanism X Y n)
    (P : Measure X) [IsProbabilityMeasure P] (F : Y → Z) (hF : Measurable F)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) (B : ℝ≥0∞)
    (hB : ∀ y, loss (F y) ≤ B) :
    (∫⁻ z, loss z ∂iidOutputLaw (M.postprocess F hF) P) ≤ B := by
  rw [iidOutputLaw_postprocess_lintegral M P F hF loss hloss]
  calc
    _ ≤ ∫⁻ _, B ∂iidOutputLaw M P := lintegral_mono hB
    _ = B := by simp
end FormalDP
end

end

section

/-! Normalized probability laws of actual estimator outputs. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {p n : ℕ}

/-- The actual iid estimator output, centered at the true parameter and scaled
by the reciprocal square root of the stated variance scale. -/
def normalizedEstimatorLaw (K : EstimatorKernel X n p) (P : Measure X)
    [IsProbabilityMeasure P] (θ : E p) (s : ℝ) : ProbabilityMeasure (E p) :=
  ⟨(iidOutputLaw K P).map (fun z => (Real.sqrt s)⁻¹ • (z - θ)),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩
end FormalDP
end

end

/-! ## Quadratic separation and binary testing -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}
theorem quadratic_separation_le (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (a b z : E p) :
    ⟪a - b, W (a - b)⟫ ≤ 2 * (⟪z - a, W (z - a)⟫ + ⟪z - b, W (z - b)⟫) := by
  have h := hW.2 ((z - a) + (z - b))
  have he : a - b = (z - b) - (z - a) := by abel
  rw [he]
  simp only [map_add, inner_add_left, inner_add_right] at h
  simp only [map_sub, inner_sub_left, inner_sub_right] at h ⊢
  linarith

theorem quadraticRisk_pair_lower_of_testing (P Q : Measure (E p))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (a b : E p)
    (c : ℝ≥0∞) (hc : ∀ s, MeasurableSet s → c ≤ Q s + P sᶜ) :
    ENNReal.ofReal (⟪a - b, W (a - b)⟫ / 4) * c ≤
      (∫⁻ z, quadraticLoss W a z ∂P) + ∫⁻ z, quadraticLoss W b z ∂Q := by
  let qa : E p → ℝ := fun z => ⟪z - a, W (z - a)⟫
  let qb : E p → ℝ := fun z => ⟪z - b, W (z - b)⟫
  let s := {z | qa z ≤ qb z}
  have hqa : Continuous qa := by dsimp [qa]; fun_prop
  have hqb : Continuous qb := by dsimp [qb]; fun_prop
  have hs : MeasurableSet s := measurableSet_le hqa.measurable hqb.measurable
  let d := ENNReal.ofReal (⟪a - b, W (a - b)⟫ / 4)
  have ha : ∀ z ∈ sᶜ, d ≤ quadraticLoss W a z := by
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    have hh := quadratic_separation_le W hW a b z
    have hz' : qb z < qa z := lt_of_not_ge hz
    dsimp [qa, qb] at hz'
    linarith
  have hb : ∀ z ∈ s, d ≤ quadraticLoss W b z := by
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    have hh := quadratic_separation_le W hW a b z
    change qa z ≤ qb z at hz
    dsimp [qa, qb] at hz
    linarith
  have ha' : d * P sᶜ ≤ ∫⁻ z, quadraticLoss W a z ∂P :=
    (mul_le_mul_right (measure_mono (show sᶜ ⊆ {z | d ≤ quadraticLoss W a z} from fun z hz => ha z hz)) d).trans
      (mul_meas_ge_le_lintegral (measurable_quadraticLoss W a) d)
  have hb' : d * Q s ≤ ∫⁻ z, quadraticLoss W b z ∂Q :=
    (mul_le_mul_right (measure_mono (show s ⊆ {z | d ≤ quadraticLoss W b z} from fun z hz => hb z hz)) d).trans
      (mul_meas_ge_le_lintegral (measurable_quadraticLoss W b) d)
  have hh := mul_le_mul_right (hc s hs) d
  rw [mul_add, add_comm] at hh
  exact hh.trans (add_le_add ha' hb')
end FormalDP

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP

/-- The canonical scalar-to-`E 1` embedding used when a scalar release is
compared with the Euclidean quadratic minimax functional. -/
noncomputable def scalarE1 (x : ℝ) : E 1 :=
  x • EuclideanSpace.basisFun (Fin 1) ℝ 0

theorem scalarE1_measurable : Measurable scalarE1 := by
  unfold scalarE1
  fun_prop

theorem quadraticLoss_scalarE1 (θ z : ℝ) :
    quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 θ) (scalarE1 z) =
      ENNReal.ofReal ((z - θ) ^ 2) := by
  unfold quadraticLoss scalarE1
  rw [← sub_smul]
  simp [EuclideanSpace.basisFun_apply, norm_smul]

/-! ## Interval projection for scalar releases

The scalar mean estimator in the paper is projected onto a known parameter
interval.  We keep the release in `E 1`, so this projection can be used
directly as a measurable mechanism postprocessing. -/

/-- Coordinatewise clipping of an `E 1` release to a scalar interval. -/
noncomputable def scalarIntervalProjection (l r : ℝ) (_hlr : l ≤ r) (z : E 1) : E 1 :=
  scalarE1 (max l (min r (z 0)))

theorem scalarIntervalProjection_measurable (l r : ℝ) (hlr : l ≤ r) :
    Measurable (scalarIntervalProjection l r hlr) := by
  unfold scalarIntervalProjection
  apply scalarE1_measurable.comp
  exact measurable_const.max
    (measurable_const.min
      (@PiLp.continuous_apply 2 (Fin 1) (fun _ => ℝ) _ 0).measurable)

theorem scalarIntervalProjection_coord_mem_Icc (l r : ℝ) (hlr : l ≤ r) (z : E 1) :
    (scalarIntervalProjection l r hlr z) 0 ∈ Set.Icc l r := by
  have hcoord : (scalarIntervalProjection l r hlr z) 0 =
      max l (min r (z 0)) := by
    simp [scalarIntervalProjection, scalarE1, EuclideanSpace.basisFun_apply]
  rw [hcoord]
  exact ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩

theorem scalarIntervalProjection_mem_image_Icc (l r : ℝ) (hlr : l ≤ r) (z : E 1) :
    scalarIntervalProjection l r hlr z ∈ scalarE1 '' Set.Icc l r := by
  refine ⟨max l (min r (z 0)), ?_, rfl⟩
  exact ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩

theorem scalarIntervalProjection_eq_self (l r : ℝ) (hlr : l ≤ r)
    {x : ℝ} (hx : x ∈ Set.Icc l r) :
    scalarIntervalProjection l r hlr (scalarE1 x) = scalarE1 x := by
  simp [scalarIntervalProjection, scalarE1, EuclideanSpace.basisFun_apply,
    max_eq_right hx.1, min_eq_right hx.2]

private theorem scalarE1_norm (x : ℝ) : ‖scalarE1 x‖ = |x| := by
  unfold scalarE1
  rw [norm_smul]
  have hunit : ‖EuclideanSpace.basisFun (Fin 1) ℝ 0‖ = 1 := by
    exact (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
  rw [hunit, Real.norm_eq_abs, mul_one]

private theorem scalarIntervalProjection_abs_sub_le (l r θ x : ℝ)
    (hθ : θ ∈ Set.Icc l r) :
    |max l (min r x) - θ| ≤ |x - θ| := by
  have hmin : |min r x - min r θ| ≤ |x - θ| := by
    have h := abs_min_sub_min_le_max r x r θ
    simpa [min_eq_right hθ.2] using h
  have hmax : |max l (min r x) - max l (min r θ)| ≤
      |min r x - min r θ| := by
    have h := abs_max_sub_max_le_max l (min r x) l (min r θ)
    simpa [max_eq_right hθ.1] using h
  simpa [max_eq_right hθ.1, min_eq_right hθ.2] using hmax.trans hmin

theorem scalarIntervalProjection_norm_sq_le (l r : ℝ) (hlr : l ≤ r)
    {θ : ℝ} (hθ : θ ∈ Set.Icc l r) (z : E 1) :
    ‖scalarIntervalProjection l r hlr z - scalarE1 θ‖ ^ 2 ≤
      ‖z - scalarE1 θ‖ ^ 2 := by
  have hz : scalarE1 (z 0) = z := by
    ext i
    fin_cases i
    simp [scalarE1, EuclideanSpace.basisFun_apply]
  have hnorm (a b : ℝ) : ‖scalarE1 a - scalarE1 b‖ = |a - b| := by
    rw [show scalarE1 a - scalarE1 b = scalarE1 (a - b) by
      unfold scalarE1
      rw [← sub_smul]]
    exact scalarE1_norm (a - b)
  have hproj : scalarIntervalProjection l r hlr z - scalarE1 θ =
      scalarE1 (max l (min r (z 0))) - scalarE1 θ := by
    rfl
  have horig : z - scalarE1 θ = scalarE1 (z 0) - scalarE1 θ := by
    rw [hz]
  rw [hproj, horig, hnorm, hnorm]
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2
    (scalarIntervalProjection_abs_sub_le l r θ (z 0) hθ)

theorem scalarIntervalProjection_quadraticLoss_le (l r : ℝ) (hlr : l ≤ r)
    {θ : ℝ} (hθ : θ ∈ Set.Icc l r) (z : E 1) :
    ENNReal.ofReal (‖scalarIntervalProjection l r hlr z - scalarE1 θ‖ ^ 2) ≤
      ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 2) :=
  ENNReal.ofReal_le_ofReal (scalarIntervalProjection_norm_sq_le l r hlr hθ z)

theorem mechanismRisk_scalarIntervalProjection_le
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : Mechanism X (E 1) n) (P : Measure (Dataset X n))
    (l r θ : ℝ) (hlr : l ≤ r) (hθ : θ ∈ Set.Icc l r) :
    mechanismRisk
        (M.postprocess (scalarIntervalProjection l r hlr)
          (scalarIntervalProjection_measurable l r hlr)) P
        (fun z => ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 2)) ≤
      mechanismRisk M P (fun z => ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 2)) := by
  have hloss : Measurable (fun z : E 1 =>
      ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 2)) := by
    fun_prop
  rw [mechanismRisk_postprocess M (scalarIntervalProjection l r hlr)
    (scalarIntervalProjection_measurable l r hlr) P _ hloss]
  unfold mechanismRisk
  apply lintegral_mono
  intro S
  apply lintegral_mono
  intro z
  exact scalarIntervalProjection_quadraticLoss_le l r hlr hθ z

end FormalDP
end
