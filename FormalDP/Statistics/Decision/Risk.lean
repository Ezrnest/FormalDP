import FormalDP.Probability.Kernels
import FormalDP.LinearAlgebra.Operators
import FormalDP.Probability.IID
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import FormalDP.Statistics.DQM.Comparison.Central
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Statistics / Decision / Risk

Extended nonnegative risks specialize to weighted quadratic loss for randomized estimators.
-/

section

/-! Nonnegative extended risks and loss-preserving conversion to estimator kernels.
These equalities do not assume finite loss or a particular sampling law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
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
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n p : ℕ}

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
    (aemeasurable_pi_lambda hV)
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

section

/-! Nonnegative risk bounds by a good localization event and a bounded loss
on its complement. All integrals remain extended nonnegative integrals. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FormalDP
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]

/-- Uniform good-event risk plus a global bound controls the full expectation.
This also permits infinite constants and does not assume integrability. -/
theorem lintegral_le_good_add_bad (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → ℝ≥0∞) {A : Set Ω} (hA : MeasurableSet A) (C B : ℝ≥0∞)
    (hgood : ∀ t ∈ A, f t ≤ C) (hbound : ∀ t, f t ≤ B) :
    (∫⁻ t, f t ∂ν) ≤ C + B * ν Aᶜ := by
  classical
  calc
    _ ≤ ∫⁻ t, C + Aᶜ.indicator (fun _ => B) t ∂ν := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ A
      · simpa [ht] using hgood t ht
      · exact (hbound t).trans (by simp [ht])
    _ = C + B * ν Aᶜ := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_indicator hA.compl, setLIntegral_const]
      simp

/-- A quadratic loss restricted to a distance tail is bounded by the fourth
moment, without any integrability or probability-measure assumption. -/
theorem lintegral_quadratic_tail_le_fourthMoment
    {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (d : T → ℝ) (hd : Measurable d) {r A B : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫⁻ t in {t | r < d t}, ENNReal.ofReal (A * d t ^ 2 + B) ∂μ) ≤
      ENNReal.ofReal (A / r ^ 2 + B / r ^ 4) * ∫⁻ t, ENNReal.ofReal (d t ^ 4) ∂μ := by
  have hset : MeasurableSet {t | r < d t} := measurableSet_lt measurable_const hd
  have hC : 0 ≤ A / r ^ 2 + B / r ^ 4 := by positivity
  have hpoint (t : T) (ht : r < d t) :
      A * d t ^ 2 + B ≤ (A / r ^ 2 + B / r ^ 4) * d t ^ 4 := by
    have h2 : r ^ 2 ≤ d t ^ 2 := pow_le_pow_left₀ hr.le ht.le 2
    have h4 : r ^ 4 ≤ d t ^ 4 := pow_le_pow_left₀ hr.le ht.le 4
    have hsq : d t ^ 2 ≤ d t ^ 4 / r ^ 2 := by
      apply (le_div_iff₀ (by positivity : 0 < r ^ 2)).mpr
      nlinarith [mul_nonneg (sq_nonneg (d t)) (sub_nonneg.mpr h2)]
    have hone : 1 ≤ d t ^ 4 / r ^ 4 := by
      apply (le_div_iff₀ (by positivity : 0 < r ^ 4)).mpr
      simpa using h4
    calc
      _ ≤ A * (d t ^ 4 / r ^ 2) + B * (d t ^ 4 / r ^ 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hsq hA)
          (by simpa using mul_le_mul_of_nonneg_left hone hB)
      _ = _ := by ring
  calc
    _ ≤ ∫⁻ t in {t | r < d t},
        ENNReal.ofReal (A / r ^ 2 + B / r ^ 4) * ENNReal.ofReal (d t ^ 4) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hset] with t ht
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hpoint t ht)
    _ = ENNReal.ofReal (A / r ^ 2 + B / r ^ 4) *
        ∫⁻ t in {t | r < d t}, ENNReal.ofReal (d t ^ 4) ∂μ :=
      lintegral_const_mul _ ((hd.pow_const 4).ennreal_ofReal)
    _ ≤ _ := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

/-- A local risk bound and a quadratic bound off the localization event give
a fourth-moment remainder. The local bound may vary with the pilot, and all
integrals remain extended-valued. -/
theorem lintegral_le_localRisk_add_fourthMoment
    {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (f g : T → ℝ≥0∞) (hg : Measurable g) (d : T → ℝ) (hd : Measurable d)
    {r A B : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgood : ∀ t, d t ≤ r → f t ≤ g t)
    (hbad : ∀ t, r < d t → f t ≤ ENNReal.ofReal (A * d t ^ 2 + B)) :
    (∫⁻ t, f t ∂μ) ≤ (∫⁻ t, g t ∂μ) +
      ENNReal.ofReal (A / r ^ 2 + B / r ^ 4) * ∫⁻ t, ENNReal.ofReal (d t ^ 4) ∂μ := by
  classical
  have hset : MeasurableSet {t | r < d t} := measurableSet_lt measurable_const hd
  calc
    _ ≤ ∫⁻ t, g t + ({t | r < d t}).indicator
        (fun t => ENNReal.ofReal (A * d t ^ 2 + B)) t ∂μ := by
      apply lintegral_mono
      intro t
      by_cases ht : r < d t
      · exact (hbad t ht).trans (by simp [ht])
      · simpa [ht] using hgood t (le_of_not_gt ht)
    _ = (∫⁻ t, g t ∂μ) +
        ∫⁻ t in {t | r < d t}, ENNReal.ofReal (A * d t ^ 2 + B) ∂μ := by
      rw [lintegral_add_left hg, lintegral_indicator hset]
    _ ≤ _ := add_le_add le_rfl (lintegral_quadratic_tail_le_fourthMoment μ d hd hr hA hB)

/-- On a compact parameter space, a continuous benchmark changes in mean
by at most an arbitrary tolerance plus a fixed multiple of localization
fourth risk. The constant is uniform in both the true point and pilot law. -/
theorem lintegral_continuous_difference_le_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (C : T → ℝ) (hC : Continuous C) :
    ∀ e > 0, ∃ A ≥ 0, ∀ μ : ProbabilityMeasure T, ∀ θ : T,
      (∫⁻ t, ENNReal.ofReal |C t - C θ| ∂(μ : Measure T)) ≤
        ENNReal.ofReal e + ENNReal.ofReal A *
          ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ : Measure T) := by
  intro e he
  obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (Set.univ : Set T)).exists_bound_of_continuousOn
    hC.continuousOn
  have hbound (t : T) : |C t| ≤ max B 0 := by
    have hi : |C t| ≤ B := by simpa only [Real.norm_eq_abs] using hB t (Set.mem_univ t)
    exact hi.trans (le_max_left _ _)
  obtain ⟨r, hr, hlocal⟩ := Metric.uniformContinuous_iff_le.mp
    (CompactSpace.uniformContinuous_of_continuous hC) e he
  refine ⟨2 * max B 0 / r ^ 4, by positivity, ?_⟩
  intro μ θ
  have hgood (t : T) (ht : dist t θ ≤ r) : ENNReal.ofReal |C t - C θ| ≤ ENNReal.ofReal e := by
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.dist_eq] using hlocal ht
  have hbad (t : T) (_ht : r < dist t θ) :
      ENNReal.ofReal |C t - C θ| ≤ ENNReal.ofReal (0 * dist t θ ^ 2 + 2 * max B 0) := by
    apply ENNReal.ofReal_le_ofReal
    have hi := norm_sub_le (C t) (C θ)
    simp only [Real.norm_eq_abs] at hi
    linarith [hbound t, hbound θ]
  have hi := lintegral_le_localRisk_add_fourthMoment (μ : Measure T)
    (fun t => ENNReal.ofReal |C t - C θ|) (fun _ => ENNReal.ofReal e) measurable_const
    (fun t => dist t θ) (measurable_id.dist measurable_const) hr
    (by norm_num : (0 : ℝ) ≤ 0) (by positivity : 0 ≤ 2 * max B 0) hgood hbad
  simpa only [lintegral_const, measure_univ, mul_one, zero_div, zero_add] using hi

/-- Compact continuity admits a uniform fourth-power modulus with any fixed
positive additive tolerance. -/
theorem continuous_difference_le_fourthPower
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (C : T → ℝ) (hC : Continuous C) :
    ∀ e > 0, ∃ A ≥ 0, ∀ t θ : T, |C t - C θ| ≤ e + A * dist t θ ^ 4 := by
  intro e he
  obtain ⟨A, hA, hb⟩ := lintegral_continuous_difference_le_fourthMoment C hC e he
  refine ⟨A, hA, ?_⟩
  intro t θ
  have hh := hb (⟨Measure.dirac t, inferInstance⟩ : ProbabilityMeasure T) θ
  have hm₁ : Measurable (fun x => ENNReal.ofReal |C x - C θ|) := by fun_prop
  have hm₂ : Measurable (fun x : T => ENNReal.ofReal (dist x θ ^ 4)) := by fun_prop
  simp only [ProbabilityMeasure.coe_mk, lintegral_dirac' _ hm₁, lintegral_dirac' _ hm₂] at hh
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add he.le (by positivity)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

/-- Uniformly vanishing fourth localization risk makes every continuous
compact-space benchmark converge in mean, uniformly in the true parameter. -/
theorem lintegral_continuous_difference_uniform_of_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : ℕ → T → ProbabilityMeasure T) (a : ℕ → ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds 0))
    (hm : ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal (a n))
    (C : T → ℝ) (hC : Continuous C) :
    ∀ e > 0, ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal |C t - C θ| ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal e := by
  intro e he
  obtain ⟨A, hA, hbound⟩ := lintegral_continuous_difference_le_fourthMoment C hC (e / 2) (half_pos he)
  have hs : Filter.Tendsto (fun n => A * a n) Filter.atTop (nhds 0) := by
    simpa using ha.const_mul A
  filter_upwards [hm, hs.eventually (eventually_lt_nhds (half_pos he))] with n hn hsmall
  intro θ
  have hmom : ENNReal.ofReal A *
      (∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal (e / 2) := by
    calc
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (a n) := mul_le_mul' le_rfl (hn θ)
      _ = ENNReal.ofReal (A * a n) := (ENNReal.ofReal_mul hA).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsmall.le
  calc
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal A *
        ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T) := hbound (μ n θ) θ
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := add_le_add le_rfl hmom
    _ = ENNReal.ofReal e := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Jointly continuous losses of the random pilot and the true point admit
the same fourth-moment control as one-variable benchmarks. -/
theorem lintegral_continuous_diagonal_difference_le_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T] (C : T × T → ℝ) (hC : Continuous C) :
    ∀ e > 0, ∃ A ≥ 0, ∀ μ : ProbabilityMeasure T, ∀ θ : T,
      (∫⁻ t, ENNReal.ofReal |C (t, θ) - C (θ, θ)| ∂(μ : Measure T)) ≤
        ENNReal.ofReal e + ENNReal.ofReal A *
          ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ : Measure T) := by
  intro e he
  obtain ⟨A, hA, hb⟩ := lintegral_continuous_difference_le_fourthMoment C hC e he
  refine ⟨A, hA, ?_⟩
  intro μ θ
  have hmap : Measurable (fun t : T => (t, θ)) := measurable_id.prodMk measurable_const
  have hi := hb (μ.map (fun t => (t, θ))) (θ, θ)
  change (∫⁻ x, ENNReal.ofReal |C x - C (θ, θ)| ∂(μ : Measure T).map (fun t => (t, θ))) ≤
    ENNReal.ofReal e + ENNReal.ofReal A *
      ∫⁻ x, ENNReal.ofReal (dist x (θ, θ) ^ 4) ∂(μ : Measure T).map (fun t => (t, θ)) at hi
  rw [lintegral_map (by fun_prop) hmap, lintegral_map (by fun_prop) hmap] at hi
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hi

/-- A fourth-moment consistent pilot makes a jointly continuous sampling
loss converge in mean to its diagonal value, uniformly in the true point. -/
theorem lintegral_continuous_diagonal_difference_uniform_of_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : ℕ → T → ProbabilityMeasure T) (a : ℕ → ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds 0))
    (hm : ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal (a n))
    (C : T × T → ℝ) (hC : Continuous C) :
    ∀ e > 0, ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal |C (t, θ) - C (θ, θ)| ∂(μ n θ : Measure T)) ≤
        ENNReal.ofReal e := by
  intro e he
  obtain ⟨A, hA, hb⟩ := lintegral_continuous_diagonal_difference_le_fourthMoment C hC
    (e / 2) (half_pos he)
  have hs : Filter.Tendsto (fun n => A * a n) Filter.atTop (nhds 0) := by
    simpa using ha.const_mul A
  filter_upwards [hm, hs.eventually (eventually_lt_nhds (half_pos he))] with n hn hsmall
  intro θ
  calc
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal A *
        ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T) := hb (μ n θ) θ
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal A * ENNReal.ofReal (a n) :=
      add_le_add le_rfl (mul_le_mul' le_rfl (hn θ))
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := by
      rw [← ENNReal.ofReal_mul hA]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsmall.le)
    _ = ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- A jointly continuous nonnegative diagonal benchmark bounds the mean
sampling loss, with a quantitative fourth-moment remainder. -/
theorem lintegral_continuous_diagonal_le_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T] (C : T × T → ℝ) (hC : Continuous C)
    (hC0 : ∀ θ, 0 ≤ C (θ, θ)) :
    ∀ e > 0, ∃ A ≥ 0, ∀ μ : ProbabilityMeasure T, ∀ θ : T,
      (∫⁻ t, ENNReal.ofReal (C (t, θ)) ∂(μ : Measure T)) ≤
        ENNReal.ofReal (C (θ, θ) + e) + ENNReal.ofReal A *
          ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ : Measure T) := by
  intro e he
  obtain ⟨A, hA, hb⟩ := lintegral_continuous_diagonal_difference_le_fourthMoment C hC e he
  refine ⟨A, hA, ?_⟩
  intro μ θ
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (C (θ, θ)) + ENNReal.ofReal |C (t, θ) - C (θ, θ)| ∂(μ : Measure T) := by
      apply lintegral_mono
      intro t
      change ENNReal.ofReal (C (t, θ)) ≤
        ENNReal.ofReal (C (θ, θ)) + ENNReal.ofReal |C (t, θ) - C (θ, θ)|
      rw [← ENNReal.ofReal_add (hC0 θ) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (C (t, θ) - C (θ, θ))])
    _ = ENNReal.ofReal (C (θ, θ)) +
        ∫⁻ t, ENNReal.ofReal |C (t, θ) - C (θ, θ)| ∂(μ : Measure T) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (C (θ, θ)) + (ENNReal.ofReal e + ENNReal.ofReal A *
        ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ : Measure T)) := add_le_add le_rfl (hb μ θ)
    _ = _ := by rw [← add_assoc, ← ENNReal.ofReal_add (hC0 θ) he.le]

/-- A nonnegative continuous efficiency benchmark can be evaluated at the
true point instead of the random pilot, with uniform additive error. -/
theorem lintegral_continuous_le_of_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : ℕ → T → ProbabilityMeasure T) (a : ℕ → ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds 0))
    (hm : ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal (a n))
    (C : T → ℝ) (hC : Continuous C) (hC0 : ∀ t, 0 ≤ C t) :
    ∀ e > 0, ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal (C t) ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal (C θ + e) := by
  intro e he
  filter_upwards [lintegral_continuous_difference_uniform_of_fourthMoment μ a ha hm C hC e he]
    with n hn
  intro θ
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (C θ) + ENNReal.ofReal |C t - C θ| ∂(μ n θ : Measure T) := by
      apply lintegral_mono
      intro t
      change ENNReal.ofReal (C t) ≤ ENNReal.ofReal (C θ) + ENNReal.ofReal |C t - C θ|
      rw [← ENNReal.ofReal_add (hC0 θ) (abs_nonneg (C t - C θ))]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (C t - C θ)])
    _ = ENNReal.ofReal (C θ) + ∫⁻ t, ENNReal.ofReal |C t - C θ| ∂(μ n θ : Measure T) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (C θ) + ENNReal.ofReal e := add_le_add le_rfl (hn θ)
    _ = _ := (ENNReal.ofReal_add (hC0 θ) he.le).symm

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

/-! Transfer of bounded risks between actual dominated experiments. This is the
comparison step toward the sampling endpoint of `thm:local-minimax`; it does not
assert that a comparison experiment or a sampling minimax lower bound exists. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- A common bounded real test has expectations differing by at most twice
its absolute bound times probability TV. The test may depend on a decision rule. -/
theorem abs_integral_sub_le_probabilityTV {μ : Measure X} (f k : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => k x)]
    (g : X → ℝ) (hg : Measurable g) (B : ℝ) (hgb : ∀ x, ‖g x‖ ≤ B) :
    |(∫ x, g x ∂μ.withDensity (fun x => f x)) -
      (∫ x, g x ∂μ.withDensity (fun x => k x))| ≤
      2 * B * (probabilityTV (μ.withDensity fun x => f x)
        (μ.withDensity fun x => k x)).toReal := by
  have hfi := probabilityDensity_integrable f hf
  have hki := probabilityDensity_integrable k hk
  have hfg := hfi.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hgb)
  have hkg := hki.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hgb)
  rw [integral_withDensity_eq_integral_smul₀ hf,
    integral_withDensity_eq_integral_smul₀ hk]
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [← integral_sub hfg hkg, probabilityTV_withDensity_toReal f k hf hk]
  calc
    _ ≤ ∫ x, ‖(f x : ℝ) * g x - (k x : ℝ) * g x‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, B * ‖(f x : ℝ) - (k x : ℝ)‖ ∂μ := by
      apply integral_mono (hfg.sub hkg).norm ((hfi.sub hki).norm.const_mul B)
      intro x
      dsimp only [Pi.sub_apply]
      rw [← sub_mul, norm_mul]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hgb x)
        (norm_nonneg ((f x : ℝ) - (k x : ℝ)))
    _ = _ := by rw [integral_const_mul, densityHalfL1]; ring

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

/-- Bounded nonnegative losses have risk difference at most B times the input
TV, for arbitrary probability laws. No density representation is required. -/
theorem mechanismRisk_sub_le_probabilityTV_of_laws {n : ℕ}
    (P Q : Measure (Dataset X n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Mechanism X Z n) (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : ℝ≥0) (hB : ∀ z, loss z ≤ B) :
    |(mechanismRisk K P loss).toReal - (mechanismRisk K Q loss).toReal| ≤
      (B : ℝ) * (probabilityTV P Q).toReal := by
  let g : Dataset X n → ℝ≥0∞ := fun S => ∫⁻ z, loss z ∂K.kernel S
  have hg : Measurable g := measurable_conditionalRisk K loss hloss
  have hgb : ∀ S, g S ≤ B := by
    intro S
    calc
      _ ≤ ∫⁻ _ : Z, (B : ℝ≥0∞) ∂K.kernel S := lintegral_mono hB
      _ = _ := by simp
  have hgf : ∀ S, g S < ∞ := fun S => (hgb S).trans_lt ENNReal.coe_lt_top
  have he (P : Measure (Dataset X n)) :
      (mechanismRisk K P loss).toReal = ∫ S, (g S).toReal ∂P :=
    (integral_toReal hg.aemeasurable (Eventually.of_forall hgf)).symm
  have hgr : ∀ S, (g S).toReal ≤ (B : ℝ) := fun S => by
    exact_mod_cast ENNReal.toReal_mono ENNReal.coe_ne_top (hgb S)
  have hPQ := integral_sub_le_probabilityTV_of_bounds P Q (fun S => (g S).toReal)
    hg.ennreal_toReal 0 B (fun _ => ENNReal.toReal_nonneg) hgr
  have hQP := integral_sub_le_probabilityTV_of_bounds Q P (fun S => (g S).toReal)
    hg.ennreal_toReal 0 B (fun _ => ENNReal.toReal_nonneg) hgr
  rw [probabilityTV_symm] at hQP
  rw [he, he, abs_le]
  constructor <;> linarith

/-- The comparison is uniform over all randomized mechanisms and all measurable
losses bounded by B. No privacy condition is needed for this transfer step. -/
theorem mechanismRisk_sub_le_probabilityTV {n : ℕ} {μ : Measure (Dataset X n)}
    (f k : Dataset X n → ℝ≥0) (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun S => f S)]
    [IsProbabilityMeasure (μ.withDensity fun S => k S)]
    (K : Mechanism X Z n) (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : ℝ≥0) (hB : ∀ z, loss z ≤ B) :
    |(mechanismRisk K (μ.withDensity fun S => f S) loss).toReal -
      (mechanismRisk K (μ.withDensity fun S => k S) loss).toReal| ≤
      2 * (B : ℝ) * (probabilityTV (μ.withDensity fun S => f S)
        (μ.withDensity fun S => k S)).toReal := by
  apply (mechanismRisk_sub_le_probabilityTV_of_laws
    (μ.withDensity fun S => f S) (μ.withDensity fun S => k S) K loss hloss B hB).trans
  nlinarith [B.coe_nonneg,
    ENNReal.toReal_nonneg (a := probabilityTV (μ.withDensity fun S => f S)
      (μ.withDensity fun S => k S))]

namespace CentralDQMDensityModel
variable {μ : Measure X} {p : ℕ} {U : Set (E p)}
  (M N : CentralDQMDensityModel μ U)

/-- A common center and close DQM tangents yield a quantitative comparison
uniform over the local parameter, randomized mechanism and bounded loss. -/
theorem iid_mechanismRisk_eventually_close_of_commonCenter (hcenter : N.center = M.center)
    (hroot : M.sqrtDensityMap M.center = N.sqrtDensityMap M.center)
    (R : ℝ) (hR : 0 ≤ R) (B : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - M.center‖ ≤ R / Real.sqrt (n : ℝ) →
      ∀ (K : Mechanism X Z n) (loss : Z → ℝ≥0∞), Measurable loss →
      (∀ z, loss z ≤ B) →
      |(mechanismRisk K (iidLaw (μ.withDensity fun x => M.density θ.val x) n) loss).toReal -
        (mechanismRisk K (iidLaw (μ.withDensity fun x => N.density θ.val x) n) loss).toReal| ≤
          2 * (B : ℝ) * (‖M.derivative - N.derivative‖ * R) + ε := by
  have hden : 0 < 2 * (B : ℝ) + 1 := by positivity
  have hc : 0 < ε / (2 * (B : ℝ) + 1) := div_pos hε hden
  filter_upwards [M.iid_probabilityTV_eventually_le_of_commonCenter N hcenter hroot
    R hR _ hc] with n hn
  intro θ hθ K loss hloss hlossB
  have hb := mechanismRisk_sub_le_probabilityTV_of_laws
    (iidLaw (μ.withDensity fun x => M.density θ.val x) n)
    (iidLaw (μ.withDensity fun x => N.density θ.val x) n) K loss hloss B hlossB
  apply hb.trans
  apply le_trans (show (B : ℝ) * _ ≤ 2 * (B : ℝ) * _ from
    mul_le_mul_of_nonneg_right (by nlinarith [B.coe_nonneg]) ENNReal.toReal_nonneg)
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hn θ hθ)
  rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (norm_nonneg _) hR) hc.le)] at ht
  have he : 2 * (B : ℝ) * (ε / (2 * (B : ℝ) + 1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  calc
    _ ≤ 2 * (B : ℝ) * (‖M.derivative - N.derivative‖ * R +
        ε / (2 * (B : ℝ) + 1)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := by nlinarith

/-- Same-tangent DQM experiments have asymptotically identical bounded risks,
uniformly in the root-n local parameter, randomized mechanism and bounded loss.
In particular the decision rule is allowed to vary with n and with the parameter
in this comparison; minimax arguments may subsequently restrict that class. -/
theorem iid_mechanismRisk_eventually_close_of_sameTangent (hcenter : N.center = M.center)
    (hroot : M.sqrtDensityMap M.center = N.sqrtDensityMap M.center)
    (hder : M.derivative = N.derivative)
    (R : ℝ) (hR : 0 ≤ R) (B : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - M.center‖ ≤ R / Real.sqrt (n : ℝ) →
      ∀ (K : Mechanism X Z n) (loss : Z → ℝ≥0∞), Measurable loss →
      (∀ z, loss z ≤ B) →
      |(mechanismRisk K (iidLaw (μ.withDensity fun x => M.density θ.val x) n) loss).toReal -
        (mechanismRisk K (iidLaw (μ.withDensity fun x => N.density θ.val x) n) loss).toReal| ≤ ε := by
  simpa only [hder, sub_self, norm_zero, zero_mul, mul_zero, zero_add] using
    M.iid_mechanismRisk_eventually_close_of_commonCenter (Z := Z) N hcenter hroot R hR B ε hε

end CentralDQMDensityModel

namespace DQMDensityModel
variable {μ : Measure X} [SigmaFinite μ] {p : ℕ} {U : Set (E p)}
  (M N : DQMDensityModel μ U)

/-- A common center and close DQM tangents yield a quantitative comparison
uniform over the local parameter, randomized mechanism and bounded loss. -/
theorem iid_mechanismRisk_eventually_close_of_commonCenter (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    (R : ℝ) (hR : 0 ≤ R) (B : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - θ₀.val‖ ≤ R / Real.sqrt (n : ℝ) →
      ∀ (K : Mechanism X Z n) (loss : Z → ℝ≥0∞), Measurable loss →
      (∀ z, loss z ≤ B) →
      |(mechanismRisk K (iidLaw (μ.withDensity fun x => M.density θ.val x) n) loss).toReal -
        (mechanismRisk K (iidLaw (μ.withDensity fun x => N.density θ.val x) n) loss).toReal| ≤
          2 * (B : ℝ) * (‖M.derivative θ₀ - N.derivative θ₀‖ * R) + ε := by
  exact (M.toCentralDQM θ₀).iid_mechanismRisk_eventually_close_of_commonCenter
    (N.toCentralDQM θ₀) rfl hroot R hR B ε hε

/-- Same-tangent DQM experiments have asymptotically identical bounded risks,
uniformly in the root-n local parameter, randomized mechanism and bounded loss.
In particular the decision rule is allowed to vary with n and with the parameter
in this comparison; minimax arguments may subsequently restrict that class. -/
theorem iid_mechanismRisk_eventually_close_of_sameTangent (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    (hder : M.derivative θ₀ = N.derivative θ₀)
    (R : ℝ) (hR : 0 ≤ R) (B : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - θ₀.val‖ ≤ R / Real.sqrt (n : ℝ) →
      ∀ (K : Mechanism X Z n) (loss : Z → ℝ≥0∞), Measurable loss →
      (∀ z, loss z ≤ B) →
      |(mechanismRisk K (iidLaw (μ.withDensity fun x => M.density θ.val x) n) loss).toReal -
        (mechanismRisk K (iidLaw (μ.withDensity fun x => N.density θ.val x) n) loss).toReal| ≤ ε := by
  exact (M.toCentralDQM θ₀).iid_mechanismRisk_eventually_close_of_sameTangent
    (N.toCentralDQM θ₀) rfl hroot hder R hR B ε hε

end DQMDensityModel
end FormalDP
end

end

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
end FormalDP
namespace FormalDP
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
variable {p : ℕ}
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

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP

/-! Scalar normalized readouts for local experiment risk transfer. -/

def scalarCenteredReadout (p σ : ℝ) (z : E 1) : Fin 1 → ℝ :=
  fun _ => σ⁻¹ * (z 0 - p)

lemma scalarCenteredReadout_measurable (p σ : ℝ) : Measurable (scalarCenteredReadout p σ) := by
  unfold scalarCenteredReadout
  fun_prop

theorem scalarCenteredReadout_squaredLoss (p σ h : ℝ) (hσ : σ ≠ 0) (z : E 1) :
    ENNReal.ofReal (‖scalarCenteredReadout p σ z - (fun _ : Fin 1 => h)‖ ^ 2) =
      ENNReal.ofReal (σ⁻¹ ^ 2) *
        quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (p + σ * h)) z := by
  have hq : quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (p + σ * h)) z =
      ENNReal.ofReal ((z 0 - (p + σ * h))^2) := by
    simp [quadraticLoss, EuclideanSpace.norm_sq_eq, scalarE1, EuclideanSpace.basisFun_apply]
  rw [hq, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  change ‖fun _ : Fin 1 => σ⁻¹ * (z 0 - p) - h‖ ^ 2 = _
  rw [pi_norm_const, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

theorem scalarCenteredReadout_squaredRisk (p σ h : ℝ) (hσ : σ ≠ 0)
    (μ : Measure (E 1)) :
    (∫⁻ z, ENNReal.ofReal (‖z - (fun _ : Fin 1 => h)‖ ^ 2)
      ∂μ.map (scalarCenteredReadout p σ)) =
      ENNReal.ofReal (σ⁻¹ ^ 2) *
        ∫⁻ z, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (p + σ * h)) z ∂μ := by
  rw [lintegral_map (by fun_prop) (scalarCenteredReadout_measurable p σ)]
  simp_rw [scalarCenteredReadout_squaredLoss p σ h hσ]
  exact lintegral_const_mul _ (measurable_quadraticLoss _ _)

theorem scalarCenteredReadout_iidSquaredRisk
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : EstimatorKernel X n 1) (P : Measure X)
    (p σ h : ℝ) (hσ : σ ≠ 0) :
    (∫⁻ z, ENNReal.ofReal (‖z - (fun _ : Fin 1 => h)‖ ^ 2)
      ∂iidOutputLaw (M.postprocess (scalarCenteredReadout p σ)
        (scalarCenteredReadout_measurable p σ)) P) =
      ENNReal.ofReal (σ⁻¹ ^ 2) *
        quadraticRisk M (iidLaw P n) (ContinuousLinearMap.id ℝ (E 1))
          (scalarE1 (p + σ * h)) := by
  rw [iidOutputLaw_postprocess_lintegral M P _
    (scalarCenteredReadout_measurable p σ) _ (by fun_prop)]
  simp_rw [scalarCenteredReadout_squaredLoss p σ h hσ]
  rw [lintegral_const_mul _ (measurable_quadraticLoss _ _)]
  congr 1
  exact (mechanismRisk_iidOutputLaw M P _ (measurable_quadraticLoss _ _)).symm
end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace FormalDP
variable {d : ℕ}

/-- Center and scale a vector estimate before taking a compact output limit. -/
def centeredScaledReadout (a : E d) (c : ℝ) (z : E d) : E d := c • (z - a)

lemma centeredScaledReadout_measurable (a : E d) (c : ℝ) :
    Measurable (centeredScaledReadout a c) := by
  unfold centeredScaledReadout
  fun_prop

/-- Centering both estimate and target preserves the quadratic loss exactly,
including zero scale and singular loss operators. -/
theorem centeredScaledReadout_quadraticLoss (a θ z : E d) (c : ℝ)
    (W : E d →L[ℝ] E d) :
    quadraticLoss W (centeredScaledReadout a c θ) (centeredScaledReadout a c z) =
      ENNReal.ofReal (c ^ 2) * quadraticLoss W θ z := by
  have hsub : centeredScaledReadout a c z - centeredScaledReadout a c θ =
      c • (z - θ) := by
    unfold centeredScaledReadout
    rw [← smul_sub]
    congr 1
    abel
  unfold quadraticLoss
  rw [hsub, map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  ring

/-- The exact normalized risk identity uses the same actual iid mechanism;
no finite-risk or moment hypothesis is needed. -/
theorem centeredScaledReadout_iidQuadraticRisk
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : EstimatorKernel X n d) (P : Measure X)
    (a θ : E d) (c : ℝ) (W : E d →L[ℝ] E d) :
    (∫⁻ z, quadraticLoss W (centeredScaledReadout a c θ) z
      ∂iidOutputLaw (M.postprocess (centeredScaledReadout a c)
        (centeredScaledReadout_measurable a c)) P) =
      ENNReal.ofReal (c ^ 2) * quadraticRisk M (iidLaw P n) W θ := by
  rw [iidOutputLaw_postprocess_lintegral M P _
    (centeredScaledReadout_measurable a c) _ (measurable_quadraticLoss _ _)]
  simp_rw [centeredScaledReadout_quadraticLoss]
  rw [lintegral_const_mul _ (measurable_quadraticLoss _ _)]
  congr 1
  exact (mechanismRisk_iidOutputLaw M P _ (measurable_quadraticLoss _ _)).symm
/-- Differentiability at the center identifies the moving normalized target
on the privacy scale, without a neighborhood differentiability assumption. -/
theorem centeredScaledReadout_target_tendsto {p : ℕ}
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (θ₀ h : E p)
    (hψ : HasFDerivAt ψ J θ₀) (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop atTop) :
    Tendsto (fun n => centeredScaledReadout (ψ θ₀) (τ n)
      (ψ (θ₀ + (τ n)⁻¹ • h))) atTop (𝓝 (J h)) := by
  have hp : HasDerivAt (fun t : ℝ => θ₀ + t • h) h 0 := by
    convert! (hasDerivAt_const (0 : ℝ) θ₀).add
      ((hasDerivAt_id (0 : ℝ)).smul_const h) using 1
    simp
  have hd : HasDerivAt (fun t : ℝ => ψ (θ₀ + t • h)) (J h) 0 := by
    exact (by simpa using hψ : HasFDerivAt ψ J (θ₀ + (0 : ℝ) • h)).comp_hasDerivAt 0 hp
  have hinv : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp hτ, ?_⟩
    filter_upwards [hτ.eventually (eventually_gt_atTop 0)] with n hn
    exact inv_ne_zero hn.ne'
  simpa [centeredScaledReadout, Function.comp_def] using
    hd.tendsto_slope_zero.comp hinv

end FormalDP
