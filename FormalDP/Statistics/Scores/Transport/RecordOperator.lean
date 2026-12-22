import FormalDP.Probability.RecordOutput
import FormalDP.Statistics.Scores.Transport.ConditionalScore
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Conditional score operators from fixed-record RN densities

Manuscript: `lem:cond-score-operator`. The general theorem assumes only almost
everywhere component absolute continuity, Hilbert-valued measurability, and the
original score-weighted second moment. It imposes no privacy constraint.
-/

section

/-! L²-valued RN representatives and their exact test pairings.
Absolute continuity is explicit: an RN derivative alone only represents the AC part. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A supplied Hilbert-valued version of every component's RN derivative.
Measurability under the input law is supplied where Bochner integration is used. -/
structure KernelL2Density (K : Kernel X Y) (Q : Measure Y) where
  toFun : X → Lp ℝ 2 Q
  represents : ∀ x, (fun y => toFun x y) =ᵐ[Q] fun y => ((K x).rnDeriv Q y).toReal

namespace KernelL2Density
variable {K : Kernel X Y} [IsMarkovKernel K] {Q : Measure Y} [IsProbabilityMeasure Q]
  (Λ : KernelL2Density K Q)

include Λ in
/-- An L² output test is integrable under every represented dominated component. -/
theorem test_integrable (hac : ∀ x, K x ≪ Q) (x : X) (g : Lp ℝ 2 Q) :
    Integrable (fun y => g y) (K x) := by
  have hi := integrable_product_of_memLp_two (Lp.memLp (Λ.toFun x)) (Lp.memLp g)
  apply (integrable_toReal_rnDeriv_mul_iff (hac x)).mp
  apply hi.congr
  filter_upwards [Λ.represents x] with y hy
  exact congrArg (fun r : ℝ => r * g y) hy

/-- The Hilbert inner product is exactly the conditional-output test integral. -/
theorem pairing (hac : ∀ x, K x ≪ Q) (x : X) (g : Lp ℝ 2 Q) :
    ⟪Λ.toFun x, g⟫ = ∫ y, g y ∂K x := by
  rw [L2.inner_def]
  calc
    _ = ∫ y, ((K x).rnDeriv Q y).toReal * g y ∂Q := by
      apply integral_congr_ae
      filter_upwards [Λ.represents x] with y hy
      rw [hy]
      change g y * ((K x).rnDeriv Q y).toReal = ((K x).rnDeriv Q y).toReal * g y
      exact mul_comm _ _
    _ = _ := integral_toReal_rnDeriv_mul (hac x)

/-- Genuine density representatives have total mass one. -/
theorem integral_eq_one (hac : ∀ x, K x ≪ Q) (x : X) :
    (∫ y, Λ.toFun x y ∂Q) = 1 := by
  rw [integral_congr_ae (Λ.represents x)]
  simpa only [probReal_univ] using Measure.integral_toReal_rnDeriv (hac x)

variable {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

/-- Under the manuscript weighted condition, the RN Hilbert operator has the exact
conditional-output pairing used in the score-operator proof. -/
theorem weightedOperator_pairing (s : Score P p)
    (hΛ : AEStronglyMeasurable Λ.toFun P)
    (hw : Integrable (fun x => ‖Λ.toFun x‖^2 * ‖s.toFun x‖^2) P)
    (hac : ∀ x, K x ≪ Q) (a : E p) (g : Lp ℝ 2 Q) :
    ⟪weightedScoreOperator s Λ.toFun hΛ hw a, g⟫ =
      ∫ x, ⟪s.toFun x, a⟫ * (∫ y, g y ∂K x) ∂P := by
  rw [weightedScoreOperator_pairing]
  simp_rw [Λ.pairing hac]
end KernelL2Density
end FormalDP
end

section

/-! The general representation uses only almost-everywhere RN versions. In particular,
there is no demand that null-input components have square-integrable densities. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
  {p : ℕ}

/-- RN pairing under a.e. domination and a.e. representation, with exactly the
score-weighted moment used to define the Bochner operator. -/
theorem weightedScoreOperator_rn_pairing (s : Score P p)
    (K : Kernel X Y) [IsMarkovKernel K] (Λ : X → Lp ℝ 2 Q)
    (hΛ : AEStronglyMeasurable Λ P)
    (hw : Integrable (fun x => ‖Λ x‖^2 * ‖s.toFun x‖^2) P)
    (hac : ∀ᵐ x ∂P, K x ≪ Q)
    (hrep : ∀ᵐ x ∂P, (fun y => Λ x y) =ᵐ[Q]
      fun y => ((K x).rnDeriv Q y).toReal)
    (a : E p) (g : Lp ℝ 2 Q) :
    ⟪weightedScoreOperator s Λ hΛ hw a, g⟫ =
      ∫ x, ⟪s.toFun x, a⟫ * (∫ y, g y ∂K x) ∂P := by
  rw [weightedScoreOperator_pairing]
  apply integral_congr_ae
  filter_upwards [hac, hrep] with x hx hrep_x
  congr 1
  rw [L2.inner_def]
  calc
    _ = ∫ y, ((K x).rnDeriv Q y).toReal * g y ∂Q := by
      apply integral_congr_ae
      filter_upwards [hrep_x] with y hy
      change g y * Λ x y = _
      rw [hy, mul_comm]
    _ = _ := integral_toReal_rnDeriv_mul hx

/-- Each record's RN operator has centered range, not just their sum. -/
theorem weightedScoreOperator_rn_centered (s : Score P p)
    (K : Kernel X Y) [IsMarkovKernel K] (Λ : X → Lp ℝ 2 Q)
    (hΛ : AEStronglyMeasurable Λ P)
    (hw : Integrable (fun x => ‖Λ x‖^2 * ‖s.toFun x‖^2) P)
    (hac : ∀ᵐ x ∂P, K x ≪ Q)
    (hrep : ∀ᵐ x ∂P, (fun y => Λ x y) =ᵐ[Q]
      fun y => ((K x).rnDeriv Q y).toReal)
    (a : E p) :
    (∫ y, weightedScoreOperator s Λ hΛ hw a y ∂Q) = 0 := by
  let g : Lp ℝ 2 Q := (memLp_const (1 : ℝ)).toLp (fun _ : Y => 1)
  have hg : (fun y => g y) =ᵐ[Q] fun _ => (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hi : ⟪weightedScoreOperator s Λ hΛ hw a, g⟫ =
      ∫ y, weightedScoreOperator s Λ hΛ hw a y ∂Q := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with y hy
    simp only [RCLike.inner_apply, conj_trivial, hy, one_mul]
  rw [← hi, weightedScoreOperator_rn_pairing s K Λ hΛ hw hac hrep]
  calc
    _ = ∫ x, ⟪s.toFun x, a⟫ ∂P := by
      apply integral_congr_ae
      filter_upwards [hac] with x hx
      rw [integral_congr_ae (hx.ae_le hg)]
      simp
    _ = 0 := score_mean_inner s a

end FormalDP
end

end

end

section

/-! Integrable scalar test/score pairings for `lem:cond-score-operator`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}

/-- The L² assumptions alone give integrability of a single-record score/test pairing. -/
theorem fixedRecord_pairing_integrable (M : Mechanism X Y n) (s : Score P p)
    (i : Fin n) (a : E p) {g : Y → ℝ} (hg : MemLp g 2 (M.kernel ∘ₘ iidLaw P n)) :
    Integrable (fun z : X × Y => ⟪s.toFun z.1, a⟫ * g z.2)
      (P ⊗ₘ fixedRecordOutput M i (iidLaw P n)) := by
  let K := fixedRecordOutput M i (iidLaw P n)
  have hs : MemLp (fun z : X × Y => ⟪s.toFun z.1, a⟫) 2 (P ⊗ₘ K) :=
    (s.memLp.inner_const a).comp_measurePreserving
      ⟨measurable_fst, Measure.fst_compProd P K⟩
  have hm : MeasurePreserving (Prod.snd : X × Y → Y) (P ⊗ₘ K)
      (M.kernel ∘ₘ iidLaw P n) := by
    refine ⟨measurable_snd, ?_⟩
    change (P ⊗ₘ K).snd = _
    rw [Measure.snd_compProd]
    exact fixedRecordOutput_mixture M P i
  exact integrable_product_of_memLp_two hs (hg.comp_measurePreserving hm)

/-- The same pairing is integrable on the full iid experiment with the actual release. -/
theorem iidRecord_pairing_integrable (M : Mechanism X Y n) (s : Score P p)
    (i : Fin n) (a : E p) {g : Y → ℝ} (hg : MemLp g 2 (M.kernel ∘ₘ iidLaw P n)) :
    Integrable (fun z : Dataset X n × Y => ⟪s.toFun (z.1 i), a⟫ * g z.2)
      (iidLaw P n ⊗ₘ M.kernel) :=
  (fixedRecordOutput_joint_measurePreserving M P i).integrable_comp_of_integrable
    (fixedRecord_pairing_integrable M s i a hg)

/-- The fixed-record pairing equals the actual experiment pairing, with all integrability
provided by the score and output L² assumptions. -/
theorem fixedRecord_pairing_eq (M : Mechanism X Y n) (s : Score P p)
    (i : Fin n) (a : E p) {g : Y → ℝ} (hg : MemLp g 2 (M.kernel ∘ₘ iidLaw P n)) :
    (∫ z : X × Y, ⟪s.toFun z.1, a⟫ * g z.2 ∂(P ⊗ₘ fixedRecordOutput M i (iidLaw P n))) =
      ∫ z : Dataset X n × Y, ⟪s.toFun (z.1 i), a⟫ * g z.2 ∂(iidLaw P n ⊗ₘ M.kernel) :=
  (integral_fixedRecordOutput_joint M P i _
    (fixedRecord_pairing_integrable M s i a hg).aestronglyMeasurable).symm

/-- Summing the record pairings gives the pairing with the iid sum score, including n=0. -/
theorem sum_fixedRecord_pairing (M : Mechanism X Y n) (s : Score P p)
    (a : E p) {g : Y → ℝ} (hg : MemLp g 2 (M.kernel ∘ₘ iidLaw P n)) :
    (∑ i : Fin n, ∫ z : X × Y, ⟪s.toFun z.1, a⟫ * g z.2
      ∂(P ⊗ₘ fixedRecordOutput M i (iidLaw P n))) =
      ∫ z : Dataset X n × Y, ⟪(iidScore s n).toFun z.1, a⟫ * g z.2
        ∂(iidLaw P n ⊗ₘ M.kernel) := by
  simp_rw [fixedRecord_pairing_eq M s _ a hg]
  rw [← integral_finsetSum _ (fun i _ => iidRecord_pairing_integrable M s i a hg)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [iidScore, sum_inner, Finset.sum_mul]

/-- Fubini exposes the conditional-output integral in the manuscript pairing. -/
theorem fixedRecord_pairing_iterated (M : Mechanism X Y n) (s : Score P p)
    (i : Fin n) (a : E p) {g : Y → ℝ} (hg : MemLp g 2 (M.kernel ∘ₘ iidLaw P n)) :
    (∫ x, ⟪s.toFun x, a⟫ * (∫ y, g y ∂fixedRecordOutput M i (iidLaw P n) x) ∂P) =
      ∫ z : Dataset X n × Y, ⟪s.toFun (z.1 i), a⟫ * g z.2 ∂(iidLaw P n ⊗ₘ M.kernel) := by
  have he := fixedRecord_pairing_eq M s i a hg
  rw [Measure.integral_compProd (fixedRecord_pairing_integrable M s i a hg)] at he
  simpa only [integral_const_mul] using he
end FormalDP
end

end

section

/-! The sum of record pairings equals the output-score pairing in
`lem:cond-score-operator`. Identification with RN Hilbert operators is separate. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}

/-- Every L² output test identifies the sum of fixed-record pairings with the output score. -/
theorem outputScore_pairing_sum (M : Mechanism X Y n) (s : Score P p)
    (a : E p) {g : Y → ℝ} (hg : MemLp g 2 (M.kernel ∘ₘ iidLaw P n)) :
    (∫ y, ⟪(kernelScore (iidScore s n) M.kernel).toFun y, a⟫ * g y
      ∂(M.kernel ∘ₘ iidLaw P n)) =
      ∑ i : Fin n, ∫ z : X × Y, ⟪s.toFun z.1, a⟫ * g z.2
        ∂(P ⊗ₘ fixedRecordOutput M i (iidLaw P n)) := by
  rw [kernelScore_pairing (iidScore s n) M.kernel a hg]
  exact (sum_fixedRecord_pairing M s a hg).symm

/-- Iterated conditional-output form of the same output-score representation. -/
theorem outputScore_pairing_sum_iterated (M : Mechanism X Y n) (s : Score P p)
    (a : E p) {g : Y → ℝ} (hg : MemLp g 2 (M.kernel ∘ₘ iidLaw P n)) :
    (∫ y, ⟪(kernelScore (iidScore s n) M.kernel).toFun y, a⟫ * g y
      ∂(M.kernel ∘ₘ iidLaw P n)) =
      ∑ i : Fin n, ∫ x, ⟪s.toFun x, a⟫ *
        (∫ y, g y ∂fixedRecordOutput M i (iidLaw P n) x) ∂P := by
  rw [outputScore_pairing_sum M s a hg]
  apply Finset.sum_congr rfl
  intro i hi
  exact (fixedRecord_pairing_eq M s i a hg).trans
    (fixedRecord_pairing_iterated M s i a hg).symm
end FormalDP
end

end

section

/-! Complete nonprivate operator representation, with no conditions on null input fibers. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}
  (M : Mechanism X Y n) (s : Score P p)
  (Λ : Fin n → X → Lp ℝ 2 (M.kernel ∘ₘ iidLaw P n))
  (hΛ : ∀ i, AEStronglyMeasurable (Λ i) P)
  (hw : ∀ i, Integrable (fun x => ‖Λ i x‖^2 * ‖s.toFun x‖^2) P)
  (hac : ∀ i, ∀ᵐ x ∂P, fixedRecordOutput M i (iidLaw P n) x ≪ M.kernel ∘ₘ iidLaw P n)
  (hrep : ∀ i, ∀ᵐ x ∂P, (fun y => Λ i x y) =ᵐ[M.kernel ∘ₘ iidLaw P n]
    fun y => ((fixedRecordOutput M i (iidLaw P n) x).rnDeriv
      (M.kernel ∘ₘ iidLaw P n) y).toReal)

include hac hrep

/-- Under the manuscript's a.e. hypotheses, RN operators pair with every L² test
as the genuine iid output score. No privacy or output countability is used. -/
theorem rnDensityOperator_sum_pairing_of_ae (a : E p)
    (g : Lp ℝ 2 (M.kernel ∘ₘ iidLaw P n)) :
    (∑ i : Fin n, ⟪weightedScoreOperator s (Λ i) (hΛ i) (hw i) a, g⟫) =
      ∫ y, ⟪(kernelScore (iidScore s n) M.kernel).toFun y, a⟫ * g y
        ∂(M.kernel ∘ₘ iidLaw P n) := by
  rw [outputScore_pairing_sum_iterated M s a (Lp.memLp g)]
  apply Finset.sum_congr rfl
  intro i _
  exact weightedScoreOperator_rn_pairing s (fixedRecordOutput M i (iidLaw P n))
    (Λ i) (hΛ i) (hw i) (hac i) (hrep i) a g

/-- `lem:cond-score-operator`: the whole continuous operator is the sum of record
RN score operators. This includes empty samples and zero parameter dimension. -/
theorem rnDensityOperator_sum_of_ae :
    (∑ i : Fin n, weightedScoreOperator s (Λ i) (hΛ i) (hw i)) =
      scoreDirectionOperator (kernelScore (iidScore s n) M.kernel) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [sum_apply]
  apply ext_inner_right ℝ
  intro g
  rw [sum_inner, rnDensityOperator_sum_pairing_of_ae M s Λ hΛ hw hac hrep a g,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scoreDirectionOperator_coe (kernelScore (iidScore s n) M.kernel) a]
    with y hy
  change _ = g y * (scoreDirectionOperator (kernelScore (iidScore s n) M.kernel) a y)
  rw [hy, mul_comm]

/-- The complete record sum takes values in centered L² of the actual output law. -/
theorem rnDensityOperator_sum_centered_of_ae (a : E p) :
    (∫ y, (∑ i : Fin n, weightedScoreOperator s (Λ i) (hΛ i) (hw i)) a y
      ∂(M.kernel ∘ₘ iidLaw P n)) = 0 := by
  rw [rnDensityOperator_sum_of_ae M s Λ hΛ hw hac hrep]
  exact scoreDirectionOperator_centered _ a

/-- The adjoint-product of the nonprivate record sum equals the actual output Fisher. -/
theorem rnDensityOperator_sum_gram_of_ae :
    gram (∑ i : Fin n, weightedScoreOperator s (Λ i) (hΛ i) (hw i)) =
      fisherInformation (kernelScore (iidScore s n) M.kernel) := by
  rw [rnDensityOperator_sum_of_ae M s Λ hΛ hw hac hrep, scoreDirectionOperator_gram]

/-- The Hilbert--Schmidt energy equals the trace of the same output Fisher operator. -/
theorem rnDensityOperator_sum_hilbertSchmidt_of_ae :
    hilbertSchmidtNorm (∑ i : Fin n, weightedScoreOperator s (Λ i) (hΛ i) (hw i))^2 =
      Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) := by
  rw [← trace_operatorMatrix_gram, rnDensityOperator_sum_gram_of_ae M s Λ hΛ hw hac hrep]

end FormalDP
end

end
