import FormalDP.Probability.Kernels
import FormalDP.Probability.TestingDivergence

/-!
# Privacy / approximate differential privacy

This file contains the event-wise record-replacement definition of
`(ε, δ)`-differential privacy and its basic deterministic postprocessing
interfaces.  The privacy parameters are real numbers, as in the existing
`IsZCDP` and `IsGDP` interfaces; nonnegativity is supplied explicitly by
lemmas whose proof needs it.

The event inequality is deliberately stated with `ENNReal.ofReal`.  This
keeps the output probabilities in their native type and makes the boundary
cases `ε = 0` and `δ = 0` explicit rather than hiding a coercion.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}

/-- The multiplicative factor in an event-wise approximate-DP inequality. -/
def approxDPFactor (ε : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)

/-- The additive defect in an event-wise approximate-DP inequality. -/
def approxDPDefect (δ : ℝ) : ℝ≥0∞ := ENNReal.ofReal δ

theorem approxDPFactor_pos (ε : ℝ) : 0 < approxDPFactor ε := by
  rw [approxDPFactor, ENNReal.ofReal_pos]
  exact Real.exp_pos ε

theorem approxDPFactor_ge_one {ε : ℝ} (hε : 0 ≤ ε) : 1 ≤ approxDPFactor ε := by
  rw [approxDPFactor]
  simpa using (ENNReal.ofReal_le_ofReal (Real.one_le_exp hε))

theorem approxDPDefect_nonneg (δ : ℝ) : 0 ≤ approxDPDefect δ :=
  bot_le

theorem approxDPDefect_mono {δ δ' : ℝ} (hδδ' : δ ≤ δ') :
    approxDPDefect δ ≤ approxDPDefect δ' :=
  ENNReal.ofReal_le_ofReal hδδ'

section KernelPrivacy

variable {D W : Type*} [MeasurableSpace D] [MeasurableSpace W]

/-! ### Relation-parametrized event-wise DP -/

/-- Event-wise approximate DP for an arbitrary input relation and kernel. -/
def IsApproxDPKernel (K : Kernel D Z) (R : D → D → Prop) (ε δ : ℝ) : Prop :=
  ∀ x y, R x y → ∀ A : Set Z, MeasurableSet A →
    K x A ≤ approxDPFactor ε * K y A + approxDPDefect δ

/-- Enlarging the privacy budget or restricting the input relation preserves
event-wise approximate DP.  This is the relation-parametrized counterpart of
`isApproxDP_mono` for dataset mechanisms. -/
theorem IsApproxDPKernel.mono
    {K : Kernel D Z} {R : D → D → Prop} {ε δ : ℝ}
    (hK : IsApproxDPKernel K R ε δ)
    {R' : D → D → Prop} {ε' δ' : ℝ}
    (hR : ∀ x y, R' x y → R x y)
    (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    IsApproxDPKernel K R' ε' δ' := by
  intro x y hxy A hA
  have hfactor : approxDPFactor ε ≤ approxDPFactor ε' := by
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr hε
  have hmul : approxDPFactor ε * K y A ≤ approxDPFactor ε' * K y A := by
    simpa only [mul_comm] using mul_le_mul_left hfactor (K y A)
  exact (hK x y (hR x y hxy) A hA).trans
    (add_le_add hmul (approxDPDefect_mono hδ))

/- A measurable deterministic map on the output preserves the arbitrary-
input kernel formulation.  Keeping this bridge at the kernel level avoids
reconstructing a `Mechanism` merely to postprocess an attainable profile or a
finite product output. -/
theorem IsApproxDPKernel.postprocess
    (K : Kernel D Z) (f : Z → W) (hf : Measurable f)
    {R : D → D → Prop} {ε δ : ℝ}
    (hK : IsApproxDPKernel K R ε δ) :
    IsApproxDPKernel (K.map f) R ε δ := by
  intro x y hxy A hA
  rw [Kernel.map_apply' K hf x hA, Kernel.map_apply' K hf y hA]
  exact hK x y hxy (f ⁻¹' A) (hA.preimage hf)

/- A randomized postprocessor is just as harmless as a deterministic one.
   The event function `z ↦ L z A` is a randomized test on the intermediate
   output, so this statement does not require absolute continuity of any
   kernel fiber. -/
theorem IsApproxDPKernel.postprocessKernel
    (K : Kernel D Z) (L : Kernel Z W)
    [IsMarkovKernel K] [IsMarkovKernel L]
    {R : D → D → Prop} {ε δ : ℝ}
    (hK : IsApproxDPKernel K R ε δ) :
    IsApproxDPKernel (L ∘ₖ K) R ε δ := by
  intro x y hxy A hA
  let φ : RandomizedTest Z :=
    { toFun := fun z => L z A
      measurable := L.measurable_coe hA
      le_one := fun z => by
        calc
          L z A ≤ L z Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ }
  have hφ := randomizedTest_rejection_le_of_event_le (K y) (K x)
    (approxDPFactor ε) (approxDPDefect δ)
    (fun B hB => hK x y hxy B hB) φ
  rw [Kernel.comp_apply' L K x hA, Kernel.comp_apply' L K y hA]
  simpa only [RandomizedTest.rejection, φ] using hφ

end KernelPrivacy

/-- Event-wise central `(ε, δ)`-differential privacy for record replacement.

The quantification is over ordered adjacent pairs.  The reverse ordered pair
is included because `Adjacent` is symmetric. -/
def IsApproxDP (M : Mechanism X Z n) (ε δ : ℝ) : Prop :=
  IsApproxDPKernel M.kernel Adjacent ε δ

theorem isApproxDP_mono (M : Mechanism X Z n) {ε ε' δ δ' : ℝ}
    (hM : IsApproxDP M ε δ) (hεε' : ε ≤ ε') (hδδ' : δ ≤ δ') :
    IsApproxDP M ε' δ' := by
  exact IsApproxDPKernel.mono hM (fun _ _ h => h) hεε' hδδ'

/-- Increasing the privacy budget preserves the guarantee. -/
theorem IsApproxDP.mono {M : Mechanism X Z n} {ε ε' δ δ' : ℝ}
    (h : IsApproxDP M ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') : IsApproxDP M ε' δ' :=
  isApproxDP_mono M h hε hδ

/-- The event condition is reflexive for nonnegative budgets. -/
theorem isApproxDP_self (M : Mechanism X Z n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (_hδ : 0 ≤ δ) (S : Dataset X n) {A : Set Z}
    (_hA : MeasurableSet A) :
    M.kernel S A ≤ approxDPFactor ε * M.kernel S A + approxDPDefect δ := by
  have hfactor := approxDPFactor_ge_one hε
  calc
    M.kernel S A = 1 * M.kernel S A := by rw [one_mul]
    _ ≤ approxDPFactor ε * M.kernel S A := mul_le_mul_left hfactor _
    _ ≤ approxDPFactor ε * M.kernel S A + approxDPDefect δ :=
      le_add_right le_rfl

/-- Exact replacement adjacency and at-most-one replacement agree for
approximate DP once the reflexive case is discharged by nonnegative budgets. -/
theorem isApproxDP_iff_atMostOneChange (M : Mechanism X Z n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP M ε δ ↔
      ∀ S T, AtMostOneChange S T → ∀ A : Set Z, MeasurableSet A →
        M.kernel S A ≤ approxDPFactor ε * M.kernel T A + approxDPDefect δ := by
  apply adjacent_forall_iff_atMostOneChange
  intro S A hA
  exact isApproxDP_self M hε hδ S hA

/-- The native extended-probability definition agrees exactly with the real
event inequality when the additive budget is nonnegative. -/
theorem isApproxDP_iff_real_events (M : Mechanism X Z n) {ε δ : ℝ}
    (hδ : 0 ≤ δ) :
    IsApproxDP M ε δ ↔
      ∀ S T, Adjacent S T → ∀ A : Set Z, MeasurableSet A →
        (M.kernel S A).toReal ≤ Real.exp ε * (M.kernel T A).toReal + δ := by
  unfold IsApproxDP
  apply forall_congr' fun S => forall_congr' fun T => imp_congr_right fun _ =>
    forall_congr' fun A => imp_congr_right fun _ => ?_
  have hmul : approxDPFactor ε * M.kernel T A ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfin : approxDPFactor ε * M.kernel T A + approxDPDefect δ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hmul, ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin]
  rw [ENNReal.toReal_add hmul (show approxDPDefect δ ≠ ∞ from ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul]
  simp [approxDPFactor, approxDPDefect, Real.exp_nonneg, hδ]

/-- Literal real-probability form of manuscript `def:epsilon-delta-dp`, using
at-most-one replacement.  The equivalence holds beyond standard Borel output
spaces and does not need the manuscript's additional restriction `δ < 1`. -/
theorem isApproxDP_iff_real_atMostOneChange (M : Mechanism X Z n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP M ε δ ↔
      ∀ S T, AtMostOneChange S T → ∀ A : Set Z, MeasurableSet A →
        (M.kernel S A).toReal ≤ Real.exp ε * (M.kernel T A).toReal + δ := by
  rw [isApproxDP_iff_real_events M hδ]
  apply adjacent_forall_iff_atMostOneChange
  intro S A _
  have hprob : 0 ≤ (M.kernel S A).toReal := ENNReal.toReal_nonneg
  nlinarith [Real.one_le_exp hε]

/-- A mechanism with identical output laws on adjacent datasets is
approximate-DP for every nonnegative pair of budgets. -/
theorem isApproxDP_of_kernel_eq (M : Mechanism X Z n) (ε δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (heq : ∀ S T, Adjacent S T → M.kernel S = M.kernel T) :
    IsApproxDP M ε δ := by
  intro S T hST A hA
  rw [heq S T hST]
  exact isApproxDP_self M hε hδ T hA

/-- A defect of at least one makes the event inequality automatic for any
probability mechanism, with no restriction on the multiplicative budget. -/
theorem isApproxDP_of_one_le_delta (M : Mechanism X Z n) (ε : ℝ) {δ : ℝ}
    (hδ : 1 ≤ δ) : IsApproxDP M ε δ := by
  intro S T hST A hA
  have hd : (1 : ℝ≥0∞) ≤ approxDPDefect δ := by
    simpa [approxDPDefect] using ENNReal.ofReal_le_ofReal hδ
  exact (prob_le_one (μ := M.kernel S) (s := A)).trans (hd.trans le_add_self)

/-- A constant mechanism is approximate-DP. -/
theorem isApproxDP_constant (z : Z) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP
      (Mechanism.deterministic (fun _ : Dataset X n => z) measurable_const) ε δ := by
  apply isApproxDP_of_kernel_eq _ ε δ hε hδ
  intro S T _
  rw [Mechanism.deterministic_apply, Mechanism.deterministic_apply]

/-- No two datasets are adjacent at sample size zero. -/
theorem isApproxDP_zero_sample (M : Mechanism X Z 0) (ε δ : ℝ) :
    IsApproxDP M ε δ := by
  intro S T hST
  exact (not_adjacent_zero S T hST).elim

/-- Deterministic measurable postprocessing preserves approximate DP. -/
theorem IsApproxDP.postprocess (M : Mechanism X Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (f : Z → Y) (hf : Measurable f) :
    IsApproxDP (M.postprocess f hf) ε δ := by
  exact IsApproxDPKernel.postprocess M.kernel f hf hM

/-- A hockey-stick testing bound implies the event-wise approximate-DP
inequality.  The orientation matches `testingAdvantage P Q t`: here `P` is
the output law at `T`, while `Q` is the output law at `S`. -/
theorem isApproxDP_of_testingAdvantage (M : Mechanism X Z n) (ε δ : ℝ)
    (h : ∀ S T, Adjacent S T →
      testingAdvantage (M.kernel T) (M.kernel S) (approxDPFactor ε) ≤
        approxDPDefect δ) :
    IsApproxDP M ε δ := by
  intro S T hST A hA
  let φ : RandomizedTest Z := RandomizedTest.indicator A hA
  have hφ : φ.rejection (M.kernel S) - approxDPFactor ε *
      φ.rejection (M.kernel T) ≤ approxDPDefect δ := by
    exact (le_iSup (fun ψ : RandomizedTest Z =>
      ψ.rejection (M.kernel S) - approxDPFactor ε * ψ.rejection (M.kernel T)) φ).trans
      (h S T hST)
  have hφ' : φ.rejection (M.kernel S) ≤ approxDPDefect δ +
      approxDPFactor ε * φ.rejection (M.kernel T) :=
    tsub_le_iff_right.mp hφ
  simpa only [φ, RandomizedTest.rejection_indicator, add_comm] using hφ'

/-- A trade-off curve lower bound is another sufficient testing interface for
the event-wise approximate-DP inequality. -/
theorem isApproxDP_of_testTradeoff (M : Mechanism X Z n) (ε δ : ℝ)
    (h : ∀ S T, Adjacent S T → ∀ a : ℝ≥0∞, a ≤ 1 →
      1 - (approxDPDefect δ + approxDPFactor ε * a) ≤
        testTradeoff (M.kernel T) (M.kernel S) a) :
    IsApproxDP M ε δ := by
  apply isApproxDP_of_testingAdvantage M ε δ
  intro S T hST
  exact (testingAdvantage_le_iff_tradeoff (M.kernel T) (M.kernel S)
    (approxDPFactor ε) (approxDPDefect δ)).mpr (h S T hST)

/-- The testing formulation can be stated either with the testing advantage
or with every randomized test.  This is the exact affine-duality bridge used
by later DP modules. -/
def IsApproxDPTests (M : Mechanism X Z n) (ε δ : ℝ) : Prop :=
  ∀ S T, Adjacent S T → ∀ φ : RandomizedTest Z,
    φ.rejection (M.kernel S) ≤ approxDPFactor ε * φ.rejection (M.kernel T) +
      approxDPDefect δ

theorem isApproxDPTests_iff_testingAdvantage (M : Mechanism X Z n) (ε δ : ℝ) :
    IsApproxDPTests M ε δ ↔
      ∀ S T, Adjacent S T →
        testingAdvantage (M.kernel T) (M.kernel S) (approxDPFactor ε) ≤
          approxDPDefect δ := by
  constructor
  · intro h S T hST
    apply iSup_le
    intro φ
    have hφ := h S T hST φ
    apply tsub_le_iff_right.mpr
    simpa only [add_comm] using hφ
  · intro h S T hST φ
    have hφ : φ.rejection (M.kernel S) - approxDPFactor ε *
        φ.rejection (M.kernel T) ≤ approxDPDefect δ := by
      exact (le_iSup (fun ψ : RandomizedTest Z =>
        ψ.rejection (M.kernel S) - approxDPFactor ε * ψ.rejection (M.kernel T)) φ).trans
        (h S T hST)
    simpa only [add_comm] using (tsub_le_iff_right.mp hφ)

/-- Event inequalities and all `[0,1]`-valued measurable randomized-test
inequalities are equivalent.  This bridge does not require absolute
continuity of adjacent output laws. -/
theorem isApproxDP_iff_tests (M : Mechanism X Z n) (ε δ : ℝ) :
    IsApproxDP M ε δ ↔ IsApproxDPTests M ε δ := by
  constructor
  · intro hM S T hST φ
    exact randomizedTest_rejection_le_of_event_le (M.kernel T) (M.kernel S)
      (approxDPFactor ε) (approxDPDefect δ) (hM S T hST) φ
  · intro hM S T hST A hA
    simpa only [RandomizedTest.rejection_indicator] using hM S T hST
      (RandomizedTest.indicator A hA)

/-- Approximate DP is equivalently a bound on the full randomized testing
advantage for every ordered adjacent pair. -/
theorem isApproxDP_iff_testingAdvantage (M : Mechanism X Z n) (ε δ : ℝ) :
    IsApproxDP M ε δ ↔
      ∀ S T, Adjacent S T →
        testingAdvantage (M.kernel T) (M.kernel S) (approxDPFactor ε) ≤
          approxDPDefect δ := by
  rw [isApproxDP_iff_tests, isApproxDPTests_iff_testingAdvantage]

/-- The randomized-test formulation is stable under an arbitrary Markov
postprocessing kernel.  This is the form used when the postprocessor itself
is randomized; deterministic postprocessing is covered directly by
`IsApproxDP.postprocess`. -/
theorem IsApproxDPTests.postprocessKernel (M : Mechanism X Z n)
    {ε δ : ℝ} (hM : IsApproxDPTests M ε δ)
    (K : Kernel Z Y) [IsMarkovKernel K] :
    IsApproxDPTests (M.postprocessKernel K) ε δ := by
  intro S T hST φ
  change φ.rejection (K ∘ₘ M.kernel S) ≤
    approxDPFactor ε * φ.rejection (K ∘ₘ M.kernel T) + approxDPDefect δ
  have h := hM S T hST (φ.kernelComap K)
  simpa only [RandomizedTest.rejection_kernelComap] using h

/-- Any randomized-test certificate contains the event tests, hence implies
the event-wise approximate-DP definition. -/
theorem isApproxDP_of_tests (M : Mechanism X Z n) (ε δ : ℝ)
    (h : IsApproxDPTests M ε δ) : IsApproxDP M ε δ := by
  intro S T hST A hA
  simpa only [RandomizedTest.rejection_indicator] using h S T hST
    (RandomizedTest.indicator A hA)

/-- A randomized postprocessor can be certified through the test interface.
This avoids imposing absolute continuity on output laws. -/
theorem isApproxDP_postprocessKernel_of_tests (M : Mechanism X Z n)
    {ε δ : ℝ} (h : IsApproxDPTests M ε δ)
    (K : Kernel Z Y) [IsMarkovKernel K] :
    IsApproxDP (M.postprocessKernel K) ε δ :=
  isApproxDP_of_tests _ _ _ (h.postprocessKernel M K)

/- A direct event-wise entry point for randomized postprocessing.  The proof
passes through the full randomized-test equivalence, so it remains valid for
singular output laws and does not add an absolute-continuity hypothesis. -/
theorem IsApproxDP.postprocessKernel (M : Mechanism X Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ)
    (K : Kernel Z Y) [IsMarkovKernel K] :
    IsApproxDP (M.postprocessKernel K) ε δ := by
  exact isApproxDP_postprocessKernel_of_tests M
    ((isApproxDP_iff_tests M ε δ).mp hM) K

/-- Exact sample-size transport preserves the original privacy budget. -/
theorem Mechanism.castSize_isApproxDP {m n : ℕ} (Q : Mechanism X Z m) (h : m = n)
    {ε δ : ℝ} (hQ : IsApproxDP Q ε δ) : IsApproxDP (Q.castSize h) ε δ := by
  subst n
  exact hQ

end FormalDP
end
