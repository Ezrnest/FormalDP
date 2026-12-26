import FormalDP.Privacy.ApproximateDP
import FormalDP.Privacy.AdaptiveRecords
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Common mixtures, sequential composition, and disjoint parallel composition for approximate DP

This file keeps the input relation separate from the record-level
`IsApproxDP` predicate.  The separation is useful for common-mixture and
block-product constructions, whose natural input spaces are respectively
`I × D` and `D₁ × D₂`.

Adaptive sequential composition, finite heterogeneous budgets and disjoint
parallel composition share the relation-parametrized interface in
`ApproximateDP`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

variable {I D D₁ D₂ Z W V : Type*}
  [MeasurableSpace I] [MeasurableSpace D] [MeasurableSpace D₁]
  [MeasurableSpace D₂] [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace V]

/-! ### Common mixtures -/

/-- Integrate a kernel family over an input-independent probability law.

The family is represented as one kernel on `I × D`; this records the joint
measurability needed to make the mixture a genuine kernel. -/
noncomputable def commonMixtureKernel (π : Measure I) (K : Kernel (I × D) Z) : Kernel D Z :=
  K ∘ₖ ((Kernel.const D π) ×ₖ Kernel.id)

instance commonMixtureKernel_isMarkov (π : Measure I) (K : Kernel (I × D) Z)
    [IsProbabilityMeasure π] [IsMarkovKernel K] :
    IsMarkovKernel (commonMixtureKernel π K) := by
  dsimp [commonMixtureKernel]
  infer_instance

theorem commonMixtureKernel_apply (π : Measure I) (K : Kernel (I × D) Z)
    [IsProbabilityMeasure π] [IsMarkovKernel K] (x : D) {A : Set Z}
    (hA : MeasurableSet A) :
    commonMixtureKernel π K x A = ∫⁻ i, K (i, x) A ∂π := by
  rw [commonMixtureKernel, Kernel.comp_apply' _ _ _ hA, Kernel.prod_apply]
  rw [Kernel.const_apply, Kernel.id_apply]
  rw [MeasureTheory.lintegral_prod _ (K.measurable_coe hA).aemeasurable]
  apply MeasureTheory.lintegral_congr
  intro i
  exact MeasureTheory.lintegral_dirac' x
    ((K.measurable_coe hA).comp (measurable_const.prodMk measurable_id))

theorem isApproxDPKernel_commonMixture (π : Measure I) (K : Kernel (I × D) Z)
    [IsProbabilityMeasure π] [IsMarkovKernel K]
    {R : D → D → Prop} {ε δ : ℝ}
    (hK : ∀ i x y, R x y → ∀ A : Set Z, MeasurableSet A →
      K (i, x) A ≤ approxDPFactor ε * K (i, y) A + approxDPDefect δ) :
    IsApproxDPKernel (commonMixtureKernel π K) R ε δ := by
  intro x y hxy A hA
  let u : I → ℝ≥0∞ := fun i => K (i, x) A
  let v : I → ℝ≥0∞ := fun i => K (i, y) A
  have hu : Measurable u := by
    exact (K.measurable_coe hA).comp (measurable_id.prodMk measurable_const)
  have hv : Measurable v := by
    exact (K.measurable_coe hA).comp (measurable_id.prodMk measurable_const)
  have huv : ∀ i, u i ≤ approxDPFactor ε * v i + approxDPDefect δ := by
    intro i
    exact hK i x y hxy A hA
  rw [commonMixtureKernel_apply π K x hA, commonMixtureKernel_apply π K y hA]
  change (∫⁻ i, u i ∂π) ≤ approxDPFactor ε * (∫⁻ i, v i ∂π) +
    approxDPDefect δ
  calc
    (∫⁻ i, u i ∂π) ≤ ∫⁻ i, approxDPFactor ε * v i + approxDPDefect δ ∂π :=
      lintegral_mono huv
    _ = approxDPFactor ε * (∫⁻ i, v i ∂π) + approxDPDefect δ := by
      rw [lintegral_add_left (hv.const_mul _), lintegral_const_mul _ hv,
        lintegral_const]
      simp [measure_univ]

/-! ### Finite adaptive sequential composition -/

/-- A zero-defect event-wise DP bound is an order bound between the two output
measures.  This is the measure-level form needed to integrate a later,
history-dependent release. -/
theorem IsApproxDP.measure_le_smul {X : Type*} [MeasurableSpace X]
    {n : ℕ} (M : Mechanism X Z n) {ε : ℝ}
    (hM : IsApproxDP M ε 0) {S T : Dataset X n} (hST : Adjacent S T) :
    M.kernel S ≤ approxDPFactor ε • M.kernel T := by
  apply Measure.le_iff.mpr
  intro B hB
  simpa only [Measure.smul_apply, smul_eq_mul, approxDPDefect, ENNReal.ofReal_zero, add_zero]
    using hM S T hST B hB

/-- Adaptive composition with one approximate-DP stage.

If the first transcript is `(ε,δ)`-DP and the second release is uniformly
`(σ,η)`-DP conditional on the complete first-stage history, then the joint
transcript is `(ε+σ, exp σ * δ + η)`-DP.  The factor `exp σ` is the exact
price of transporting the first-stage additive defect through the later
multiplicative comparison.
-/
theorem isApproxDP_adaptiveMechanism
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y) [IsMarkovKernel A]
    {ε σ δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hM : IsApproxDP M ε δ)
    (hA : ∀ z, IsApproxDP (mechanismAtHistory A z) σ η) :
    IsApproxDP (adaptiveMechanism M A) (ε + σ) (Real.exp σ * δ + η) := by
  intro S T hST B hB
  let fS : Z → ℝ≥0∞ := fun z => A (S, z) (Prod.mk z ⁻¹' B)
  let fT : Z → ℝ≥0∞ := fun z => A (T, z) (Prod.mk z ⁻¹' B)
  have hfS : Measurable fS := by
    exact Kernel.measurable_kernel_prodMk_left' hB S
  have hfT : Measurable fT := by
    exact Kernel.measurable_kernel_prodMk_left' hB T
  have hfT_one : ∀ z, fT z ≤ 1 := by
    intro z
    exact prob_le_one
  let φ : RandomizedTest Z :=
    { toFun := fT
      measurable := hfT
      le_one := hfT_one }
  have hstage : ∀ z, fS z ≤ approxDPFactor σ * fT z + approxDPDefect η := by
    intro z
    exact hA z S T hST (Prod.mk z ⁻¹' B) (measurable_prodMk_left hB)
  have htest : (∫⁻ z, fT z ∂M.kernel S) ≤
      approxDPFactor ε * (∫⁻ z, fT z ∂M.kernel T) + approxDPDefect δ := by
    simpa only [φ, RandomizedTest.rejection] using
      (isApproxDP_iff_tests M ε δ).mp hM S T hST φ
  rw [adaptiveMechanism_apply, adaptiveMechanism_apply,
    Measure.compProd_apply hB, Measure.compProd_apply hB]
  change (∫⁻ z, fS z ∂M.kernel S) ≤
    approxDPFactor (ε + σ) * (∫⁻ z, fT z ∂M.kernel T) +
      approxDPDefect (Real.exp σ * δ + η)
  calc
    (∫⁻ z, fS z ∂M.kernel S) ≤
        ∫⁻ z, approxDPFactor σ * fT z + approxDPDefect η ∂M.kernel S :=
      lintegral_mono hstage
    _ = approxDPFactor σ * (∫⁻ z, fT z ∂M.kernel S) + approxDPDefect η := by
      rw [lintegral_add_left (hfT.const_mul _), lintegral_const_mul _ hfT,
        lintegral_const]
      simp [measure_univ]
    _ ≤ approxDPFactor σ *
        (approxDPFactor ε * (∫⁻ z, fT z ∂M.kernel T) + approxDPDefect δ) +
        approxDPDefect η := by
      exact add_le_add
        (by
          simpa only [mul_comm] using mul_le_mul_right htest (approxDPFactor σ)) le_rfl
    _ = approxDPFactor (ε + σ) * (∫⁻ z, fT z ∂M.kernel T) +
        approxDPDefect (Real.exp σ * δ + η) := by
      have hfac : approxDPFactor σ * approxDPFactor ε = approxDPFactor (ε + σ) := by
        simp only [approxDPFactor]
        rw [← ENNReal.ofReal_mul (Real.exp_pos σ).le, ← Real.exp_add]
        congr 1
        ring_nf
      have hdef : approxDPDefect (Real.exp σ * δ + η) =
          approxDPFactor σ * approxDPDefect δ + approxDPDefect η := by
        change ENNReal.ofReal (Real.exp σ * δ + η) =
          ENNReal.ofReal (Real.exp σ) * ENNReal.ofReal δ + ENNReal.ofReal η
        rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos σ).le hδ) hη,
          ← ENNReal.ofReal_mul (Real.exp_pos σ).le]
      simp only [mul_add]
      rw [← mul_assoc, hfac, hdef]
      ac_rfl

/-- Two successive approximate-DP adaptive stages.  This is the first
nonzero-defect recursion step: the earlier defect is multiplied by the
later stage's factor, and the two later defects add. -/
theorem isApproxDP_adaptiveMechanism_two
    {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}
    (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y) [IsMarkovKernel A]
    (B : Kernel (Dataset X n × (Z × Y)) W) [IsMarkovKernel B]
    {ε σ θ δ η ι : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hι : 0 ≤ ι)
    (hM : IsApproxDP M ε δ)
    (hA : ∀ z, IsApproxDP (mechanismAtHistory A z) σ η)
    (hB : ∀ h : Z × Y, IsApproxDP (mechanismAtHistory B h) θ ι) :
    IsApproxDP (adaptiveMechanism (adaptiveMechanism M A) B)
      ((ε + σ) + θ) (Real.exp θ * (Real.exp σ * δ + η) + ι) := by
  have hFirst := isApproxDP_adaptiveMechanism M A hδ hη hM hA
  have hFirstDefect : 0 ≤ Real.exp σ * δ + η := by
    positivity
  exact isApproxDP_adaptiveMechanism (adaptiveMechanism M A) B
    hFirstDefect hι hFirst hB

/-- Adaptive composition of a pure-DP first transcript and an approximate-DP
second transcript.  The second-stage guarantee is uniform over every realized
first-stage history, and both releases remain in the output transcript. -/
theorem isApproxDP_adaptiveMechanism_pureFirst
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y) [IsMarkovKernel A]
    {ε σ η : ℝ}
    (hM : IsApproxDP M ε 0)
    (hA : ∀ z, IsApproxDP (mechanismAtHistory A z) σ η) :
    IsApproxDP (adaptiveMechanism M A) (ε + σ) η := by
  intro S T hST B hB
  let fS : Z → ℝ≥0∞ := fun z => A (S, z) (Prod.mk z ⁻¹' B)
  let fT : Z → ℝ≥0∞ := fun z => A (T, z) (Prod.mk z ⁻¹' B)
  have hfT : Measurable fT := by
    exact Kernel.measurable_kernel_prodMk_left' hB T
  have hstage : ∀ z, fS z ≤ approxDPFactor σ * fT z + approxDPDefect η := by
    intro z
    exact hA z S T hST (Prod.mk z ⁻¹' B) (measurable_prodMk_left hB)
  have hmeasure : M.kernel S ≤ approxDPFactor ε • M.kernel T :=
    IsApproxDP.measure_le_smul M hM hST
  rw [adaptiveMechanism_apply, adaptiveMechanism_apply,
    Measure.compProd_apply hB, Measure.compProd_apply hB]
  change (∫⁻ z, fS z ∂M.kernel S) ≤
    approxDPFactor (ε + σ) * (∫⁻ z, fT z ∂M.kernel T) + approxDPDefect η
  calc
    (∫⁻ z, fS z ∂M.kernel S) ≤
        ∫⁻ z, approxDPFactor σ * fT z + approxDPDefect η ∂M.kernel S :=
      lintegral_mono hstage
    _ = approxDPFactor σ * (∫⁻ z, fT z ∂M.kernel S) + approxDPDefect η := by
      rw [lintegral_add_left (hfT.const_mul _), lintegral_const_mul _ hfT,
        lintegral_const]
      simp [measure_univ]
    _ ≤ approxDPFactor σ * (∫⁻ z, fT z ∂(approxDPFactor ε • M.kernel T)) +
        approxDPDefect η := by
      exact add_le_add (mul_le_mul_right (lintegral_mono' hmeasure le_rfl) _) le_rfl
    _ = approxDPFactor (ε + σ) * (∫⁻ z, fT z ∂M.kernel T) + approxDPDefect η := by
      rw [lintegral_smul_measure]
      simp only [smul_eq_mul]
      rw [← mul_assoc]
      simp only [approxDPFactor, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]
      ring

/-- Finite adaptive composition when every stage is pure DP.  Later stages may
depend on the full ordered transcript, and the budget is the finite sum. -/
theorem runAdaptive_isApproxDP_pure {X : Type*} [MeasurableSpace X] {n : ℕ}
    (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)]
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k)
    [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ε : Fin k → ℝ)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val,
      IsApproxDP (mechanismAtHistory (A j) h) (ε j) 0) :
    IsApproxDP (runAdaptive Z k A) (∑ j, ε j) 0 := by
  induction k with
  | zero =>
    apply isApproxDP_of_kernel_eq _ 0 0 (by norm_num) (by norm_num)
    intro S T _
    rw [runAdaptive_zero_apply, runAdaptive_zero_apply]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact @isApproxDP_adaptiveMechanism_pureFirst (AdaptiveHistory Z k) _ X (Z k) _ _ n
      (runAdaptive Z k (fun j => A j.castSucc) (_hmarkov := fun j => hmarkov j.castSucc))
      (A (Fin.last k)) (hmarkov (Fin.last k))
      (∑ j : Fin k, ε j.castSucc) (ε (Fin.last k)) 0
      (ih (fun j => A j.castSucc) (hmarkov := fun j => hmarkov j.castSucc)
        (fun j => ε j.castSucc) (fun j => hA j.castSucc))
      (hA (Fin.last k))

/-- A finite pure-DP adaptive prefix followed by one history-dependent
approximate-DP stage.  This yields a direct global event-wise guarantee for
the complete transcript. -/
theorem runAdaptive_last_isApproxDP {X : Type*} [MeasurableSpace X] {n : ℕ}
    (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)]
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z (k + 1))
    [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ε : Fin k → ℝ) {σ η : ℝ}
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val,
      IsApproxDP (mechanismAtHistory (A j.castSucc) h) (ε j) 0)
    (hLast : ∀ h : AdaptiveHistory Z k,
      IsApproxDP (mechanismAtHistory (A (Fin.last k)) h) σ η) :
    IsApproxDP (runAdaptive Z (k + 1) A) (∑ j, ε j + σ) η := by
  exact @isApproxDP_adaptiveMechanism_pureFirst (AdaptiveHistory Z k) _ X (Z k) _ _ n
    (runAdaptive Z k (fun j => A j.castSucc) (_hmarkov := fun j => hmarkov j.castSucc))
    (A (Fin.last k)) (hmarkov (Fin.last k))
    (∑ j : Fin k, ε j) σ η
    (runAdaptive_isApproxDP_pure Z k (fun j => A j.castSucc)
      (hmarkov := fun j => hmarkov j.castSucc) ε (fun j => hA j)) hLast

/-! ### Finite nonzero-defect adaptive composition -/

/-- One approximate-DP composition step on the accumulated affine budget.

The second-stage factor transports the first-stage defect, while the new
defect is added afterwards.  Keeping this pair as an explicit object makes
the finite recursion independent of any particular transcript construction.
-/
def approxDPBudgetStep (b : ℝ × ℝ) (ε δ : ℝ) : ℝ × ℝ :=
  (b.1 + ε, Real.exp ε * b.2 + δ)

/-- The accumulated `(ε,δ)` budget of a finite ordered list of adaptive
stages.  The last stage is applied after the recursively accumulated prefix.
-/
def approxDPBudgetFin : (k : ℕ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ × ℝ
  | 0, _, _ => (0, 0)
  | k + 1, ε, δ =>
      approxDPBudgetStep
        (approxDPBudgetFin k (fun j => ε j.castSucc) (fun j => δ j.castSucc))
        (ε (Fin.last k)) (δ (Fin.last k))

theorem approxDPBudgetFin_fst
    (k : ℕ) (ε δ : Fin k → ℝ) :
    (approxDPBudgetFin k ε δ).1 = ∑ j, ε j := by
  induction k with
  | zero => norm_num [approxDPBudgetFin]
  | succ k ih =>
      rw [approxDPBudgetFin, approxDPBudgetStep, ih, Fin.sum_univ_castSucc]

/- For identical per-stage budgets, the affine defect recursion has the
geometric closed form used in finite group-privacy calculations. -/
theorem approxDPBudgetFin_const (k : ℕ) (ε δ : ℝ) :
    approxDPBudgetFin k (fun _ : Fin k => ε) (fun _ : Fin k => δ) =
      ((k : ℝ) * ε, δ * ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) := by
  induction k with
  | zero => simp [approxDPBudgetFin]
  | succ k ih =>
      rw [approxDPBudgetFin, approxDPBudgetStep]
      rw [ih]
      change
        (↑k * ε + ε, Real.exp ε * (δ * ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) + δ) =
          (↑(k + 1) * ε, δ * ∑ j ∈ Finset.range (k + 1), Real.exp ((j : ℝ) * ε))
      apply Prod.ext
      · dsimp
        push_cast
        ring
      · dsimp
        have hshift : Real.exp ε * (∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * ε)) + 1 =
            ∑ i ∈ Finset.range (k + 1), Real.exp ((i : ℝ) * ε) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, Real.exp_zero]
          rw [Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        have hsum :
            (∑ i ∈ Finset.range k, Real.exp ε * (δ * Real.exp ((i : ℝ) * ε))) =
              δ * (Real.exp ε * (∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * ε))) := by
          calc
            (∑ i ∈ Finset.range k, Real.exp ε * (δ * Real.exp ((i : ℝ) * ε))) =
                ∑ i ∈ Finset.range k, δ * (Real.exp ε * Real.exp ((i : ℝ) * ε)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = δ * (∑ i ∈ Finset.range k, Real.exp ε * Real.exp ((i : ℝ) * ε)) := by
              rw [Finset.mul_sum (Finset.range k)
                (fun i => Real.exp ε * Real.exp ((i : ℝ) * ε)) δ]
            _ = δ * (Real.exp ε * (∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * ε))) := by
              rw [Finset.mul_sum (Finset.range k)
                (fun i => Real.exp ((i : ℝ) * ε)) (Real.exp ε)]
        calc
          Real.exp ε * (δ * (∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε))) + δ =
              (∑ i ∈ Finset.range k, Real.exp ε * (δ * Real.exp ((i : ℝ) * ε))) + δ := by
            rw [← mul_assoc, Finset.mul_sum (Finset.range k)
              (fun i => Real.exp ((i : ℝ) * ε)) (Real.exp ε * δ)]
            apply congrArg (fun z : ℝ => z + δ)
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = δ * (Real.exp ε * (∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) + 1) := by
            rw [hsum]
            ring
          _ = δ * (∑ j ∈ Finset.range (k + 1), Real.exp ((j : ℝ) * ε)) := by
            rw [hshift]

/- The defect coordinate has a closed form for arbitrary heterogeneous stage
budgets.  A defect introduced at stage `j` is transported through precisely
the later stages, hence its coefficient is the exponential of the sum of the
later epsilon budgets. -/
theorem approxDPBudgetFin_snd
    (k : ℕ) (ε δ : Fin k → ℝ) :
    (approxDPBudgetFin k ε δ).2 =
      ∑ j : Fin k, δ j * Real.exp (∑ i : Fin k, if j < i then ε i else 0) := by
  induction k with
  | zero => simp [approxDPBudgetFin]
  | succ k ih =>
      rw [approxDPBudgetFin, approxDPBudgetStep]
      dsimp
      rw [show
        (∑ j : Fin (k + 1), δ j * Real.exp
            (∑ i : Fin (k + 1), if j < i then ε i else 0)) =
          (∑ j : Fin k, δ j.castSucc * Real.exp
              (∑ i : Fin k, if j < i then ε i.castSucc else 0)) *
              Real.exp (ε (Fin.last k)) + δ (Fin.last k) by
        rw [Fin.sum_univ_castSucc]
        simp_rw [Fin.sum_univ_castSucc]
        simp only [Fin.castSucc_lt_last, if_true]
        have hlast : ∀ i : Fin k, ¬ Fin.last k < i.castSucc := by
          intro i
          exact not_lt_of_ge (Fin.le_last i.castSucc)
        simp only [hlast, if_false, Finset.sum_const_zero]
        rw [Finset.sum_mul]
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          simp only [Fin.castSucc_lt_castSucc_iff]
          rw [mul_assoc, ← Real.exp_add]
        · simp]
      rw [ih]
      ring

theorem approxDPBudgetFin_nonneg_delta
    (k : ℕ) (ε δ : Fin k → ℝ) (hδ : ∀ j, 0 ≤ δ j) :
    0 ≤ (approxDPBudgetFin k ε δ).2 := by
  induction k with
  | zero => norm_num [approxDPBudgetFin]
  | succ k ih =>
      have hprev := ih (fun j => ε j.castSucc) (fun j => δ j.castSucc)
        (fun j => hδ j.castSucc)
      exact add_nonneg
        (mul_nonneg (Real.exp_pos _).le hprev) (hδ (Fin.last k))

/- Increasing any stage budget increases both coordinates of the accumulated
affine budget.  Nonnegative prior defects are the exact condition needed for
the multiplicative comparison in the second coordinate. -/
theorem approxDPBudgetFin_mono
    (k : ℕ) (ε δ ε' δ' : Fin k → ℝ)
    (hε : ∀ j, ε j ≤ ε' j) (hδ : ∀ j, δ j ≤ δ' j)
    (hδnonneg : ∀ j, 0 ≤ δ j) :
    (approxDPBudgetFin k ε δ).1 ≤ (approxDPBudgetFin k ε' δ').1 ∧
    (approxDPBudgetFin k ε δ).2 ≤ (approxDPBudgetFin k ε' δ').2 := by
  constructor
  · rw [approxDPBudgetFin_fst, approxDPBudgetFin_fst]
    exact Finset.sum_le_sum fun j hj => hε j
  · induction k with
    | zero => simp [approxDPBudgetFin]
    | succ k ih =>
        let ε₀ : Fin k → ℝ := fun j => ε j.castSucc
        let δ₀ : Fin k → ℝ := fun j => δ j.castSucc
        let ε₁ : Fin k → ℝ := fun j => ε' j.castSucc
        let δ₁ : Fin k → ℝ := fun j => δ' j.castSucc
        have hprev := ih (ε := ε₀) (δ := δ₀) (ε' := ε₁) (δ' := δ₁)
          (fun j => hε j.castSucc) (fun j => hδ j.castSucc)
          (fun j => hδnonneg j.castSucc)
        have hδprev : 0 ≤ (approxDPBudgetFin k ε₀ δ₀).2 :=
          approxDPBudgetFin_nonneg_delta k ε₀ δ₀ (fun j => hδnonneg j.castSucc)
        change
          (Real.exp (ε (Fin.last k)) * (approxDPBudgetFin k ε₀ δ₀).2 + δ (Fin.last k)) ≤
            (Real.exp (ε' (Fin.last k)) * (approxDPBudgetFin k ε₁ δ₁).2 + δ' (Fin.last k))
        calc
          Real.exp (ε (Fin.last k)) * (approxDPBudgetFin k ε₀ δ₀).2 + δ (Fin.last k) ≤
              Real.exp (ε' (Fin.last k)) * (approxDPBudgetFin k ε₀ δ₀).2 + δ' (Fin.last k) := by
            gcongr
            · exact hε (Fin.last k)
            · exact hδ (Fin.last k)
          _ ≤ Real.exp (ε' (Fin.last k)) * (approxDPBudgetFin k ε₁ δ₁).2 + δ' (Fin.last k) := by
            gcongr

/-- Finite adaptive composition with arbitrary nonnegative per-stage defects.

For stage budgets `(ε j, δ j)`, the theorem returns exactly the affine
recursion `b ↦ (b.ε + ε j, exp (ε j) * b.δ + δ j)`.  The result is stated
for the full `runAdaptive` transcript, so every stage may depend on the
complete preceding history.
-/
theorem runAdaptive_isApproxDP
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)]
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k)
    [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ε δ : Fin k → ℝ)
    (hδ : ∀ j, 0 ≤ δ j)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val,
      IsApproxDP (mechanismAtHistory (A j) h) (ε j) (δ j)) :
    IsApproxDP (runAdaptive Z k A)
      (approxDPBudgetFin k ε δ).1 (approxDPBudgetFin k ε δ).2 := by
  induction k with
  | zero =>
      apply isApproxDP_of_kernel_eq _ 0 0 (by norm_num) (by norm_num)
      intro S T _
      rw [runAdaptive_zero_apply, runAdaptive_zero_apply]
  | succ k ih =>
      let ε' : Fin k → ℝ := fun j => ε j.castSucc
      let δ' : Fin k → ℝ := fun j => δ j.castSucc
      have hprev := ih
        (fun j => A j.castSucc)
        (hmarkov := fun j => hmarkov j.castSucc)
        ε' δ' (fun j => hδ j.castSucc)
        (fun j h => hA j.castSucc h)
      have hδprev : 0 ≤ (approxDPBudgetFin k ε' δ').2 :=
        approxDPBudgetFin_nonneg_delta k ε' δ' (fun j => hδ j.castSucc)
      have hstep := @isApproxDP_adaptiveMechanism
        (AdaptiveHistory Z k) _ X (Z k) _ _ n
        (runAdaptive Z k (fun j => A j.castSucc)
          (_hmarkov := fun j => hmarkov j.castSucc))
        (A (Fin.last k)) (hmarkov (Fin.last k))
        (approxDPBudgetFin k ε' δ').1 (ε (Fin.last k))
        (approxDPBudgetFin k ε' δ').2 (δ (Fin.last k))
        hδprev (hδ (Fin.last k)) hprev
        (hA (Fin.last k))
      change IsApproxDP
        (@adaptiveMechanism X (AdaptiveHistory Z k) (Z k) _ _ _ n
          (runAdaptive Z k (fun j => A j.castSucc)
            (_hmarkov := fun j => hmarkov j.castSucc))
          (A (Fin.last k)) (hmarkov (Fin.last k)))
        ((approxDPBudgetFin k ε' δ').1 + ε (Fin.last k))
        (Real.exp (ε (Fin.last k)) * (approxDPBudgetFin k ε' δ').2 + δ (Fin.last k))
      exact hstep

/-! ### Product measures and parallel composition -/

private theorem prod_event_le_left
    (μ μ' : Measure Z) (ν : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν]
    (c d : ℝ≥0∞)
    (h : ∀ B : Set Z, MeasurableSet B → μ B ≤ c * μ' B + d)
    {A : Set (Z × W)} (hA : MeasurableSet A) :
    μ.prod ν A ≤ c * μ'.prod ν A + d := by
  rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
  let f : W → ℝ≥0∞ := fun w => μ ((fun z => (z, w)) ⁻¹' A)
  let g : W → ℝ≥0∞ := fun w => μ' ((fun z => (z, w)) ⁻¹' A)
  have hf : Measurable f := measurable_measure_prodMk_right hA
  have hg : Measurable g := measurable_measure_prodMk_right hA
  calc
    (∫⁻ w, f w ∂ν) ≤ ∫⁻ w, c * g w + d ∂ν := by
      exact lintegral_mono fun w => h _ (measurable_prodMk_right hA)
    _ = c * (∫⁻ w, g w ∂ν) + d := by
      rw [lintegral_add_left (hg.const_mul c), lintegral_const_mul c hg]
      simp

private theorem prod_event_le_right
    (μ : Measure Z) (ν ν' : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (c d : ℝ≥0∞)
    (h : ∀ B : Set W, MeasurableSet B → ν B ≤ c * ν' B + d)
    {A : Set (Z × W)} (hA : MeasurableSet A) :
    μ.prod ν A ≤ c * μ.prod ν' A + d := by
  rw [Measure.prod_apply hA, Measure.prod_apply hA]
  let f : Z → ℝ≥0∞ := fun z => ν (Prod.mk z ⁻¹' A)
  let g : Z → ℝ≥0∞ := fun z => ν' (Prod.mk z ⁻¹' A)
  have hf : Measurable f := measurable_measure_prodMk_left hA
  have hg : Measurable g := measurable_measure_prodMk_left hA
  calc
    (∫⁻ z, f z ∂μ) ≤ ∫⁻ z, c * g z + d ∂μ := by
      exact lintegral_mono fun z => h _ (measurable_prodMk_left hA)
    _ = c * (∫⁻ z, g z ∂μ) + d := by
      rw [lintegral_add_left (hg.const_mul c), lintegral_const_mul c hg]
      simp

/-- Independent releases on the same input compose by multiplying their
privacy factors and transporting the first defect through the second factor.
The relation is arbitrary; in particular, this is the kernel-level interface
used before specializing to record adjacency. -/
theorem isApproxDPKernel_prod
    (K : Kernel D Z) (L : Kernel D W)
    [IsMarkovKernel K] [IsMarkovKernel L]
    {R : D → D → Prop}
    {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hK : IsApproxDPKernel K R ε₁ δ₁)
    (hL : IsApproxDPKernel L R ε₂ δ₂) :
    IsApproxDPKernel (K ×ₖ L) R (ε₁ + ε₂)
      (Real.exp ε₂ * δ₁ + δ₂) := by
  intro x y hxy A hA
  rw [Kernel.prod_apply, Kernel.prod_apply]
  have hL' := prod_event_le_right (K x) (L x) (L y)
    (approxDPFactor ε₂) (approxDPDefect δ₂)
    (fun B hB => hL x y hxy B hB) hA
  have hK' := prod_event_le_left (K x) (K y) (L y)
    (approxDPFactor ε₁) (approxDPDefect δ₁)
    (fun B hB => hK x y hxy B hB) hA
  calc
    (K x).prod (L x) A ≤
        approxDPFactor ε₂ * (K x).prod (L y) A +
          approxDPDefect δ₂ := hL'
    _ ≤ approxDPFactor ε₂ *
        (approxDPFactor ε₁ * (K y).prod (L y) A +
          approxDPDefect δ₁) + approxDPDefect δ₂ := by
      exact add_le_add
        (by simpa only [mul_comm] using
          mul_le_mul_left hK' (approxDPFactor ε₂)) le_rfl
    _ = approxDPFactor (ε₁ + ε₂) * (K y).prod (L y) A +
        approxDPDefect (Real.exp ε₂ * δ₁ + δ₂) := by
      have hfac : approxDPFactor ε₂ * approxDPFactor ε₁ =
          approxDPFactor (ε₁ + ε₂) := by
        simp only [approxDPFactor]
        rw [← ENNReal.ofReal_mul (Real.exp_pos ε₂).le, ← Real.exp_add]
        congr 1
        ring_nf
      have hdef : approxDPDefect (Real.exp ε₂ * δ₁ + δ₂) =
          approxDPFactor ε₂ * approxDPDefect δ₁ +
            approxDPDefect δ₂ := by
        change ENNReal.ofReal (Real.exp ε₂ * δ₁ + δ₂) =
          ENNReal.ofReal (Real.exp ε₂) * ENNReal.ofReal δ₁ +
            ENNReal.ofReal δ₂
        rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos ε₂).le hδ₁) hδ₂,
          ← ENNReal.ofReal_mul (Real.exp_pos ε₂).le]
      simp only [mul_add]
      rw [← mul_assoc, hfac, hdef]
      ac_rfl

namespace Mechanism

/-- Independent releases on one dataset, with paired output. -/
def prod (M : Mechanism D Z n) (N : Mechanism D W n) : Mechanism D (Z × W) n where
  kernel := M.kernel ×ₖ N.kernel
  markov := inferInstance

theorem prod_apply (M : Mechanism D Z n) (N : Mechanism D W n)
    (S : Dataset D n) :
    (M.prod N).kernel S = (M.kernel S).prod (N.kernel S) := by
  rw [prod, Kernel.prod_apply]

/-! A nested product is the small finite-family interface used by concrete
    multi-coordinate releases.  The output association is explicit, so later
    callers do not need an ad hoc kernel construction. -/
def prod3 (M : Mechanism D Z n) (N : Mechanism D W n) (O : Mechanism D V n) :
    Mechanism D ((Z × W) × V) n := (M.prod N).prod O

theorem prod3_apply (M : Mechanism D Z n) (N : Mechanism D W n)
    (O : Mechanism D V n) (S : Dataset D n) :
    (M.prod3 N O).kernel S = ((M.kernel S).prod (N.kernel S)).prod (O.kernel S) := by
  rw [prod3, prod_apply, prod_apply]

end Mechanism

/-- The kernel product bridge specialized to two approximate-DP mechanisms
with the same dataset input. -/
theorem isApproxDP_mechanism_prod
    (M : Mechanism D Z n) (N : Mechanism D W n)
    {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hM : IsApproxDP M ε₁ δ₁) (hN : IsApproxDP N ε₂ δ₂) :
    IsApproxDP (M.prod N) (ε₁ + ε₂)
      (Real.exp ε₂ * δ₁ + δ₂) := by
  change IsApproxDPKernel (M.kernel ×ₖ N.kernel) Adjacent
    (ε₁ + ε₂) (Real.exp ε₂ * δ₁ + δ₂)
  exact isApproxDPKernel_prod M.kernel N.kernel hδ₁ hδ₂ hM hN

/-! A frequently used endpoint of the preceding theorem.  Keeping the
zero-defect specialization explicit avoids making every pure-DP product
caller carry the vacuous nonnegativity proofs and records that no additive
defect is introduced by the independent product. -/
theorem isApproxDP_mechanism_prod_pure
    (M : Mechanism D Z n) (N : Mechanism D W n)
    {ε₁ ε₂ : ℝ}
    (hM : IsApproxDP M ε₁ 0) (hN : IsApproxDP N ε₂ 0) :
    IsApproxDP (M.prod N) (ε₁ + ε₂) 0 := by
  simpa using
    (isApproxDP_mechanism_prod M N
      (hδ₁ := (show (0 : ℝ) ≤ 0 by rfl))
      (hδ₂ := (show (0 : ℝ) ≤ 0 by rfl)) hM hN)

/-- Three independent pure-DP releases on one dataset compose by a nested
    product.  This is the finite-family form needed by the first nontrivial
    joint histogram examples. -/
theorem isApproxDP_mechanism_prod3_pure
    (M : Mechanism D Z n) (N : Mechanism D W n) (O : Mechanism D V n)
    {ε₁ ε₂ ε₃ : ℝ}
    (hM : IsApproxDP M ε₁ 0) (hN : IsApproxDP N ε₂ 0)
    (hO : IsApproxDP O ε₃ 0) :
    IsApproxDP (M.prod3 N O) (ε₁ + ε₂ + ε₃) 0 := by
  have hMN : IsApproxDP (M.prod N) (ε₁ + ε₂) 0 :=
    isApproxDP_mechanism_prod_pure M N hM hN
  have hMNO : IsApproxDP ((M.prod N).prod O)
      ((ε₁ + ε₂) + ε₃) 0 :=
    isApproxDP_mechanism_prod_pure (M.prod N) O hMN hO
  simpa [Mechanism.prod3, add_assoc] using hMNO

/-- Adjacency of two blocks: exactly one block may change. -/
def BlockAdjacent (R₁ : D₁ → D₁ → Prop) (R₂ : D₂ → D₂ → Prop)
    (x y : D₁ × D₂) : Prop :=
  (R₁ x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ R₂ x.2 y.2)

theorem isApproxDPKernel_parallel
    (K : Kernel D₁ Z) (L : Kernel D₂ W)
    [IsMarkovKernel K] [IsMarkovKernel L]
    {R₁ : D₁ → D₁ → Prop} {R₂ : D₂ → D₂ → Prop}
    {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hK : IsApproxDPKernel K R₁ ε₁ δ₁)
    (hL : IsApproxDPKernel L R₂ ε₂ δ₂) :
    IsApproxDPKernel (K ∥ₖ L) (BlockAdjacent R₁ R₂)
      (max ε₁ ε₂) (max δ₁ δ₂) := by
  intro x y hxy A hA
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  change (R₁ x₁ y₁ ∧ x₂ = y₂) ∨ (x₁ = y₁ ∧ R₂ x₂ y₂) at hxy
  rcases hxy with ⟨hR, hsame⟩ | ⟨hsame, hR⟩
  · subst y₂
    rw [Kernel.parallelComp_apply, Kernel.parallelComp_apply]
    have hprod := prod_event_le_left (K x₁) (K y₁) (L x₂)
      (approxDPFactor ε₁) (approxDPDefect δ₁)
      (fun B hB => hK x₁ y₁ hR B hB) hA
    have hc : approxDPFactor ε₁ ≤ approxDPFactor (max ε₁ ε₂) := by
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_exp.mpr (le_max_left _ _)
    have hd : approxDPDefect δ₁ ≤ approxDPDefect (max δ₁ δ₂) :=
      approxDPDefect_mono (le_max_left _ _)
    exact hprod.trans <| add_le_add
      (by simpa only [mul_comm] using mul_le_mul_left hc ((K y₁).prod (L x₂) A)) hd
  · subst y₁
    rw [Kernel.parallelComp_apply, Kernel.parallelComp_apply]
    have hprod := prod_event_le_right (K x₁) (L x₂) (L y₂)
      (approxDPFactor ε₂) (approxDPDefect δ₂)
      (fun B hB => hL x₂ y₂ hR B hB) hA
    have hc : approxDPFactor ε₂ ≤ approxDPFactor (max ε₁ ε₂) := by
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    have hd : approxDPDefect δ₂ ≤ approxDPDefect (max δ₁ δ₂) :=
      approxDPDefect_mono (le_max_right _ _)
    exact hprod.trans <| add_le_add
      (by simpa only [mul_comm] using mul_le_mul_left hc ((K x₁).prod (L y₂) A)) hd

theorem isApproxDPKernel_parallel_dataset
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n m : ℕ}
    (M : Mechanism X Z n) (N : Mechanism Y W m)
    {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hM : IsApproxDP M ε₁ δ₁) (hN : IsApproxDP N ε₂ δ₂) :
    IsApproxDPKernel (M.kernel ∥ₖ N.kernel)
      (BlockAdjacent Adjacent Adjacent) (max ε₁ ε₂) (max δ₁ δ₂) := by
  apply isApproxDPKernel_parallel M.kernel N.kernel
  · exact hM
  · exact hN

/-! ### Adaptive parallel composition on disjoint blocks -/

/-- The first release sees only the first block; the second release sees the
second block and the complete first release. Both outputs are retained. -/
def adaptiveParallelKernel (K : Kernel D₁ Z) (A : Kernel (D₂ × Z) W) :
    Kernel (D₁ × D₂) (Z × W) :=
  (K.comap Prod.fst measurable_fst) ⊗ₖ
    A.comap (fun x => (x.1.2, x.2)) (by fun_prop)

instance adaptiveParallelKernel_isMarkov
    (K : Kernel D₁ Z) (A : Kernel (D₂ × Z) W)
    [IsMarkovKernel K] [IsMarkovKernel A] :
    IsMarkovKernel (adaptiveParallelKernel K A) := by
  unfold adaptiveParallelKernel
  infer_instance

theorem adaptiveParallelKernel_apply
    (K : Kernel D₁ Z) (A : Kernel (D₂ × Z) W)
    [IsMarkovKernel K] [IsMarkovKernel A] (x : D₁ × D₂)
    {B : Set (Z × W)} (hB : MeasurableSet B) :
    adaptiveParallelKernel K A x B =
      ∫⁻ z, A (x.2, z) (Prod.mk z ⁻¹' B) ∂K x.1 := by
  rw [adaptiveParallelKernel, Kernel.compProd_apply hB]
  rfl

/-- Adaptive use of deterministic disjoint blocks costs the maximum of the
two budgets, even when both additive defects are nonzero. No independence of
the released outputs or absolute continuity of their laws is required. -/
theorem isApproxDPKernel_adaptiveParallel
    (K : Kernel D₁ Z) (A : Kernel (D₂ × Z) W)
    [IsMarkovKernel K] [IsMarkovKernel A]
    {R₁ : D₁ → D₁ → Prop} {R₂ : D₂ → D₂ → Prop}
    {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hK : IsApproxDPKernel K R₁ ε₁ δ₁)
    (hA : ∀ z, IsApproxDPKernel
      (A.comap (fun x => (x, z)) (by fun_prop)) R₂ ε₂ δ₂) :
    IsApproxDPKernel (adaptiveParallelKernel K A) (BlockAdjacent R₁ R₂)
      (max ε₁ ε₂) (max δ₁ δ₂) := by
  have hK' := hK.mono (fun _ _ h => h) (le_max_left ε₁ ε₂) (le_max_left δ₁ δ₂)
  have hA' z := (hA z).mono (fun _ _ h => h)
    (le_max_right ε₁ ε₂) (le_max_right δ₁ δ₂)
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy B hB
  change (R₁ x₁ y₁ ∧ x₂ = y₂) ∨ (x₁ = y₁ ∧ R₂ x₂ y₂) at hxy
  rw [adaptiveParallelKernel_apply K A _ hB, adaptiveParallelKernel_apply K A _ hB]
  rcases hxy with ⟨hR, rfl⟩ | ⟨rfl, hR⟩
  · let φ : RandomizedTest Z :=
      { toFun := fun z => A (x₂, z) (Prod.mk z ⁻¹' B)
        measurable := Kernel.measurable_kernel_prodMk_left' hB x₂
        le_one := fun _ => prob_le_one }
    exact randomizedTest_rejection_le_of_event_le (K y₁) (K x₁)
      _ _ (hK' x₁ y₁ hR) φ
  · have hf : Measurable (fun z => A (y₂, z) (Prod.mk z ⁻¹' B)) :=
      Kernel.measurable_kernel_prodMk_left' hB y₂
    calc
      _ ≤ ∫⁻ z, approxDPFactor (max ε₁ ε₂) *
          A (y₂, z) (Prod.mk z ⁻¹' B) + approxDPDefect (max δ₁ δ₂) ∂K x₁ := by
        apply lintegral_mono
        intro z
        exact hA' z x₂ y₂ hR _ (measurable_prodMk_left hB)
      _ = _ := by
        rw [lintegral_add_left (hf.const_mul _), lintegral_const_mul _ hf,
          lintegral_const]
        simp

/-- Actual two-stage mechanism on a prefix and its disjoint suffix. This is
the privacy construction used by the compact DP estimators. -/
def adaptiveBlockMechanism {X : Type*} [MeasurableSpace X] {n₁ n₂ : ℕ}
    (M : Mechanism X Z n₁) (A : Kernel (Dataset X n₂ × Z) W)
    [IsMarkovKernel A] : Mechanism X (Z × W) (n₁ + n₂) where
  kernel := (adaptiveParallelKernel M.kernel A).comap
    (fun S => (fun i => S (i.castAdd n₂), fun i => S (i.natAdd n₁))) (by fun_prop)
  markov := inferInstance

theorem adaptiveBlockMechanism_apply
    {X : Type*} [MeasurableSpace X] {n₁ n₂ : ℕ}
    (M : Mechanism X Z n₁) (A : Kernel (Dataset X n₂ × Z) W)
    [IsMarkovKernel A] (S : Dataset X (n₁ + n₂))
    {B : Set (Z × W)} (hB : MeasurableSet B) :
    (adaptiveBlockMechanism M A).kernel S B =
      ∫⁻ z, A ((fun i => S (i.natAdd n₁)), z) (Prod.mk z ⁻¹' B)
        ∂M.kernel (fun i => S (i.castAdd n₂)) :=
  adaptiveParallelKernel_apply M.kernel A _ hB

theorem isApproxDP_adaptiveBlockMechanism
    {X : Type*} [MeasurableSpace X] {n₁ n₂ : ℕ}
    (M : Mechanism X Z n₁) (A : Kernel (Dataset X n₂ × Z) W)
    [IsMarkovKernel A] {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hM : IsApproxDP M ε₁ δ₁)
    (hA : ∀ z, IsApproxDP (mechanismAtHistory A z) ε₂ δ₂) :
    IsApproxDP (adaptiveBlockMechanism M A) (max ε₁ ε₂) (max δ₁ δ₂) := by
  intro S T hST B hB
  apply isApproxDPKernel_adaptiveParallel M.kernel A hM hA _ _ ?_ B hB
  exact adjacent_split_blocks hST

/-- Both stages may use the same original budget. The result includes zero
budgets and empty blocks, without charging a sequential-composition factor. -/
theorem isApproxDP_adaptiveBlockMechanism_sameBudget
    {X : Type*} [MeasurableSpace X] {n₁ n₂ : ℕ}
    (M : Mechanism X Z n₁) (A : Kernel (Dataset X n₂ × Z) W)
    [IsMarkovKernel A] {ε δ : ℝ}
    (hM : IsApproxDP M ε δ)
    (hA : ∀ z, IsApproxDP (mechanismAtHistory A z) ε δ) :
    IsApproxDP (adaptiveBlockMechanism M A) ε δ := by
  simpa only [max_self] using isApproxDP_adaptiveBlockMechanism M A hM hA

end FormalDP
