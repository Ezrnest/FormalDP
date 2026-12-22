import FormalDP.Privacy.ApproximateDP
import FormalDP.Privacy.ZCDP

/-!
# Privacy / separation of approximate DP and zCDP

The unnumbered counterexample in DP manuscript S7 releases the complete
dataset with probability `δ` and otherwise releases a distinct fixed symbol.
Its actual kernel is `(0, δ)`-DP, whereas every ordered adjacent pair has
infinite Rényi divergence at every order greater than one when `δ > 0`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- Complete disclosure with probability `δ`; `Sum.inl ()` is the fixed symbol. -/
def disclosureKernel (δ : ℝ) : Kernel (Dataset X n) (Unit ⊕ Dataset X n) where
  toFun S := ENNReal.ofReal δ • (Measure.dirac (Sum.inr S) : Measure (Unit ⊕ Dataset X n)) +
    ENNReal.ofReal (1 - δ) • (Measure.dirac (Sum.inl ()) : Measure (Unit ⊕ Dataset X n))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    change Measurable (fun S => (ENNReal.ofReal δ • (Measure.dirac (Sum.inr S) : Measure (Unit ⊕ Dataset X n)) + ENNReal.ofReal (1 - δ) • (Measure.dirac (Sum.inl ()) : Measure (Unit ⊕ Dataset X n))) A)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (measurable_const.mul ((Kernel.deterministic Sum.inr measurable_inr).measurable_coe hA)).add measurable_const

theorem disclosureKernel_isMarkov (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    IsMarkovKernel (disclosureKernel (X := X) (n := n) δ) where
  isProbabilityMeasure S := by
    constructor
    change (ENNReal.ofReal δ • (Measure.dirac (Sum.inr S) : Measure (Unit ⊕ Dataset X n)) +
      ENNReal.ofReal (1 - δ) • (Measure.dirac (Sum.inl ()) : Measure (Unit ⊕ Dataset X n))) univ = 1
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hδ (sub_nonneg.mpr hδ')]
    simp

/-- The manuscript's actual data-disclosure mechanism. -/
def disclosureMechanism (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    Mechanism X (Unit ⊕ Dataset X n) n where
  kernel := disclosureKernel δ
  markov := disclosureKernel_isMarkov δ hδ hδ'

/-- The additive defect alone pays for the disclosure branch, for all events. -/
theorem disclosureMechanism_isApproxDP (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    IsApproxDP (disclosureMechanism (X := X) (n := n) δ hδ hδ') 0 δ := by
  intro S T _ A hA
  change (ENNReal.ofReal δ • (Measure.dirac (Sum.inr S) : Measure (Unit ⊕ Dataset X n)) +
    ENNReal.ofReal (1 - δ) • (Measure.dirac (Sum.inl ()) : Measure (Unit ⊕ Dataset X n))) A ≤
    approxDPFactor 0 * (ENNReal.ofReal δ • (Measure.dirac (Sum.inr T) : Measure (Unit ⊕ Dataset X n)) +
      ENNReal.ofReal (1 - δ) • (Measure.dirac (Sum.inl ()) : Measure (Unit ⊕ Dataset X n))) A + approxDPDefect δ
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    approxDPFactor, Real.exp_zero, ENNReal.ofReal_one, one_mul, approxDPDefect]
  have hs : ENNReal.ofReal δ * (Measure.dirac (Sum.inr S) : Measure (Unit ⊕ Dataset X n)) A ≤ ENNReal.ofReal δ := by
    simpa [mul_comm] using mul_le_mul_left (prob_le_one (μ := (Measure.dirac (Sum.inr S) : Measure (Unit ⊕ Dataset X n))) (s := A))
      (ENNReal.ofReal δ)
  calc
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) * (Measure.dirac (Sum.inl ()) : Measure (Unit ⊕ Dataset X n)) A :=
      add_le_add hs le_rfl
    _ = ENNReal.ofReal (1 - δ) * (Measure.dirac (Sum.inl ()) : Measure (Unit ⊕ Dataset X n)) A + ENNReal.ofReal δ := add_comm _ _
    _ ≤ _ := add_le_add (le_add_left le_rfl) le_rfl

/-- Different disclosed datasets give an event of positive versus zero mass. -/
theorem disclosureKernel_not_absolutelyContinuous [MeasurableSingletonClass X]
    {δ : ℝ} (hδ : 0 < δ) (S T : Dataset X n) (hST : S ≠ T) :
    ¬ disclosureKernel δ S ≪ disclosureKernel δ T := by
  intro hac
  have hA : MeasurableSet ({Sum.inr S} : Set (Unit ⊕ Dataset X n)) := by
    simpa only [image_singleton] using (measurableSet_singleton S).inr_image (α := Unit)
  have hz : disclosureKernel δ T {Sum.inr S} = 0 := by
    change (ENNReal.ofReal δ • (Measure.dirac (Sum.inr T) : Measure (Unit ⊕ Dataset X n)) +
      ENNReal.ofReal (1 - δ) • (Measure.dirac (Sum.inl ()) : Measure (Unit ⊕ Dataset X n))) {Sum.inr S} = 0
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
    simp [Ne.symm hST]
  have hp : disclosureKernel δ S {Sum.inr S} = ENNReal.ofReal δ := by
    change (ENNReal.ofReal δ • (Measure.dirac (Sum.inr S) : Measure (Unit ⊕ Dataset X n)) +
      ENNReal.ofReal (1 - δ) • (Measure.dirac (Sum.inl ()) : Measure (Unit ⊕ Dataset X n))) {Sum.inr S} = _
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
    simp
  have := hac hz
  rw [hp] at this
  exact (ENNReal.ofReal_pos.mpr hδ).ne' this

/-- Every Rényi order in the zCDP definition diverges on the adjacent pair. -/
theorem disclosureKernel_renyiDivergence [MeasurableSingletonClass X]
    {δ : ℝ} (hδ : 0 < δ) (S T : Dataset X n) (hST : S ≠ T) (a : RenyiOrder) :
    renyiDivergence a (disclosureKernel δ S) (disclosureKernel δ T) = ⊤ :=
  renyiDivergence_of_not_ac _ _ _ (disclosureKernel_not_absolutelyContinuous hδ S T hST)

/-- No finite zCDP budget exists when an adjacent pair exists and `δ > 0`. -/
theorem disclosureMechanism_not_isZCDP [MeasurableSingletonClass X]
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (S T : Dataset X n)
    (hST : Adjacent S T) (ρ : ℝ) :
    ¬ IsZCDP (disclosureMechanism (X := X) (n := n) δ hδ.le hδ') ρ := by
  intro h
  exact disclosureKernel_not_absolutelyContinuous hδ S T (adjacent_ne hST)
    (h.absolutelyContinuous _ S T hST)

end FormalDP
