import FormalDP.PrivateStatistics.DPCountProfileLimit
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease
import FormalDP.Statistics.Models.Categorical.Regularity

/-!
# The binary representation bridge

The conditional count construction uses `Bool`, whereas the categorical
Bernoulli experiment uses `Option (Fin 1)`.  This file identifies the two
finite measurable sample spaces and transports the actual iid experiment
through that identification.  It deliberately contains no application-level
mean statistic or final endpoint theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace FormalDP

/-! ## Finite measurable representation -/

def boolOptionFinOneEquiv : Bool ≃ᵐ Option (Fin 1) where
  toEquiv :=
    { toFun := fun b => if b then some 0 else none
      invFun := fun a => match a with
        | none => false
        | some _ => true
      left_inv := by
        intro b
        cases b <;> rfl
      right_inv := by
        intro a
        cases a with
        | none => rfl
        | some i => fin_cases i; rfl }
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

@[simp] theorem boolOptionFinOneEquiv_false :
    boolOptionFinOneEquiv false = none := rfl

@[simp] theorem boolOptionFinOneEquiv_true :
    boolOptionFinOneEquiv true = some (0 : Fin 1) := rfl

@[simp] theorem boolOptionFinOneEquiv_symm_none :
    boolOptionFinOneEquiv.symm none = false := rfl

@[simp] theorem boolOptionFinOneEquiv_symm_some (i : Fin 1) :
    boolOptionFinOneEquiv.symm (some i) = true := by
  fin_cases i
  rfl

/-! ## The closed categorical Bernoulli law -/

/-- The closed one-dimensional categorical parameter with success mass `p`. -/
def dpBernoulliClosedParameter (p : Set.Ioo (0 : ℝ) 1) :
    ClosedCategoricalParameter 1 :=
  ⟨WithLp.toLp 2 (fun _ => p.val),
    (fun _ => p.property.1.le), by simpa using p.property.2.le⟩

@[simp] theorem dpBernoulliClosedParameter_coordinate
    (p : Set.Ioo (0 : ℝ) 1) :
    (dpBernoulliClosedParameter p).val 0 = p.val := rfl

theorem dpBernoulliProbability_map_boolOptionFinOneEquiv
    (p : Set.Ioo (0 : ℝ) 1) :
    (dpBernoulliProbability p).map boolOptionFinOneEquiv =
      closedCategoricalLaw (dpBernoulliClosedParameter p) := by
  classical
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply boolOptionFinOneEquiv.measurable
    (measurableSet_singleton a), closedCategoricalLaw_singleton]
  cases a with
  | none =>
      simp [dpBernoulliProbability, boolOptionFinOneEquiv,
        dpBernoulliClosedParameter, categoricalWeight, Set.mem_preimage,
        unitInterval.toNNReal, unitInterval.symm]
      exact (ENNReal.ofReal_eq_coe_nnreal
        (sub_nonneg.mpr p.property.2.le)).symm
  | some i =>
      fin_cases i
      simp [dpBernoulliProbability, boolOptionFinOneEquiv,
        dpBernoulliClosedParameter, categoricalWeight, Set.mem_preimage,
        unitInterval.toNNReal]
      exact (ENNReal.ofReal_eq_coe_nnreal p.property.1.le).symm

theorem closedCategoricalLaw_map_boolOptionFinOneEquiv_symm
    (p : Set.Ioo (0 : ℝ) 1) :
    (closedCategoricalLaw (dpBernoulliClosedParameter p)).map
        boolOptionFinOneEquiv.symm = dpBernoulliProbability p := by
  rw [← dpBernoulliProbability_map_boolOptionFinOneEquiv]
  exact MeasurableEquiv.map_symm_map boolOptionFinOneEquiv

/-! ## iid experiments and generic private mechanisms -/

theorem iidLaw_map_boolOptionFinOneEquiv
    (p : Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (iidLaw (dpBernoulliProbability p) n).map
        (fun S i => boolOptionFinOneEquiv (S i)) =
      iidLaw (closedCategoricalLaw (dpBernoulliClosedParameter p)) n := by
  calc
    _ = iidLaw ((dpBernoulliProbability p).map boolOptionFinOneEquiv) n :=
      iidLaw_map (dpBernoulliProbability p) n boolOptionFinOneEquiv
        boolOptionFinOneEquiv.measurable
    _ = _ := by rw [dpBernoulliProbability_map_boolOptionFinOneEquiv]

theorem mapRecords_isApproxDP_boolOptionFinOneEquiv
    {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (M : Mechanism (Option (Fin 1)) Z n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    IsApproxDP
      (M.mapRecords boolOptionFinOneEquiv boolOptionFinOneEquiv.measurable)
      ε δ := by
  exact Mechanism.mapRecords_isApproxDP M boolOptionFinOneEquiv
    boolOptionFinOneEquiv.measurable hε hδ hM

theorem mapRecords_iidLaw_kernel_eq_boolOptionFinOneEquiv
    {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (M : Mechanism (Option (Fin 1)) Z n) (p : Set.Ioo (0 : ℝ) 1) :
    (M.mapRecords boolOptionFinOneEquiv boolOptionFinOneEquiv.measurable).kernel ∘ₘ
        iidLaw (dpBernoulliProbability p) n =
      M.kernel ∘ₘ iidLaw (closedCategoricalLaw (dpBernoulliClosedParameter p)) n := by
  rw [Mechanism.mapRecords_iidLaw,
    dpBernoulliProbability_map_boolOptionFinOneEquiv]

theorem mechanismRisk_mapRecords_iidLaw_eq_boolOptionFinOneEquiv
    {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (M : Mechanism (Option (Fin 1)) Z n) (p : Set.Ioo (0 : ℝ) 1)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk
        (M.mapRecords boolOptionFinOneEquiv boolOptionFinOneEquiv.measurable)
        (iidLaw (dpBernoulliProbability p) n) loss =
      mechanismRisk M (iidLaw (closedCategoricalLaw (dpBernoulliClosedParameter p)) n)
        loss := by
  calc
    mechanismRisk
        (M.mapRecords boolOptionFinOneEquiv boolOptionFinOneEquiv.measurable)
        (iidLaw (dpBernoulliProbability p) n) loss =
      ∫⁻ z, loss z ∂((M.mapRecords boolOptionFinOneEquiv
        boolOptionFinOneEquiv.measurable).kernel ∘ₘ
        iidLaw (dpBernoulliProbability p) n) :=
      mechanismRisk_iidOutputLaw _ _ loss hloss
    _ = ∫⁻ z, loss z ∂(M.kernel ∘ₘ
        iidLaw (closedCategoricalLaw (dpBernoulliClosedParameter p)) n) := by
      rw [mapRecords_iidLaw_kernel_eq_boolOptionFinOneEquiv]
    _ = mechanismRisk M
        (iidLaw (closedCategoricalLaw (dpBernoulliClosedParameter p)) n) loss :=
      (mechanismRisk_iidOutputLaw _ _ loss hloss).symm

/-! The reverse direction feeds a Bool count mechanism to a categorical law. -/

theorem mapRecords_isApproxDP_bool_to_option
    {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (M : Mechanism Bool Z n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    IsApproxDP
      (M.mapRecords boolOptionFinOneEquiv.symm
        boolOptionFinOneEquiv.symm.measurable)
      ε δ := by
  exact Mechanism.mapRecords_isApproxDP M boolOptionFinOneEquiv.symm
    boolOptionFinOneEquiv.symm.measurable hε hδ hM

theorem mapRecords_iidLaw_kernel_eq_bool_to_option
    {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (M : Mechanism Bool Z n) (p : Set.Ioo (0 : ℝ) 1) :
    (M.mapRecords boolOptionFinOneEquiv.symm
      boolOptionFinOneEquiv.symm.measurable).kernel ∘ₘ
        iidLaw (closedCategoricalLaw (dpBernoulliClosedParameter p)) n =
      M.kernel ∘ₘ iidLaw (dpBernoulliProbability p) n := by
  rw [Mechanism.mapRecords_iidLaw,
    closedCategoricalLaw_map_boolOptionFinOneEquiv_symm]

theorem mechanismRisk_mapRecords_iidLaw_eq_bool_to_option
    {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (M : Mechanism Bool Z n) (p : Set.Ioo (0 : ℝ) 1)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk
        (M.mapRecords boolOptionFinOneEquiv.symm
          boolOptionFinOneEquiv.symm.measurable)
        (iidLaw (closedCategoricalLaw (dpBernoulliClosedParameter p)) n)
        loss =
      mechanismRisk M (iidLaw (dpBernoulliProbability p) n) loss := by
  calc
    mechanismRisk
        (M.mapRecords boolOptionFinOneEquiv.symm
          boolOptionFinOneEquiv.symm.measurable)
        (iidLaw (closedCategoricalLaw (dpBernoulliClosedParameter p)) n)
        loss =
      ∫⁻ z, loss z ∂((M.mapRecords boolOptionFinOneEquiv.symm
        boolOptionFinOneEquiv.symm.measurable).kernel ∘ₘ
        iidLaw (closedCategoricalLaw (dpBernoulliClosedParameter p)) n) :=
      mechanismRisk_iidOutputLaw _ _ loss hloss
    _ = ∫⁻ z, loss z ∂(M.kernel ∘ₘ
        iidLaw (dpBernoulliProbability p) n) := by
      rw [mapRecords_iidLaw_kernel_eq_bool_to_option]
    _ = mechanismRisk M (iidLaw (dpBernoulliProbability p) n) loss :=
      (mechanismRisk_iidOutputLaw _ _ loss hloss).symm

end FormalDP
