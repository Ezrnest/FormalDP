import FormalDP.PrivateStatistics.Risk.Minimax

/-!
# PrivateStatistics / Risk / ConstrainedMinimax

The minimax risk functional is independent of the particular privacy notion.
This file factors the infimum over estimator kernels through an explicit
feasibility predicate, so new candidate classes can reuse the same risk
interfaces without duplicating the infimum/supremum bookkeeping.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace FormalDP

variable {X Θ : Type*} [MeasurableSpace X] {n p : ℕ}

/-- Worst-case quadratic risk over an explicitly specified class of estimator
kernels.  The feasibility predicate is global in the data argument; the set
`T` only restricts where the risk is evaluated. -/
def constrainedMinimaxRisk
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (W : E p →L[ℝ] E p) (T : Set Θ) : ℝ≥0∞ :=
  ⨅ K : {K : EstimatorKernel X n p // feasible K},
    worstCaseQuadraticRisk P target K.val W T

/-- Every feasible estimator kernel bounds the constrained minimax risk. -/
theorem constrainedMinimaxRisk_le
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (K : EstimatorKernel X n p) (hK : feasible K)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    constrainedMinimaxRisk P target n feasible W T ≤
      worstCaseQuadraticRisk P target K W T :=
  iInf_le (fun K : {K : EstimatorKernel X n p // feasible K} =>
    worstCaseQuadraticRisk P target K.val W T) ⟨K, hK⟩

/-- A lower bound for every feasible candidate is equivalent to a lower bound
for the constrained minimax infimum. -/
theorem le_constrainedMinimaxRisk_iff
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (W : E p →L[ℝ] E p) (T : Set Θ) (c : ℝ≥0∞) :
    c ≤ constrainedMinimaxRisk P target n feasible W T ↔
      ∀ K : EstimatorKernel X n p, feasible K →
        c ≤ worstCaseQuadraticRisk P target K W T := by
  simp only [constrainedMinimaxRisk, le_iInf_iff, Subtype.forall]

/-- Enlarging the feasible class can only decrease the constrained minimax
risk.  The implication is oriented from the smaller class to the larger one. -/
theorem constrainedMinimaxRisk_antitone_feasible
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    {feasible₁ feasible₂ : EstimatorKernel X n p → Prop}
    (hfeasible : ∀ K, feasible₁ K → feasible₂ K)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    constrainedMinimaxRisk P target n feasible₂ W T ≤
      constrainedMinimaxRisk P target n feasible₁ W T := by
  apply le_iInf
  intro K
  exact constrainedMinimaxRisk_le P target n feasible₂ K.val
    (hfeasible K.val K.property) W T

/-- Restricting the parameter representation changes only the displayed risk
set; the candidate predicate continues to quantify over the full estimator
kernel. -/
theorem constrainedMinimaxRisk_subtype
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (W : E p →L[ℝ] E p) {U T : Set Θ} (hT : T ⊆ U) :
    constrainedMinimaxRisk (fun t : U => P t.val) (fun t : U => target t.val)
      n feasible W {t : U | t.val ∈ T} =
      constrainedMinimaxRisk P target n feasible W T := by
  unfold constrainedMinimaxRisk
  congr 1
  funext K
  apply worstCaseQuadraticRisk_subtype P target K.val W hT

/-- The generic minimax risk is monotone in the parameter set. -/
theorem constrainedMinimaxRisk_mono_set
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (W : E p →L[ℝ] E p) {S T : Set Θ} (hST : S ⊆ T) :
    constrainedMinimaxRisk P target n feasible W S ≤
      constrainedMinimaxRisk P target n feasible W T := by
  apply iInf_mono
  intro K
  apply worstCaseQuadraticRisk_mono_set P target K.val W hST

/-- Pointwise equality of the observation laws on the risk set is enough for
the generic minimax value; feasibility is still imposed globally. -/
theorem constrainedMinimaxRisk_congr_law
    {P Q : Θ → Measure X} (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (W : E p →L[ℝ] E p) (T : Set Θ) (h : Set.EqOn P Q T) :
    constrainedMinimaxRisk P target n feasible W T =
      constrainedMinimaxRisk Q target n feasible W T := by
  unfold constrainedMinimaxRisk worstCaseQuadraticRisk
  apply iInf_congr
  intro K
  apply iSup_congr
  intro θ
  unfold iidQuadraticRisk
  rw [h θ.property]

/-- If the feasible class is closed under a measurable readout, every private
mechanism/readout pair gives an upper bound for the generic minimax value. -/
theorem constrainedMinimaxRisk_le_mechanism
    {Z : Type*} [MeasurableSpace Z]
    (P : Θ → Measure X) (target : Θ → E p)
    (feasible : EstimatorKernel X n p → Prop)
    (M : Mechanism X Z n) (a : Z → E p) (ha : Measurable a)
    (hM : feasible (M.postprocess a ha))
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    constrainedMinimaxRisk P target n feasible W T ≤
      mechanismWorstCaseRisk P target M a W T := by
  rw [← worstCaseQuadraticRisk_postprocess P target M a ha W T]
  exact constrainedMinimaxRisk_le P target n feasible (M.postprocess a ha)
    hM W T

/-- When the feasible class is closed under measurable Euclidean readouts,
optimizing over mechanisms followed by readouts is exactly the generic
estimator-kernel minimax value. -/
theorem constrainedMinimaxRisk_eq_readout_inf
    (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (feasible : EstimatorKernel X n p → Prop)
    (hpost : ∀ (K : EstimatorKernel X n p) (a : E p → E p),
      feasible K → ∀ (ha : Measurable a), feasible (K.postprocess a ha))
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    constrainedMinimaxRisk P target n feasible W T =
      ⨅ M : {M : EstimatorKernel X n p // feasible M},
        ⨅ a : {a : E p → E p // Measurable a},
          mechanismWorstCaseRisk P target M.val a.val W T := by
  apply le_antisymm
  · apply le_iInf
    intro M
    apply le_iInf
    intro a
    exact constrainedMinimaxRisk_le_mechanism P target feasible M.val a.val
      a.property (hpost M.val a.val M.property a.property) W T
  · apply le_iInf
    intro K
    exact iInf_le_of_le K (iInf_le_of_le ⟨id, measurable_id⟩ le_rfl)

/-- The original zCDP minimax functional is the constrained functional with
the zCDP candidate predicate. -/
theorem privateMinimaxRisk_eq_constrainedMinimaxRisk
    (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) :
    privateMinimaxRisk P target n ρ W T =
      constrainedMinimaxRisk P target n (fun K => IsZCDP K ρ) W T := rfl

end FormalDP
