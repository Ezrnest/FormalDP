import FormalDP.Statistics.Decision.MinimaxBayes
import FormalDP.Statistics.Decision.QuadraticRisk
import FormalDP.Probability.RecordMap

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

/-- The estimator is chosen before the true parameter ranges over the local set. -/
def worstCaseQuadraticRisk (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) (T : Set Θ) : ℝ≥0∞ :=
  ⨆ θ : T, iidQuadraticRisk P target K W θ.val

theorem le_worstCaseQuadraticRisk (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) (T : Set Θ)
    (θ : Θ) (hθ : θ ∈ T) :
    iidQuadraticRisk P target K W θ ≤ worstCaseQuadraticRisk P target K W T :=
  le_iSup (fun θ : T => iidQuadraticRisk P target K W θ.val) ⟨θ, hθ⟩

theorem worstCaseQuadraticRisk_mono_set (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) {S T : Set Θ} (hST : S ⊆ T) :
    worstCaseQuadraticRisk P target K W S ≤ worstCaseQuadraticRisk P target K W T := by
  apply iSup_le
  intro θ
  exact le_worstCaseQuadraticRisk P target K W T θ.val (hST θ.property)

/-- Restricting the parameter representation to a domain containing the entire
risk window preserves the actual supremum. -/
theorem worstCaseQuadraticRisk_subtype (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) {U T : Set Θ} (hT : T ⊆ U) :
    worstCaseQuadraticRisk (fun t : U => P t.val) (fun t : U => target t.val)
      K W {t : U | t.val ∈ T} = worstCaseQuadraticRisk P target K W T := by
  apply le_antisymm
  · apply iSup_le
    intro t
    exact le_worstCaseQuadraticRisk P target K W T t.val.val t.property
  · apply iSup_le
    intro t
    exact le_worstCaseQuadraticRisk (fun t : U => P t.val) (fun t : U => target t.val)
      K W {t : U | t.val ∈ T} ⟨t.val, hT t.property⟩ t.property

/-- An exact parameter reduction preserves every estimator's extended risk.
Only the risk set is reparametrized; the original dataset space is unchanged. -/
theorem worstCaseQuadraticRisk_image_reparam
    {X Θ Ξ : Type*} [MeasurableSpace X] {n d : ℕ}
    (P : Ξ → Measure X) (target : Ξ → E d) (f : Θ → Ξ)
    (K : EstimatorKernel X n d) (W : E d →L[ℝ] E d) (T : Set Θ) :
    worstCaseQuadraticRisk (P ∘ f) (target ∘ f) K W T =
      worstCaseQuadraticRisk P target K W (f '' T) := by
  simp only [worstCaseQuadraticRisk, iSup_subtype, iSup_image,
    iidQuadraticRisk, Function.comp_apply]

theorem worstCaseQuadraticRisk_add_le (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W V : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) (hV : PositiveSemidefinite V) (T : Set Θ) :
    worstCaseQuadraticRisk P target K (W + V) T ≤
      worstCaseQuadraticRisk P target K W T + worstCaseQuadraticRisk P target K V T := by
  apply iSup_le
  intro θ
  change quadraticRisk K _ (W + V) _ ≤ _
  rw [quadraticRisk_add K _ W V hW hV]
  exact add_le_add (le_iSup (fun θ : T => iidQuadraticRisk P target K W θ.val) θ)
    (le_iSup (fun θ : T => iidQuadraticRisk P target K V θ.val) θ)

variable {Z : Type*} [MeasurableSpace Z]

/-- Worst risk for a mechanism followed by one measurable, parameter-independent estimator. -/
def mechanismWorstCaseRisk (P : Θ → Measure X) (target : Θ → E p)
    (M : Mechanism X Z n) (a : Z → E p) (W : E p →L[ℝ] E p) (T : Set Θ) : ℝ≥0∞ :=
  ⨆ θ : T, mechanismRisk M (iidLaw (P θ.val) n) (fun z => quadraticLoss W (target θ.val) (a z))

theorem worstCaseQuadraticRisk_postprocess (P : Θ → Measure X) (target : Θ → E p)
    (M : Mechanism X Z n) (a : Z → E p) (ha : Measurable a)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    worstCaseQuadraticRisk P target (M.postprocess a ha) W T =
      mechanismWorstCaseRisk P target M a W T := by
  unfold worstCaseQuadraticRisk mechanismWorstCaseRisk iidQuadraticRisk
  congr 1
  funext θ
  exact quadraticRisk_postprocess M a ha _ W _

/-- Identity readout recovers the reverse representation without extra privacy hypotheses. -/
theorem mechanismWorstCaseRisk_id (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p) (T : Set Θ) :
    mechanismWorstCaseRisk P target K id W T = worstCaseQuadraticRisk P target K W T := rfl

/-- The Bayes risk under the actual iid experiment is bounded by the defined local worst risk. -/
theorem bayesRisk_le_worstCaseQuadraticRisk [MeasurableSpace Θ] (P : Θ → Measure X) (target : Θ → E p)
    {n : ℕ} (K : EstimatorKernel X n p) (W : E p →L[ℝ] E p)
    {π : Measure Θ} [IsProbabilityMeasure π] {T : Set Θ} (hT : ∀ᵐ θ ∂π, θ ∈ T) :
    (∫⁻ θ, iidQuadraticRisk P target K W θ ∂π) ≤ worstCaseQuadraticRisk P target K W T :=
  lintegral_le_local_iSup _ hT

/-- Worst-case quadratic risk over an explicitly specified class of estimator
kernels.  The feasibility predicate is global in the data argument; the set
`T` only restricts where the risk is evaluated. -/
def constrainedMinimaxRisk
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (W : E p →L[ℝ] E p) (T : Set Θ) : ℝ≥0∞ :=
  Minimax.value (fun (K : {K : EstimatorKernel X n p // feasible K}) (θ : T) =>
    iidQuadraticRisk P target K.val W θ.val)

/-- Every feasible estimator kernel bounds the constrained minimax risk. -/
theorem constrainedMinimaxRisk_le
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (K : EstimatorKernel X n p) (hK : feasible K)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    constrainedMinimaxRisk P target n feasible W T ≤
      worstCaseQuadraticRisk P target K W T :=
  Minimax.value_le (fun (M : {M // feasible M}) (θ : T) =>
    iidQuadraticRisk P target M.val W θ.val) ⟨K, hK⟩

/-- A lower bound for every feasible candidate is equivalent to a lower bound
for the constrained minimax infimum. -/
theorem le_constrainedMinimaxRisk_iff
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (W : E p →L[ℝ] E p) (T : Set Θ) (c : ℝ≥0∞) :
    c ≤ constrainedMinimaxRisk P target n feasible W T ↔
      ∀ K : EstimatorKernel X n p, feasible K →
        c ≤ worstCaseQuadraticRisk P target K W T := by
  rw [constrainedMinimaxRisk, Minimax.le_value_iff, Subtype.forall]
  rfl

/-- Enlarging the feasible class can only decrease the constrained minimax
risk.  The implication is oriented from the smaller class to the larger one. -/
theorem constrainedMinimaxRisk_antitone_feasible
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    {feasible₁ feasible₂ : EstimatorKernel X n p → Prop}
    (hfeasible : ∀ K, feasible₁ K → feasible₂ K)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    constrainedMinimaxRisk P target n feasible₂ W T ≤
      constrainedMinimaxRisk P target n feasible₁ W T :=
  Minimax.compare_same _ _ (fun K => ⟨K.val, hfeasible K.val K.property⟩) fun _ _ => le_rfl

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
  exact iInf_congr fun K => worstCaseQuadraticRisk_subtype P target K.val W hT

/-- The generic minimax risk is monotone in the parameter set. -/
theorem constrainedMinimaxRisk_mono_set
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (W : E p →L[ℝ] E p) {S T : Set Θ} (hST : S ⊆ T) :
    constrainedMinimaxRisk P target n feasible W S ≤
      constrainedMinimaxRisk P target n feasible W T :=
  Minimax.compare _ _ id fun _ θ => ⟨⟨θ.val, hST θ.property⟩, le_rfl⟩

/-- Pointwise equality of the observation laws on the risk set is enough for
the generic minimax value; feasibility is still imposed globally. -/
theorem constrainedMinimaxRisk_congr_law
    {P Q : Θ → Measure X} (target : Θ → E p) (n : ℕ)
    (feasible : EstimatorKernel X n p → Prop)
    (W : E p →L[ℝ] E p) (T : Set Θ) (h : Set.EqOn P Q T) :
    constrainedMinimaxRisk P target n feasible W T =
      constrainedMinimaxRisk Q target n feasible W T := by
  unfold constrainedMinimaxRisk
  apply congrArg Minimax.value
  funext K θ
  simp only [iidQuadraticRisk, h θ.property]

/-- If the feasible class is closed under a measurable readout, every private
mechanism/readout pair gives an upper bound for the generic minimax value. -/
theorem constrainedMinimaxRisk_le_mechanism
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

/-- Exact parameter reductions preserve the global feasible class. -/
theorem constrainedMinimaxRisk_image_reparam {Ξ : Type*}
    (P : Ξ → Measure X) (target : Ξ → E p) (f : Θ → Ξ)
    (n : ℕ) (feasible : EstimatorKernel X n p → Prop)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    constrainedMinimaxRisk (P ∘ f) (target ∘ f) n feasible W T =
      constrainedMinimaxRisk P target n feasible W (f '' T) :=
  iInf_congr fun K => worstCaseQuadraticRisk_image_reparam P target f K.val W T

variable {Y Ξ : Type*} [MeasurableSpace Y] {d : ℕ}
open ProbabilityTheory

/-- Pointwise loss domination survives record embedding and output processing. -/
theorem quadraticRisk_mapRecords_postprocess_le
    (K : EstimatorKernel X n p) (Q : Measure Y) [IsProbabilityMeasure Q]
    (f : Y → X) (hf : Measurable f) (F : E p → E d) (hF : Measurable F)
    (W : E d →L[ℝ] E d) (V : E p →L[ℝ] E p) (θ : E d) (η : E p) (c : ℝ≥0∞)
    (hloss : ∀ z, c * quadraticLoss W θ (F z) ≤ quadraticLoss V η z) :
    c * quadraticRisk ((K.mapRecords f hf).postprocess F hF) (iidLaw Q n) W θ ≤
      quadraticRisk K (iidLaw (Q.map f) n) V η := by
  rw [quadraticRisk_postprocess, mechanismRisk_iidOutputLaw _ _ (fun z => quadraticLoss W θ (F z))
    ((measurable_quadraticLoss W θ).comp hF)]
  rw [quadraticRisk, mechanismRisk_iidOutputLaw K (Q.map f) (quadraticLoss V η)
    (measurable_quadraticLoss V η)]
  change c * (∫⁻ z, quadraticLoss W θ (F z) ∂((K.mapRecords f hf).kernel ∘ₘ iidLaw Q n)) ≤ _
  rw [K.mapRecords_iidLaw Q f hf, ← lintegral_const_mul c (show Measurable (fun z => quadraticLoss W θ (F z)) from
      (measurable_quadraticLoss W θ).comp hF)]
  exact lintegral_mono hloss

/-- One record transformation and one readout work for the entire submodel.
The two experiments may even impose different global constraints. -/
theorem constrainedMinimaxRisk_embedding_le
    (P : Θ → Measure X) (Q : Ξ → Measure Y) [∀ ξ, IsProbabilityMeasure (Q ξ)]
    (target : Θ → E p) (localTarget : Ξ → E d)
    (e : Ξ → Θ) (f : Y → X) (hf : Measurable f)
    (hlaw : ∀ ξ, (Q ξ).map f = P (e ξ))
    (F : E p → E d) (hF : Measurable F)
    (W : E d →L[ℝ] E d) (V : E p →L[ℝ] E p)
    (S : Set Ξ) (T : Set Θ) (hset : ∀ ξ ∈ S, e ξ ∈ T)
    (c : ℝ≥0∞) (hloss : ∀ ξ ∈ S, ∀ z,
      c * quadraticLoss W (localTarget ξ) (F z) ≤ quadraticLoss V (target (e ξ)) z)
    (n : ℕ) (feasible : EstimatorKernel X n p → Prop)
    (localFeasible : EstimatorKernel Y n d → Prop)
    (hmap : ∀ K, feasible K → localFeasible ((K.mapRecords f hf).postprocess F hF)) :
    c * constrainedMinimaxRisk Q localTarget n localFeasible W S ≤
      constrainedMinimaxRisk P target n feasible V T := by
  refine Minimax.mul_compare _ _ c
    (fun K => ⟨_, hmap K.val K.property⟩) fun K ξ => ⟨⟨e ξ.val, hset ξ.val ξ.property⟩, ?_⟩
  have hr := quadraticRisk_mapRecords_postprocess_le K.val (Q ξ.val) f hf F hF W V
    (localTarget ξ.val) (target (e ξ.val)) c (hloss ξ.val ξ.property)
  rw [hlaw] at hr
  exact hr

end FormalDP
end
