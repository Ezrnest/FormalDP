import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.PrivateStatistics.Risk.ConstrainedMinimax
import FormalDP.Privacy.ApproximateDP
import FormalDP.Probability.WeakConvergence
import FormalDP.Privacy.RelationZCDP

/-!
# Minimax risk under central approximate differential privacy

The risk functional is the same extended quadratic risk used by the zCDP
interface.  Only the globally quantified privacy predicate changes; the
parameter set continues to restrict risk and never the privacy condition.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP

variable {X Θ Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n p : ℕ}

/-! A mechanism may have an arbitrary output space, while the minimax class
uses estimator kernels with values in the target space.  Postprocessing gives
an exact DP-preserving representation, including equality of every measurable
nonnegative risk. -/

theorem exists_approxDP_estimatorKernel_representation
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (a : Z → E p) (ha : Measurable a) :
    ∃ K : EstimatorKernel X n p, IsApproxDP K ε δ ∧
      (∀ S, K.kernel S = (M.kernel S).map a) ∧
      ∀ (P : Measure (Dataset X n)) (loss : E p → ℝ≥0∞), Measurable loss →
        mechanismRisk K P loss = mechanismRisk M P (loss ∘ a) := by
  refine ⟨M.postprocess a ha, hM.postprocess M a ha,
    M.postprocess_apply a ha, ?_⟩
  intro P loss hloss
  exact mechanismRisk_postprocess M a ha P loss hloss

/-- Nonnegative budgets make the approximate-DP estimator class inhabited by
the constant zero release. -/
theorem nonempty_approxDPMinimaxClass (X : Type*) [MeasurableSpace X]
    (n p : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    Nonempty {K : EstimatorKernel X n p // IsApproxDP K ε δ} := by
  refine ⟨⟨Mechanism.deterministic (fun _ : Dataset X n => (0 : E p)) measurable_const, ?_⟩⟩
  exact isApproxDP_constant (X := X) (Z := E p) 0 ε δ hε hδ

/-- Optimize worst-case quadratic risk over all estimator kernels satisfying
the event-wise `(ε, δ)` constraint on every adjacent record pair. -/
def approxDPMinimaxRisk (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ε δ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) : ℝ≥0∞ :=
  constrainedMinimaxRisk P target n (fun K => IsApproxDP K ε δ) W T

/-- Only laws on the risk set affect the approximate-DP minimax value;
the privacy constraint still ranges over every adjacent dataset pair. -/
theorem approxDPMinimaxRisk_congr_law {P Q : Θ → Measure X} (target : Θ → E p)
    (n : ℕ) (ε δ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) (h : Set.EqOn P Q T) :
    approxDPMinimaxRisk P target n ε δ W T =
      approxDPMinimaxRisk Q target n ε δ W T :=
  constrainedMinimaxRisk_congr_law target n (fun K => IsApproxDP K ε δ) W T h

/-- The approximate-DP minimax functional is the constrained risk functional
with the global event-wise `(ε, δ)` candidate predicate. -/
theorem approxDPMinimaxRisk_eq_constrainedMinimaxRisk
    (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ε δ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) :
    approxDPMinimaxRisk P target n ε δ W T =
      constrainedMinimaxRisk P target n (fun K => IsApproxDP K ε δ) W T := rfl

/-- The approximate-DP candidate class is closed under every measurable
Euclidean readout.  Consequently the minimax value can be written as an
infimum over a private estimator kernel followed by a measurable readout,
with the exact worst-case risk of that readout.  The privacy predicate is
still global on the full dataset space; `T` only restricts the displayed
risk. -/
theorem approxDPMinimaxRisk_eq_readout_inf
    (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ε δ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) :
    approxDPMinimaxRisk P target n ε δ W T =
      ⨅ M : {M : EstimatorKernel X n p // IsApproxDP M ε δ},
        ⨅ a : {a : E p → E p // Measurable a},
          mechanismWorstCaseRisk P target M.val a.val W T :=
  constrainedMinimaxRisk_eq_readout_inf P target n (fun K => IsApproxDP K ε δ)
    (fun K a hK ha => hK.postprocess K a ha) W T

theorem approxDPMinimaxRisk_le (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) {ε δ : ℝ} (hK : IsApproxDP K ε δ)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    approxDPMinimaxRisk P target n ε δ W T ≤
      worstCaseQuadraticRisk P target K W T :=
  constrainedMinimaxRisk_le P target n (fun K => IsApproxDP K ε δ) K hK W T

theorem le_approxDPMinimaxRisk_iff (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ε δ : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) (c : ℝ≥0∞) :
    c ≤ approxDPMinimaxRisk P target n ε δ W T ↔
      ∀ K : EstimatorKernel X n p, IsApproxDP K ε δ →
        c ≤ worstCaseQuadraticRisk P target K W T :=
  le_constrainedMinimaxRisk_iff P target n (fun K => IsApproxDP K ε δ) W T c

theorem approxDPMinimaxRisk_mono_set (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ε δ : ℝ) (W : E p →L[ℝ] E p) {S T : Set Θ} (hST : S ⊆ T) :
    approxDPMinimaxRisk P target n ε δ W S ≤
      approxDPMinimaxRisk P target n ε δ W T :=
  constrainedMinimaxRisk_mono_set P target n (fun K => IsApproxDP K ε δ) W hST

/-! Precomposing the parameterization can only reduce the displayed minimax
risk.  The privacy class is unchanged: only the laws, targets, and risk set
are pulled back along `f`.  This is the generic comparison used to lift a
local tangent line lower bound to the original parameter domain. -/
theorem approxDPMinimaxRisk_precomp_le
    {Θ' : Type*}
    (P : Θ → Measure X) (target : Θ → E p)
    (f : Θ' → Θ) (n : ℕ) (ε δ : ℝ) (W : E p →L[ℝ] E p)
    (T : Set Θ) :
    approxDPMinimaxRisk (fun θ' => P (f θ')) (fun θ' => target (f θ'))
        n ε δ W {θ' | f θ' ∈ T} ≤
      approxDPMinimaxRisk P target n ε δ W T :=
  Minimax.compare _ _ id fun _ θ => ⟨⟨f θ.val, θ.property⟩, le_rfl⟩

/-! Weak convergence gives the lower-semicontinuity direction needed for
unbounded quadratic risks.  The conclusion is stated in `ℝ≥0∞`, so an
infinite limiting risk remains visible rather than being hidden by a
real-valued coercion. -/
theorem quadraticRisk_lintegral_le_liminf_of_weak_tendsto
    {p : ℕ} (ν : ℕ → ProbabilityMeasure (E p))
    (νlim : ProbabilityMeasure (E p))
    (hν : Tendsto ν atTop (𝓝 νlim))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ : E p) :
    (∫⁻ z, quadraticLoss W θ z ∂(νlim : Measure (E p))) ≤
      liminf (fun n => ∫⁻ z, quadraticLoss W θ z ∂(ν n)) atTop := by
  have hopen : ∀ G : Set (E p), IsOpen G →
      (νlim : Measure (E p)) G ≤
        liminf (fun n => (ν n : Measure (E p)) G) atTop := by
    intro G hG
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (νlim : Measure (E p)))
    (μs := fun n => (ν n : Measure (E p)))
    (f := fun z : E p => ⟪z - θ, W (z - θ)⟫)
    (by fun_prop)
    (by intro z; exact hW.2 _)
    hopen
  simpa [quadraticLoss] using h

theorem approxDPMinimaxRisk_antitone_budget
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ)
    {ε ε' δ δ' : ℝ} (hε : ε ≤ ε') (hδ : δ ≤ δ')
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    approxDPMinimaxRisk P target n ε' δ' W T ≤
      approxDPMinimaxRisk P target n ε δ W T :=
  constrainedMinimaxRisk_antitone_feasible P target n
    (fun K hK => isApproxDP_mono K hK hε hδ) W T

/-- Every pure DP estimator is feasible at the converted zCDP budget. -/
theorem privateMinimaxRisk_le_pureDPMinimaxRisk
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    privateMinimaxRisk P target n (ε ^ 2 / 2) W T ≤ approxDPMinimaxRisk P target n ε 0 W T :=
  constrainedMinimaxRisk_antitone_feasible P target n
    (fun K hK => IsApproxDP.toZCDP_of_zero_defect K hK hε) W T

/-- The zCDP conversion gives a comparison at every positive defect below one. -/
theorem approxDPMinimaxRisk_le_privateMinimaxRisk
    (P : Θ → Measure X) (target : Θ → E p) (n : ℕ) {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (W : E p →L[ℝ] E p) (T : Set Θ) :
    approxDPMinimaxRisk P target n (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) δ W T ≤
      privateMinimaxRisk P target n ρ W T :=
  constrainedMinimaxRisk_antitone_feasible P target n
    (fun _ hK => IsZCDP.toApproxDP hK hρ hδ) W T

theorem approxDPMinimaxRisk_le_mechanism
    (P : Θ → Measure X) (target : Θ → E p)
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (a : Z → E p) (ha : Measurable a) (W : E p →L[ℝ] E p) (T : Set Θ) :
    approxDPMinimaxRisk P target n ε δ W T ≤
      mechanismWorstCaseRisk P target M a W T :=
  constrainedMinimaxRisk_le_mechanism P target (fun K => IsApproxDP K ε δ) M a ha
    (hM.postprocess M a ha) W T

/-! The outer asymptotic quantifiers for the approximate-DP class.  These
lemmas are the exact DP analogue of the zCDP minimax bridges: the mechanism
chosen at each sample size is globally private on the full dataset space,
while `T n` only restricts where its risk is evaluated.  They deliberately do
not assert a finite-sample Bayes inequality or a limiting profile; those are
separate statistical and privacy-contraction inputs. -/

/-- The approximate-DP minimax liminf is equivalent to a bound for every
sequence of globally private estimator kernels.  Nonnegative budgets ensure
that each finite-sample class is inhabited, including zero samples. -/
theorem approxDPMinimax_liminf_iff_sequences
    (P : Θ → Measure X) (target : Θ → E p)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (W : E p →L[ℝ] E p) (T : ℕ → Set Θ) (a : ℕ → ℝ) (C : ℝ≥0∞) :
    C ≤ liminf (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop ↔
      ∀ K : ∀ n, {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)},
        C ≤ liminf (fun n => ENNReal.ofReal (a n) *
          worstCaseQuadraticRisk P target (K n).val W (T n)) atTop := by
  let _ (n : ℕ) : Nonempty {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)} :=
    nonempty_approxDPMinimaxClass X n p (hε n) (hδ n)
  exact Minimax.le_liminf_iff_sequences
    (fun n (K : {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)}) (θ : T n) =>
      iidQuadraticRisk P target K.val W θ.val) a C

/-- A uniform Bayes lower bound for every sequence of approximate-DP kernels
implies the corresponding local minimax liminf lower bound.  The prior may
depend on `n`, and only eventual support in the risk set is required. -/
theorem approxDPMinimax_liminf_of_bayes_sequences
    [MeasurableSpace Θ] (P : Θ → Measure X) (target : Θ → E p)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (W : E p →L[ℝ] E p) (T : ℕ → Set Θ) (a : ℕ → ℝ)
    (π : ℕ → Measure Θ) [∀ n, IsProbabilityMeasure (π n)]
    (hT : ∀ᶠ n in atTop, ∀ᵐ θ ∂π n, θ ∈ T n) (C : ℝ≥0∞)
    (hBayes : ∀ K : ∀ n, {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)},
      C ≤ liminf (fun n => ENNReal.ofReal (a n) *
        ∫⁻ θ, iidQuadraticRisk P target (K n).val W θ ∂π n) atTop) :
    C ≤ liminf (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop := by
  let _ (n : ℕ) : Nonempty {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)} :=
    nonempty_approxDPMinimaxClass X n p (hε n) (hδ n)
  have h := Minimax.le_liminf_of_bayes_sequences
    (fun n (K : {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)}) => iidQuadraticRisk P target K.val W)
    T a π (fun _ => id) hT C hBayes
  simp_rw [Minimax.valueOn_eq] at h
  exact h

/-- Any concrete approximate-DP mechanism/readout sequence inherits a valid
minimax liminf lower bound, even when the output measurable space varies with
the sample size. -/
theorem approxDP_mechanismSequence_risk_liminf_lowerBound
    (P : Θ → Measure X) (target : Θ → E p) (ε δ : ℕ → ℝ)
    (W : E p →L[ℝ] E p) (T : ℕ → Set Θ) (a : ℕ → ℝ) {C : ℝ≥0∞}
    (hC : C ≤ liminf (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop)
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (M : ∀ n, Mechanism X (Y n) n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (g : ∀ n, Y n → E p) (hg : ∀ n, Measurable (g n)) :
    C ≤ liminf (fun n => ENNReal.ofReal (a n) *
      mechanismWorstCaseRisk P target (M n) (g n) W (T n)) atTop := by
  apply hC.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  exact Eventually.of_forall fun n => mul_le_mul' le_rfl
    (approxDPMinimaxRisk_le_mechanism P target (M n) (hM n) (g n) (hg n) W (T n))

/-! The matching upper quantifier is useful for attainment arguments: once a
concrete private mechanism sequence has been constructed, its actual risk
bound transfers directly to the approximate-DP minimax infimum.  The output
space may vary with `n`; privacy remains a global property of each mechanism,
while `T n` continues to restrict only the displayed risk. -/

/-- A concrete sequence of globally approximate-DP mechanisms gives an upper
bound for the corresponding asymptotic minimax limsup.  No minimizer is
selected and no finiteness of the risks is assumed. -/
theorem approxDP_mechanismSequence_risk_limsup_upperBound
    (P : Θ → Measure X) (target : Θ → E p) (ε δ : ℕ → ℝ)
    (W : E p →L[ℝ] E p) (T : ℕ → Set Θ) (a : ℕ → ℝ)
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (M : ∀ n, Mechanism X (Y n) n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (g : ∀ n, Y n → E p) (hg : ∀ n, Measurable (g n)) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop ≤
      limsup (fun n => ENNReal.ofReal (a n) *
        mechanismWorstCaseRisk P target (M n) (g n) W (T n)) atTop := by
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  exact Eventually.of_forall fun n =>
    mul_le_mul' le_rfl
      (approxDPMinimaxRisk_le_mechanism P target (M n) (hM n)
        (g n) (hg n) W (T n))

/- ENNReal limsup bookkeeping for normalized nonnegative scales.  This small
   bridge lets concrete real-valued risk limits feed directly into the
   extended-valued minimax interfaces without repeating `ofReal` algebra. -/
theorem limsup_ofReal_mul_ofReal_eq_of_tendsto
    (a b : ℕ → ℝ) (C : ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun n => a n * b n) atTop (𝓝 C)) :
    limsup (fun n => ENNReal.ofReal (a n) * ENNReal.ofReal (b n)) atTop =
      ENNReal.ofReal C := by
  have h' : Tendsto (fun n => ENNReal.ofReal (a n * b n)) atTop
      (𝓝 (ENNReal.ofReal C)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp h
  have hEq : (fun n => ENNReal.ofReal (a n) * ENNReal.ofReal (b n)) =
      (fun n => ENNReal.ofReal (a n * b n)) := by
    funext n
    rw [ENNReal.ofReal_mul (ha n)]
  rw [hEq]
  exact h'.limsup_eq

end FormalDP
end

section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP

/-- Record embedding and parameter-independent output readout transport a
submodel minimax lower bound without changing either DP budget. The loss
comparison applies to every possible output, including outside the target set. -/
theorem approxDPMinimaxRisk_embedding_le
    {X Y Θ Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Y] {p d : ℕ}
    (P : Θ → Measure X) (Q : Ξ → Measure Y) [∀ ξ, IsProbabilityMeasure (Q ξ)]
    (target : Θ → E p) (localTarget : Ξ → E d)
    (e : Ξ → Θ) (f : Y → X) (hf : Measurable f)
    (hlaw : ∀ ξ, (Q ξ).map f = P (e ξ))
    (F : E p → E d) (hF : Measurable F)
    (W : E d →L[ℝ] E d) (V : E p →L[ℝ] E p)
    (S : Set Ξ) (T : Set Θ) (hset : ∀ ξ ∈ S, e ξ ∈ T)
    (c : ℝ≥0∞) (hloss : ∀ ξ ∈ S, ∀ z,
      c * quadraticLoss W (localTarget ξ) (F z) ≤ quadraticLoss V (target (e ξ)) z)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    c * approxDPMinimaxRisk Q localTarget n ε δ W S ≤
      approxDPMinimaxRisk P target n ε δ V T :=
  constrainedMinimaxRisk_embedding_le P Q target localTarget e f hf hlaw F hF W V S T hset
    c hloss n (fun K => IsApproxDP K ε δ) (fun K => IsApproxDP K ε δ)
    (fun K hK => (K.mapRecords_isApproxDP f hf hε hδ hK).postprocess _ F hF)

/-- A measurable bijection of the full record space preserves the entire
approximate-DP minimax class and its extended quadratic risk. -/
theorem approxDPMinimaxRisk_measurableEquiv
    {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y] {p : ℕ}
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Θ → Measure Y) [∀ θ, IsProbabilityMeasure (Q θ)]
    (e : X ≃ᵐ Y) (hlaw : ∀ θ, (P θ).map e = Q θ)
    (target : Θ → E p) (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    approxDPMinimaxRisk P target n ε δ W T =
      approxDPMinimaxRisk Q target n ε δ W T := by
  have hdecode (θ : Θ) : (Q θ).map e.symm = P θ := by
    rw [← hlaw θ, Measure.map_map e.symm.measurable e.measurable]
    have he : e.symm ∘ e = id := funext e.symm_apply_apply
    rw [he, Measure.map_id]
  apply le_antisymm
  · simpa only [one_mul, id_eq] using
      (approxDPMinimaxRisk_embedding_le Q P target target id e e.measurable hlaw
        id measurable_id W W T T (fun _ h => h) 1 (fun _ _ _ => by simp)
        n hε hδ)
  · simpa only [one_mul, id_eq] using
      (approxDPMinimaxRisk_embedding_le P Q target target id e.symm e.symm.measurable hdecode
        id measurable_id W W T T (fun _ h => h) 1 (fun _ _ _ => by simp)
        n hε hδ)

variable {X Θ : Type*} [MeasurableSpace X] {d : ℕ}

/-- Restricting only the parameter representation preserves the full global
approximate-DP mechanism class and its minimax risk. -/
theorem approxDPMinimaxRisk_subtype (P : Θ → Measure X) (ψ : Θ → E d)
    (n : ℕ) (ε δ : ℝ) (W : E d →L[ℝ] E d) {U K : Set Θ} (hK : K ⊆ U) :
    approxDPMinimaxRisk (fun t : U => P t.val) (fun t : U => ψ t.val)
      n ε δ W {t : U | t.val ∈ K} = approxDPMinimaxRisk P ψ n ε δ W K :=
  constrainedMinimaxRisk_subtype P ψ n (fun K => IsApproxDP K ε δ) W hK

/-- When the original model and target descend, quotienting preserves the
full finite-sample DP minimax risk for the original budget. -/
theorem approxDPMinimaxRisk_image_reparam
    {X Θ Ξ : Type*} [MeasurableSpace X] {d : ℕ}
    (P : Ξ → Measure X) (target : Ξ → E d) (f : Θ → Ξ)
    (n : ℕ) (ε δ : ℝ) (W : E d →L[ℝ] E d) (T : Set Θ) :
    approxDPMinimaxRisk (P ∘ f) (target ∘ f) n ε δ W T =
      approxDPMinimaxRisk P target n ε δ W (f '' T) :=
  constrainedMinimaxRisk_image_reparam P target f n (fun K => IsApproxDP K ε δ) W T

/-- Surjective reduction identifies any quotient window with its full preimage. -/
theorem approxDPMinimaxRisk_surjective_reparam
    {X Θ Ξ : Type*} [MeasurableSpace X] {d : ℕ}
    (P : Ξ → Measure X) (target : Ξ → E d)
    (f : Θ → Ξ) (hf : Function.Surjective f)
    (n : ℕ) (ε δ : ℝ) (W : E d →L[ℝ] E d) (T : Set Ξ) :
    approxDPMinimaxRisk (P ∘ f) (target ∘ f) n ε δ W (f ⁻¹' T) =
      approxDPMinimaxRisk P target n ε δ W T := by
  rw [approxDPMinimaxRisk_image_reparam, Set.image_preimage_eq T hf]

end FormalDP
end
end
