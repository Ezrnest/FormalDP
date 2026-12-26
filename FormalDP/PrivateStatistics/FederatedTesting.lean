import FormalDP.Privacy.RenyiTesting
import FormalDP.PrivateStatistics.RecordTesting
import FormalDP.Statistics.Decision.BinaryTesting
import FormalDP.PrivateStatistics.FederatedMinimax

/-!
# Testing and boundedness of interactive minimax risk

With fixed finite samples and finite client budgets, an unbounded
target has infinite uniform squared risk, regardless of the observation
model. Both fixed and countable horizons are included.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Y Θ : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Y] [BorelSpace Y]

namespace InteractiveEstimator
variable (P : InteractiveEstimator X n ρ Y)

omit [NormedAddCommGroup Y] [BorelSpace Y] in
private theorem release_private : ∀ i (x y : (i : ι) → Dataset (X i) (n i)), Adjacent (x i) (y i) →
    (∀ j, j ≠ i → x j = y j) → ∀ a : RenyiOrder,
      renyiDivergence a (P.protocol.releaseKernel P.rounds x)
        (P.protocol.releaseKernel P.rounds y) ≤ ((a : ℝ) * ρ i : ℝ) := by
    simpa only [RoundProtocol.releaseKernel_apply, RoundProtocol.IsPrivate] using P.privacy

/-- The mean of the two squared risks, for the original transcript and readout.
Dependence between records of the same site is unrestricted. -/
theorem risk_pair_exp (hρ : ∀ i, 0 ≤ ρ i)
    (μ ν : (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] (u v : Y) :
    ENNReal.ofReal (‖u - v‖^2 / 4 * Real.exp (-((∑ i, n i * Real.sqrt (ρ i))^2))) ≤
      (1 / 2 : ℝ≥0∞) * (P.risk μ u + P.risk ν v) := by
  let K := P.protocol.releaseKernel P.rounds
  have hp : IsRecordPrivate (D := fun i (_ : Fin (n i)) => X i) K ρ := P.release_private
  have hkl := hp.klDiv_bind_le K hρ (Measure.pi μ) (Measure.pi ν)
  simpa only [InteractiveEstimator.risk, K, dist_eq_norm, div_mul_eq_mul_div] using
    BinaryTesting.paired_squared_dist (sq_nonneg _) hkl P.read P.measurable u v

/-- The earlier testing bound for the sum of the two risks. -/
theorem risk_pair (hρ : ∀ i, 0 ≤ ρ i)
    (μ ν : (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] (u v : Y) :
    ENNReal.ofReal (‖u - v‖^2 / 4) * testingMass (∑ i, n i * Real.sqrt (ρ i)) ≤
      P.risk μ u + P.risk ν v := by
  let D := ∑ i, n i * Real.sqrt (ρ i)
  have hd : 0 ≤ D := by unfold D; positivity
  have ht : testingMass D ≤ ENNReal.ofReal (Real.exp (-(D^2))) := by
    rw [testingMass]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (pow_le_pow_left₀ hd (le_add_of_nonneg_left (Real.sqrt_nonneg _)) 2)))
  refine (mul_le_mul_right ht _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact (P.risk_pair_exp hρ μ ν u v).trans ((mul_le_mul_left (show (1 / 2 : ℝ≥0∞) ≤ 1 by norm_num) _).trans_eq (one_mul _))

omit [NormedAddCommGroup Y] [BorelSpace Y] in
/-- Fixed data that agree at the nonempty sites of positive budget
produce the same public transcript law. -/
theorem equal_release_of_agree (hρ : ∀ i, 0 ≤ ρ i)
    (x y : (i : ι) → Dataset (X i) (n i))
    (ha : ∀ i, 0 < n i → 0 < ρ i → x i = y i) :
    P.protocol.releaseKernel P.rounds x = P.protocol.releaseKernel P.rounds y :=
  federated_eq_of_agree _ hρ P.release_private x y ha

omit [NormedAddCommGroup Y] [BorelSpace Y] in
/-- The active sites can be dependent. It suffices that a common
measurable replacement of the inactive data gives the same joint law. -/
theorem equal_release_of_map (hρ : ∀ i, 0 ≤ ρ i)
    (μ ν : Measure ((i : ι) → Dataset (X i) (n i)))
    (f : ((i : ι) → Dataset (X i) (n i)) → (i : ι) → Dataset (X i) (n i))
    (hf : Measurable f) (ha : ∀ x i, 0 < n i → 0 < ρ i → f x i = x i)
    (he : μ.map f = ν.map f) :
    μ.bind (P.protocol.releaseKernel P.rounds) = ν.bind (P.protocol.releaseKernel P.rounds) := by
  let K := P.protocol.releaseKernel P.rounds
  have hh (η : Measure ((i : ι) → Dataset (X i) (n i))) : (η.map f).bind K = η.bind K := by
    rw [bind_map_input _ _ hf _ K.measurable]
    exact Measure.bind_congr_right (Filter.Eventually.of_forall fun x =>
      P.equal_release_of_agree hρ (f x) x (ha x))
  exact (hh μ).symm.trans ((congrArg (fun η => η.bind K) he).trans (hh ν))

omit [NormedAddCommGroup Y] [BorelSpace Y] in
/-- Independent sites may have arbitrary dependence within each sample.
Only the laws at active sites need agree. -/
theorem equal_release_of_product (hρ : ∀ i, 0 ≤ ρ i)
    (μ ν : (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (ha : ∀ i, 0 < n i → 0 < ρ i → μ i = ν i) :
    (Measure.pi μ).bind (P.protocol.releaseKernel P.rounds) =
      (Measure.pi ν).bind (P.protocol.releaseKernel P.rounds) := by
  classical
  obtain ⟨x,_⟩ := (ae_of_all (Measure.pi μ) fun _ => trivial).exists
  let g := fun i (z : Dataset (X i) (n i)) => if 0 < n i ∧ 0 < ρ i then z else x i
  have hg (i) : Measurable (g i) := by
    by_cases h : 0 < n i ∧ 0 < ρ i
    · simp only [g, ite_eq_left h, measurable_id']
    · simp only [g, ite_eq_right h, measurable_const]
  refine P.equal_release_of_map hρ _ _ (fun y i => g i (y i))
    (Measurable.of_eval fun i => (hg i).comp (measurable_pi_apply i))
    (fun y i hn hr => ite_eq_left ⟨hn,hr⟩) ?_
  rw [Measure.pi_map_pi (f := g) (fun i => (hg i).aemeasurable),
      Measure.pi_map_pi (f := g) (fun i => (hg i).aemeasurable)]
  refine congrArg Measure.pi (funext fun i => ?_)
  by_cases h : 0 < n i ∧ 0 < ρ i
  · rw [ha i h.1 h.2]
  · simp only [g, ite_eq_right h, Measure.map_const, measure_univ]

omit [NormedAddCommGroup Y] [BorelSpace Y] in
/-- Each site either has no records or is required to reveal no
information. The complete transcript then ignores every input. -/
theorem equal_release (hρ : ∀ i, 0 ≤ ρ i) (hz : ∀ i, n i = 0 ∨ ρ i = 0)
    (x y : (i : ι) → Dataset (X i) (n i)) :
    P.protocol.releaseKernel P.rounds x = P.protocol.releaseKernel P.rounds y :=
  P.equal_release_of_agree hρ x y fun i hn hr => False.elim
    ((hz i).elim hn.ne' hr.ne')

omit [NormedAddCommGroup Y] [BorelSpace Y] in
theorem equal_release_mixtures (hρ : ∀ i, 0 ≤ ρ i) (hz : ∀ i, n i = 0 ∨ ρ i = 0)
    (μ ν : Measure ((i : ι) → Dataset (X i) (n i)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.bind (P.protocol.releaseKernel P.rounds) = ν.bind (P.protocol.releaseKernel P.rounds) := by
  obtain ⟨x,_⟩ := (ae_of_all μ fun _ => trivial).exists
  ext s hs
  rw [Measure.bind_apply hs (P.protocol.releaseKernel P.rounds).aemeasurable,
    Measure.bind_apply hs (P.protocol.releaseKernel P.rounds).aemeasurable]
  have he : (fun y => P.protocol.releaseKernel P.rounds y s) =
      fun _ => P.protocol.releaseKernel P.rounds x s := funext fun y => by
    rw [P.equal_release hρ hz y x]
  rw [he,lintegral_const,lintegral_const,measure_univ,measure_univ]

end InteractiveEstimator

variable (n : ι → ℕ) {U : Set Θ} {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    (ψ : Θ → Y) (hρ : ∀ i, 0 ≤ ρ i)
include hρ

/-- Direct two-point risk bound with the full sample and budget vector. -/
theorem federatedMinimaxRisk_testing_exp {θ ξ : Θ} (hθ : θ ∈ U) (hξ : ξ ∈ U)
    [∀ i, IsProbabilityMeasure (μ θ i)] [∀ i, IsProbabilityMeasure (μ ξ i)] :
    ENNReal.ofReal (‖ψ θ - ψ ξ‖^2 / 4 * Real.exp (-((∑ i, n i * Real.sqrt (ρ i))^2))) ≤
      federatedMinimaxRisk n ρ U μ ψ := by
  refine le_iInf fun P => ?_
  let B := ⨆ t ∈ U, P.risk (μ t) (ψ t)
  have h₁ : P.risk (μ θ) (ψ θ) ≤ B := le_iSup₂_of_le θ hθ le_rfl
  have h₂ : P.risk (μ ξ) (ψ ξ) ≤ B := le_iSup₂_of_le ξ hξ le_rfl
  refine (P.risk_pair_exp hρ _ _ _ _).trans ((mul_le_mul_right (add_le_add h₁ h₂) _).trans_eq ?_)
  rw [← two_mul, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem federatedMinimaxRisk_testing {θ ξ : Θ} (hθ : θ ∈ U) (hξ : ξ ∈ U)
    [∀ i, IsProbabilityMeasure (μ θ i)] [∀ i, IsProbabilityMeasure (μ ξ i)] :
    ENNReal.ofReal (‖ψ θ - ψ ξ‖^2 / 4) * testingMass (∑ i, n i * Real.sqrt (ρ i)) / 2 ≤
      federatedMinimaxRisk n ρ U μ ψ := by
  refine le_iInf fun P => (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr ?_
  rw [mul_two]
  exact (P.risk_pair hρ (μ θ) (μ ξ) (ψ θ) (ψ ξ)).trans
    (add_le_add (le_iSup₂_of_le θ hθ le_rfl) (le_iSup₂_of_le ξ hξ le_rfl))

/-- Only sites with both data and a positive budget can distinguish
two parameter points. -/
theorem federatedMinimaxRisk_two_point_active {θ ξ : Θ} (hθ : θ ∈ U) (hξ : ξ ∈ U)
    [∀ i, IsProbabilityMeasure (μ θ i)] [∀ i, IsProbabilityMeasure (μ ξ i)]
    (ha : ∀ i, 0 < n i → 0 < ρ i → μ θ i = μ ξ i) :
    ENNReal.ofReal (‖ψ θ - ψ ξ‖^2 / 4) ≤ federatedMinimaxRisk n ρ U μ ψ :=
  federatedMinimaxRisk_two_point_of_transcript ψ hθ hξ
    (fun P => P.equal_release_of_product hρ _ _ ha)

variable [∀ θ i, IsProbabilityMeasure (μ θ i)]

omit [BorelSpace Y] in
theorem federatedMinimaxRisk_constant_target (y : Y) (h : ∀ θ ∈ U, ψ θ = y) :
    federatedMinimaxRisk n ρ U μ ψ = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero]
  exact federatedMinimaxRisk_le_const hρ y (by intro θ hθ; simp [h θ hθ])

/-- Finite private minimax risk is equivalent to boundedness of the
target range. This characterization also covers zero sample sizes,
zero budgets and the empty parameter set. -/
theorem federatedMinimaxRisk_ne_top_iff :
    federatedMinimaxRisk n ρ U μ ψ ≠ ∞ ↔ Bornology.IsBounded (ψ '' U) := by
  constructor
  · intro hn
    let r := federatedMinimaxRisk n ρ U μ ψ
    let c := testingMass (∑ i, n i * Real.sqrt (ρ i))
    have hc : c ≠ 0 := (testingMass_pos _).ne'
    have hfin : r * 2 / c ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top hn (by norm_num)) hc
    apply Metric.isBounded_iff.mpr
    refine ⟨Real.sqrt (4 * (r * 2 / c).toReal), ?_⟩
    rintro _ ⟨θ,hθ,rfl⟩ _ ⟨ξ,hξ,rfl⟩
    have h := federatedMinimaxRisk_testing (μ := μ) n ψ hρ hθ hξ
    have he : ENNReal.ofReal (‖ψ θ - ψ ξ‖^2 / 4) ≤ r * 2 / c :=
      (ENNReal.le_div_iff_mul_le (.inl hc) (.inl ENNReal.ofReal_ne_top)).mpr
        ((ENNReal.div_le_iff (by norm_num) (by norm_num)).mp h)
    have ht := (ENNReal.ofReal_le_iff_le_toReal hfin).mp he
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · intro hb
    obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hb
    refine ne_of_lt (lt_of_le_of_lt (federatedMinimaxRisk_le_const hρ (0 : Y) (C := R^2) ?_)
      ENNReal.ofReal_lt_top)
    intro θ hθ
    have h := Metric.mem_closedBall.mp (hR (Set.mem_image_of_mem ψ hθ))
    rw [dist_comm,dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem federatedMinimaxRisk_unbounded (h : ¬ Bornology.IsBounded (ψ '' U)) :
    federatedMinimaxRisk n ρ U μ ψ = ∞ :=
  not_ne_iff.mp fun hn => h ((federatedMinimaxRisk_ne_top_iff n ψ hρ).mp hn)

/-- For a centrally symmetric target set with no informative client,
the constant zero estimator has exactly the minimax risk. -/
theorem federatedMinimaxRisk_symmetric_zero [NormedSpace ℝ Y] (hz : ∀ i, n i = 0 ∨ ρ i = 0)
    (hs : ∀ θ ∈ U, ∃ ξ ∈ U, ψ ξ = -ψ θ) :
    federatedMinimaxRisk n ρ U μ ψ = ⨆ θ ∈ U, ENNReal.ofReal (‖ψ θ‖^2) := by
  refine le_antisymm (iInf_le_of_le (InteractiveEstimator.constant n hρ 0) ?_) ?_
  · simp only [InteractiveEstimator.constant_risk, zero_sub, norm_neg, le_refl]
  · refine iSup₂_le fun θ hθ => ?_
    obtain ⟨ξ,hξ,he⟩ := hs θ hθ
    have hh := federatedMinimaxRisk_two_point_of_transcript (μ := μ) (ρ := ρ) ψ hθ hξ
      (fun P => P.equal_release_mixtures hρ hz _ _)
    rwa [he,sub_neg_eq_add,← two_smul ℝ (ψ θ),norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      show (2 * ‖ψ θ‖)^2 / 4 = ‖ψ θ‖^2 by ring] at hh

end FormalDP
end
