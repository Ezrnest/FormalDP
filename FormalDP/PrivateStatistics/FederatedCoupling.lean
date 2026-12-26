import FormalDP.Privacy.RenyiKL
import FormalDP.Statistics.Decision.BinaryTesting
import FormalDP.Privacy.ClientPrivacy
import FormalDP.Privacy.GroupComparison
import FormalDP.PrivateStatistics.FederatedMinimax
import FormalDP.Statistics.Decision.SignCube

/-!
# Private event comparisons by record couplings

Weight each mismatch by the square root of the corresponding site
budget. The resulting comparison uses the full transcript only. It
also applies to a single pooled mechanism obeying the same inequalities.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {ι W : Type*} [Fintype ι] [MeasurableSpace W] {n : ι → ℕ} {ρ : ι → ℝ}
    {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]

def replacementCost (ρ : ι → ℝ) (x y : RecordData D) : ℝ :=
  ∑ i, Real.sqrt (ρ i) * ∑ j, mismatch (x i j) (y i j)

omit [∀ i j, MeasurableSpace (D i j)] in
theorem replacementCost_nonneg (ρ : ι → ℝ) (x y : RecordData D) :
    0 ≤ replacementCost ρ x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ => mismatch_nonneg _ _)

variable {K : Kernel (RecordData D) W} [IsMarkovKernel K]

theorem IsRecordPrivate.divergence (h : IsRecordPrivate K ρ) (hρ : ∀ i, 0 ≤ ρ i)
    (x y : RecordData D) (a : RenyiOrder) :
    renyiDivergence a (K x) (K y) ≤ ((a:ℝ) * (replacementCost ρ x y)^2 : ℝ) := by
  classical
  let S (i) := Finset.univ.filter fun j => x i j ≠ y i j
  have he (i) : ∑ j, mismatch (x i j) (y i j) = ((S i).card : ℝ) := by
    calc
      _ = ∑ j ∈ S i, (1:ℝ) := by
        rw [show S i = _ from rfl,Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by by_cases hj : x i j = y i j <;> simp [mismatch,hj]
      _ = _ := by simp
  simpa only [replacementCost,he,mul_comm (Real.sqrt _)] using
    h.group hρ x y S (by intro i j hj; simpa [S] using hj) a

/-- Coupled risk with the actual budget-weighted record mismatches.
There is no independence condition on either input law. -/
theorem IsRecordPrivate.paired_squared_coupling (h : IsRecordPrivate K ρ) (hρ : ∀ i, 0 ≤ ρ i)
    {μ ν : Measure (RecordData D)} {γ : Measure (RecordData D × RecordData D)}
    (h₁ : γ.fst = μ) (h₂ : γ.snd = ν)
    {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    (g : W → T) (hg : Measurable g) (a b : T) :
    ENNReal.ofReal (dist a b ^ 2 / 4) *
      (∫⁻ z, ENNReal.ofReal (Real.exp (-(replacementCost ρ z.1 z.2)^2)) ∂γ) ≤
    (1 / 2 : ℝ≥0∞) * ((∫⁻ y, ENNReal.ofReal (dist (g y) a ^ 2) ∂μ.bind K) +
      ∫⁻ y, ENNReal.ofReal (dist (g y) b ^ 2) ∂ν.bind K) := by
  refine BinaryTesting.coupled_squared_dist (K := K) (L := K) h₁ h₂
    (fun z => (replacementCost ρ z.1 z.2)^2) ?_ g hg a b
  exact Filter.Eventually.of_forall fun z =>
    ⟨sq_nonneg _, klDiv_le_of_zcdp (sq_nonneg _) (h.divergence hρ z.1 z.2)⟩

theorem IsRecordPrivate.event (h : IsRecordPrivate K ρ) (hρ : ∀ i, 0 ≤ ρ i)
    {μ ν : Measure (RecordData D)} {b t : ℝ}
    (hc : HasCostCoupling μ ν (replacementCost ρ) b)
    (ht : 0 < t) {A : Set W} (ha : MeasurableSet A) :
    (μ.bind K).real A ≤ 1/4 + Real.exp (2*t^2) * (ν.bind K).real A + b/t :=
  hc.event (replacementCost_nonneg ρ) K (fun x y => h.divergence hρ x y renyiOrderTwo) ht ha

variable [∀ i j, MeasurableEq (D i j)]

theorem HasCostCoupling.records (ρ : ι → ℝ)
    {P Q : (i : ι) → (j : Fin (n i)) → Measure (D i j)}
    {δ : (i : ι) → Fin (n i) → ℝ}
    (h : ∀ i j, HasCostCoupling (P i j) (Q i j) mismatch (δ i j)) :
    HasCostCoupling (Measure.pi fun i => Measure.pi (P i))
      (Measure.pi fun i => Measure.pi (Q i)) (replacementCost ρ)
      (∑ i, Real.sqrt (ρ i) * ∑ j, δ i j) := by
  refine HasCostCoupling.pi ?_ fun i =>
    (HasCostCoupling.pi (fun _ => measurable_mismatch) (h i)).scale (Real.sqrt_nonneg (ρ i))
  intro i
  apply measurable_const.fun_mul
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  exact measurable_mismatch.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
    ((measurable_pi_apply j).comp measurable_snd))

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableEq (X i)]
    {P Q : (i : ι) → Measure (X i)} {δ : ι → ℝ}

theorem HasCostCoupling.samples (n : ι → ℕ) (ρ : ι → ℝ)
    (h : ∀ i, HasCostCoupling (P i) (Q i) mismatch (δ i)) :
    HasCostCoupling (Measure.pi fun i => iidLaw (P i) (n i))
      (Measure.pi fun i => iidLaw (Q i) (n i))
      (replacementCost (D := fun i (_ : Fin (n i)) => X i) ρ)
      (∑ i, Real.sqrt (ρ i) * (n i * δ i)) := by
  simpa only [iidLaw,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    HasCostCoupling.records (n := n) (D := fun i _ => X i) ρ
      (P := fun i _ => P i) (Q := fun i _ => Q i) (δ := fun i _ => δ i) (fun i _ => h i)

variable {p : ℕ} {a : ℝ}

/-- The event comparison needed for the sign-cube experiment. -/
theorem IsRecordPrivate.sign_event
    {K : Kernel ((i : ι) → Dataset (X i) (n i)) W} [IsMarkovKernel K]
    (h : IsRecordPrivate (D := fun i (_ : Fin (n i)) => X i) K ρ) (hρ : ∀ i, 0 ≤ ρ i)
    (hc : ∀ i, HasCostCoupling (P i) (Q i) mismatch (δ i))
    (hp : 0 < p) (hd : 32 * (∑ i, Real.sqrt (ρ i) * (n i * δ i)) ≤ Real.sqrt p)
    {A : Set W} (ha : MeasurableSet A) :
    ((Measure.pi fun i => iidLaw (P i) (n i)).bind K).real A ≤
      1/2 + Real.exp ((p:ℝ)/16) * ((Measure.pi fun i => iidLaw (Q i) (n i)).bind K).real A := by
  let t := Real.sqrt p / 8
  have ht : 0 < t := by unfold t; positivity
  have hh := h.event hρ (HasCostCoupling.samples n ρ hc) ht ha
  have hb : (∑ i, Real.sqrt (ρ i) * (n i * δ i)) / t ≤ 1/4 :=
    (div_le_iff₀ ht).mpr (by unfold t; linarith)
  have he : Real.exp (2*t^2) ≤ Real.exp ((p:ℝ)/16) := by
    apply Real.exp_le_exp.mpr
    unfold t
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [Nat.cast_nonneg (α := ℝ) p]
  linarith [mul_le_mul_of_nonneg_right he
    (measureReal_nonneg (μ := (Measure.pi fun i => iidLaw (Q i) (n i)).bind K) (s := A))]

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ Y : Type*} [MeasurableSpace Y] [NormedAddCommGroup Y]

/-- A lower bound on the risk of every full-transcript procedure,
using one reference data law for the whole submodel. -/
theorem federatedMinimaxRisk_sign (hp : 24 ≤ p) (ha : 0 < a) (n : ι → ℕ)
    (hρ : ∀ i, 0 ≤ ρ i) (U : Set Θ) (μ : Θ → (i : ι) → Measure (X i))
    [∀ θ i, IsProbabilityMeasure (μ θ i)] (ψ : Θ → Y)
    (e : (Fin p → Bool) → Θ) (hu : ∀ s, e s ∈ U)
    (L : Y → E p) (hL : Measurable L) (hl : ∀ s y,
      ‖L y - SignCube.vertex a s‖ ≤ ‖y - ψ (e s)‖)
    (Q : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (Q i)]
    (hc : ∀ s i, HasCostCoupling (μ (e s) i) (Q i) mismatch (δ i))
    (hd : 32 * (∑ i, Real.sqrt (ρ i) * (n i * δ i)) ≤ Real.sqrt p) :
    ENNReal.ofReal ((p:ℝ)*a^2/64) ≤
      federatedMinimaxRisk n ρ U (fun θ i => iidLaw (μ θ i) (n i)) ψ := by
  apply le_iInf
  intro T
  let K := T.protocol.releaseKernel T.rounds
  have hK : IsRecordPrivate (D := fun i (_ : Fin (n i)) => X i) K ρ := by
    intro i x y hxy he b
    rw [show K = _ from rfl,RoundProtocol.releaseKernel_apply,RoundProtocol.releaseKernel_apply]
    exact T.privacy i x y hxy he b
  obtain ⟨s,hs⟩ := SignCube.risk ((Measure.pi fun i => iidLaw (Q i) (n i)).bind K)
    (fun s => (Measure.pi fun i => iidLaw (μ (e s) i) (n i)).bind K) hp ha
    (hL.comp T.measurable) (fun s _ hA => hK.sign_event hρ (hc s) (by omega) hd hA)
    (fun s g => ‖T.read g - ψ (e s)‖^2)
    (fun s g => pow_le_pow_left₀ (norm_nonneg _) (hl s (T.read g)) 2)
  exact le_iSup_of_le (e s) (le_iSup_of_le (hu s) hs)

end FormalDP
end
