import FormalDP.Papers.FederatedVanTrees.Likelihood.IidRecords
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.Rates

/-!
# Consequences of the homogeneous van Trees bound

The uniform one-record operator-norm bound implies the required
integrability. We give an explicit constant and retain the prior
term until imposing the dominance condition in the rate discussion.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol
namespace FedRate
variable {ι : Type*} [Fintype ι] {p : ℕ}

theorem kappa_lower (ρ : ℝ) : 2 * ρ ≤ Real.exp (2 * ρ) - 1 :=
  le_sub_iff_add_le.mpr (Real.add_one_le_exp _)

/-- Conversion of the trace envelope to the sum of client precisions. -/
theorem budget_bound (hp : 0 < p) {v C : ℝ} (hv : 0 < v) (n : ι → ℕ) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) (I : E p →L[ℝ] E p)
    (hI : (operatorMatrix p I).PosSemidef) (hb : ‖I‖ ≤ v⁻¹) :
    0 ≤ federatedTraceBudget n ρ I ∧
    federatedTraceBudget n ρ I ≤
      factor C * (p : ℝ)^2 / v * ∑ i, precision p (n i) (ρ i) := by
  have ht := (raw_opNorm_bound hI).trace_nonneg
  rw [Matrix.trace_sub, sub_nonneg, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
    Fintype.card_fin, ContinuousLinearEquiv.symm_apply_apply] at ht
  have hk (i : ι) : 0 ≤ Real.exp (2 * ρ i) - 1 :=
    (mul_nonneg (by norm_num) (hρ i)).trans (kappa_lower _)
  constructor
  · exact Finset.sum_nonneg fun i _ =>
      le_min (mul_nonneg (mul_nonneg (hk i) (sq_nonneg _)) (norm_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) hI.trace_nonneg)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hx : (0 : ℝ) < p := by exact_mod_cast hp
  have hy : 0 ≤ (n i : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (n i : ℝ) * min (p : ℝ) ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) * v⁻¹ := by
      rw [mul_min_of_nonneg _ _ hy, min_mul_of_nonneg _ _ (by positivity)]
      apply le_min
      · refine (min_le_right _ _).trans ?_
        rw [mul_assoc, mul_comm (p : ℝ)]
        exact mul_le_mul_of_nonneg_left (ht.trans (by gcongr)) hy
      · refine (min_le_left _ _).trans ?_
        have h := mul_le_mul_of_nonneg_left hb
          (mul_nonneg (hk i) (sq_nonneg (n i : ℝ)))
        convert h using 1
        ring
    _ ≤ factor C * (p : ℝ)^2 * precision p (n i) (ρ i) * v⁻¹ :=
      mul_le_mul_of_nonneg_right (client_bound hx hy (hρ i) (hC i)) (by positivity)
    _ = _ := by ring

/-- The denominator of the second display in the rate discussion.
Positivity of the sum already implies a positive number of clients,
sample size and budget. -/
theorem equal_precision (hp : 0 < p) {n : ι → ℕ} {ρ : ι → ℝ}
    {N : ℕ} {r : ℝ} (hn : ∀ i, n i = N) (hr : ∀ i, ρ i = r)
    (hs : 0 < ∑ i, precision p (n i) (ρ i)) :
    0 < Fintype.card ι ∧ 0 < N ∧ 0 < r ∧
    (∑ i, precision p (n i) (ρ i))⁻¹ =
      max ((p : ℝ) / (Fintype.card ι * (N : ℝ)))
        ((p : ℝ)^2 / (r * Fintype.card ι * (N : ℝ)^2)) := by
  have he : (∑ i, precision p (n i) (ρ i)) = (Fintype.card ι : ℝ) * precision p N r := by
    simp only [hn, hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [he] at hs ⊢
  have hm : (0 : ℝ) < Fintype.card ι := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), zero_mul] at hs
    exact hs.false
  have hs' := pos_of_mul_pos_right hs hm.le
  unfold precision at hs'
  have hn' : 0 < N := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hs'
  have hr' : 0 < r := by
    by_contra! h
    exact (lt_min_iff.mp hs').2.not_ge
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
        (sq_nonneg _))
  refine ⟨by exact_mod_cast hm,hn',hr',?_⟩
  have h₁ : 0 < (N : ℝ) / p := by positivity
  have h₂ : 0 < r * (N : ℝ)^2 / (p : ℝ)^2 := by positivity
  have e₁ : (p : ℝ) / (Fintype.card ι * (N : ℝ)) =
      1 / (Fintype.card ι * ((N : ℝ) / p)) := by field_simp
  have e₂ : (p : ℝ)^2 / (r * Fintype.card ι * (N : ℝ)^2) =
      1 / (Fintype.card ι * (r * (N : ℝ)^2 / (p : ℝ)^2)) := by field_simp
  rw [e₁,e₂, precision, mul_min_of_nonneg _ _ hm.le]
  rcases le_total ((N : ℝ) / p) (r * (N : ℝ)^2 / (p : ℝ)^2) with h | h
  · have hh := mul_le_mul_of_nonneg_left h hm.le
    rw [min_eq_left hh, max_eq_left (one_div_le_one_div_of_le (mul_pos hm h₁) hh)]
    ring
  have hh := mul_le_mul_of_nonneg_left h hm.le
  rw [min_eq_right hh, max_eq_right (one_div_le_one_div_of_le (mul_pos hm h₂) hh)]
  ring

end FedRate
open FedRate
namespace DominatedFamily
variable {p : ℕ} {W : Type*} [MeasurableSpace W] {Θ : Set (E p)}
    (M : DominatedFamily Θ W) (π : CompactPrior Θ)

theorem information_integrable_of_bound {c : ℝ}
    (h : ∀ᵐ θ ∂π.law, ‖M.information θ‖ ≤ c) :
    Integrable M.information π.law := by
  let L := M.compactModel π.compact.measurableSet
  let G := L.experiment π.nonempty
  have hm := fisherInformation_stronglyMeasurable G.law G.score G.measurable_score
  have he : (fun θ => fisherInformation (G.score θ)) =ᵐ[π.law] M.information := by
    filter_upwards [π.ae_interior] with θ hθ
    exact (L.experiment_fisher π.nonempty hθ).trans (M.compactModel_fisher _ hθ)
  exact (integrable_const c).mono' (hm.aestronglyMeasurable.congr he) h

variable {ι : Type*} [Fintype ι]

theorem budget_integral_bound (hp : 0 < p) {v C : ℝ} (hv : 0 < v) (n : ι → ℕ)
    {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
    (h : ∀ᵐ θ ∂π.law, ‖M.information θ‖ ≤ v⁻¹) :
    let b := ∫ θ, federatedTraceBudget n ρ (M.information θ) ∂π.law
    0 ≤ b ∧ b ≤ factor C * (p : ℝ)^2 / v * ∑ i, precision p (n i) (ρ i) := by
  let c := factor C * (p : ℝ)^2 / v * ∑ i, precision p (n i) (ρ i)
  have he : ∀ᵐ θ ∂π.law, 0 ≤ federatedTraceBudget n ρ (M.information θ) ∧
      federatedTraceBudget n ρ (M.information θ) ≤ c := by
    filter_upwards [π.ae_interior,h] with θ hθ hh
    apply budget_bound hp hv n hρ hC _ _ hh
    let L := M.compactModel π.compact.measurableSet
    rw [← M.compactModel_fisher π.compact.measurableSet hθ,
      ← L.pointScore_fisher (L.regularAt_of_interior hθ)]
    exact (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _)
  have hi := M.information_integrable_of_bound π h
  have hb := integrable_federatedTraceBudget π.law n ρ M.information
    (fun i => hi.smul (n i : ℝ))
  exact ⟨integral_nonneg_of_ae (he.mono fun _ hx => hx.1),
    (integral_mono_ae hb (integrable_const c)
      (he.mono fun _ hx => hx.2)).trans_eq (by simp [c])⟩

variable {σ C : ℝ} {n : ι → ℕ} {ρ : ι → ℝ} (hp : 0 < p) (hσ : 0 < σ)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
    (hI : ∀ᵐ θ ∂π.law, ‖M.information θ‖ ≤ (σ^2)⁻¹)

include hp hσ hρ hC hI in
/-- Convert the trace lower bound into both rate statements.
Even a vanishing information budget gives a well-defined first bound. -/
theorem precision_bounds {risk : ℝ≥0∞}
    (ht : ENNReal.ofReal ((p:ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (M.information θ) ∂π.law) + π.information.trace)) ≤ risk) :
    ENNReal.ofReal ((p : ℝ)^2 /
      (factor C * (p : ℝ)^2 / σ^2 * (∑ i, precision p (n i) (ρ i)) + π.information.trace)) ≤ risk ∧
    ∀ c : ℝ, 0 ≤ c →
      π.information.trace ≤ c * (∫ θ, federatedTraceBudget n ρ (M.information θ) ∂π.law) →
      0 < ∑ i, precision p (n i) (ρ i) ∧
      ENNReal.ofReal (σ^2 / ((1 + c) * factor C * ∑ i, precision p (n i) (ρ i))) ≤ risk := by
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have hb := M.budget_integral_bound π hp (sq_pos_of_pos hσ) n hρ hC hI
  have hpr : ENNReal.ofReal ((p : ℝ)^2 /
      (factor C * (p : ℝ)^2 / σ^2 * (∑ i, precision p (n i) (ρ i)) + π.information.trace)) ≤ risk :=
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _)
      (add_pos_of_nonneg_of_pos hb.1 π.posDef.trace_pos) (add_le_add_left hb.2 _))).trans ht
  refine ⟨hpr,?_⟩
  intro c hc hdom
  let S := ∑ i, precision p (n i) (ρ i)
  let a := factor C * (p : ℝ)^2 / σ^2
  have hs : π.information.trace ≤ c * (a * S) :=
    hdom.trans (mul_le_mul_of_nonneg_left
      hb.2 hc)
  have hf' := factor_pos C
  have hj := π.posDef.trace_pos
  have ha : 0 < a := by unfold a; positivity
  have hs' : 0 < S := pos_of_mul_pos_right (pos_of_mul_pos_right (hj.trans_le hs) hc) ha.le
  refine ⟨hs',le_trans (ENNReal.ofReal_le_ofReal ?_)
    hpr⟩
  calc
    _ = (p : ℝ)^2 / (a * S + c * (a * S)) := by
      change σ^2 / ((1 + c) * factor C * S) = _
      rw [show a * S + c * (a * S) = (1 + c) * (a * S) by ring]
      unfold a
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (add_pos (mul_pos ha hs') hj)
      (add_le_add_right hs _)

end DominatedFamily

namespace RoundProtocol
variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace G] [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {W : Type*} [MeasurableSpace W]
    (P : RoundProtocol G (fun i => Dataset W (n i)) H M A) {T : RoundHorizon}
local notation "Hist" => RoundHorizon.Output G (Batch ι M A) T
variable {Θ : Set (E p)} (π : CompactPrior Θ) (hρ : ∀ i, 0 ≤ ρ i)
    (hP : P.IsPrivate T ρ)
variable {σ C : ℝ} (M₀ : DominatedFamily Θ W) (hp : 0 < p) (hσ : 0 < σ)
    (hC : ∀ i, ρ i ≤ C) (hI : ∀ᵐ θ ∂π.law, ‖M₀.information θ‖ ≤ (σ^2)⁻¹)
include hρ hP hp hσ hC hI

/-- Bounded budgets give a rate with the prior retained. This remains
informative when every client precision vanishes. -/
theorem homogeneousRate_prior (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      (factor C * (p : ℝ)^2 / σ^2 * (∑ i, precision p (n i) (ρ i)) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (M₀.law θ) (n i))).bind (P.releaseKernel T) ∂π.law := by
  have hi := M₀.information_integrable_of_bound π hI
  exact (M₀.precision_bounds π hp hσ hρ hC hI
    (P.dominatedVanTrees π hρ hP M₀ (fun i => (hi.smul (n i : ℝ)).norm) f hf)).1

/-- The first display under homogeneous rates in Section III. The
dominance condition itself forces positive aggregate precision. -/
theorem homogeneousRate_dominated {c : ℝ} (hc : 0 ≤ c)
    (hdom : π.information.trace ≤ c * ∫ θ, federatedTraceBudget n ρ (M₀.information θ) ∂π.law)
    (f : Hist → E p) (hf : Measurable f) :
    0 < ∑ i, precision p (n i) (ρ i) ∧
    ENNReal.ofReal (σ^2 / ((1 + c) * factor C * ∑ i, precision p (n i) (ρ i))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (M₀.law θ) (n i))).bind (P.releaseKernel T) ∂π.law := by
  have hi := M₀.information_integrable_of_bound π hI
  exact (M₀.precision_bounds π hp hσ hρ hC hI
    (P.dominatedVanTrees π hρ hP M₀ (fun i => (hi.smul (n i : ℝ)).norm) f hf)).2 c hc hdom

/-- Prior information bounded by the integrated transcript budget. -/
theorem homogeneousRate
    (hdom : π.information.trace ≤ ∫ θ, federatedTraceBudget n ρ (M₀.information θ) ∂π.law)
    (f : Hist → E p) (hf : Measurable f) :
    0 < ∑ i, precision p (n i) (ρ i) ∧
    ENNReal.ofReal (σ^2 / (2 * factor C * ∑ i, precision p (n i) (ρ i))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (M₀.law θ) (n i))).bind (P.releaseKernel T) ∂π.law := by
  simpa only [one_add_one_eq_two] using
    P.homogeneousRate_dominated π hρ hP M₀ hp hσ hC hI zero_le_one
      (by rw [one_mul]; exact hdom) f hf

/-- Equal sample sizes and budgets give the maximum of the sampling
and privacy errors. Cases with zero sample size or budget cannot
satisfy the stated dominance, as shown by the first conclusion. -/
theorem homogeneousRate_equal {N : ℕ} {r : ℝ} (hn : ∀ i, n i = N) (hr : ∀ i, ρ i = r)
    (hdom : π.information.trace ≤ ∫ θ, federatedTraceBudget n ρ (M₀.information θ) ∂π.law)
    (f : Hist → E p) (hf : Measurable f) :
    (0 < N ∧ 0 < r) ∧
    ENNReal.ofReal (σ^2 / (2 * factor C) *
      max ((p : ℝ) / (Fintype.card ι * (N : ℝ)))
        ((p : ℝ)^2 / (r * Fintype.card ι * (N : ℝ)^2))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (M₀.law θ) (n i))).bind (P.releaseKernel T) ∂π.law := by
  obtain ⟨hs,hb⟩ := P.homogeneousRate π hρ hP M₀ hp hσ hC hI hdom f hf
  obtain ⟨_,hN,hr',he⟩ := equal_precision hp hn hr hs
  refine ⟨⟨hN,hr'⟩,le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) hb⟩
  rw [← he, ← div_eq_mul_inv, div_div]

end RoundProtocol

variable {p : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {Θ : Set (E p)} (F : DominatedFamily Θ X) (hρ : ∀ i, 0 ≤ ρ i)
include hρ

namespace IndexedProtocol
variable {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    [StandardBorelSpace G] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)] [∀ t, StandardBorelSpace (A t)]
    (P : IndexedProtocol G (fun i => Dataset X (n i)) H M A)
    (O : PublicObservation G (IndexedBatch M A)) (hs : P.Terminates O)
    (hP : IsRecordPrivate (D := fun i (_ : Fin (n i)) => X) (P.observe O) ρ)
include hs hP
variable (π : CompactPrior Θ)

/-- The rate discussion can use the actual observed information in
the dominance condition, since its integral is at most the budget. -/
theorem iid_integrated_contraction (L : (F.iidRecords n).Likelihood (P.observe O))
    (h : L.AssumptionOne π) :
    (∫ θ, Matrix.trace (L.information θ) ∂π.law) ≤
      ∫ θ, federatedTraceBudget n ρ (F.information θ) ∂π.law := by
  obtain ⟨hb,hi,_⟩ := P.iid_likelihood F hρ O hs hP π L h
  have ht : Integrable (fun θ => Matrix.trace (L.information θ)) π.law :=
    integrable_finsetSum Finset.univ fun i _ => (h.integrable_information.eval i).eval i
  exact integral_mono_ae ht hi (π.concentrated.mono hb)

variable {σ C : ℝ} (hd : 0 < p) (hσ : 0 < σ) (hC : ∀ i, ρ i ≤ C)
    (hI : ∀ᵐ θ ∂π.law, ‖F.information θ‖ ≤ (σ^2)⁻¹)
include hd hσ hC hI

/-- Both displays of `subsubsec:rate-consequences` for the actual
observation of any indexed protocol, including public stopping.
The first statement retains the prior, with no dominance condition. -/
theorem direct_rate (f : O.Output → E p) (hf : Measurable f) :
    let S := ∑ i, precision p (n i) (ρ i)
    let R := ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
      ∂(Measure.pi (fun i => iidLaw (F.law θ) (n i))).bind (P.observe O) ∂π.law
    ENNReal.ofReal ((p : ℝ)^2 /
      (factor C * (p : ℝ)^2 / σ^2 * S + π.information.trace)) ≤ R ∧
    ∀ c : ℝ, 0 ≤ c →
      π.information.trace ≤ c * (∫ θ, federatedTraceBudget n ρ (F.information θ) ∂π.law) →
      0 < S ∧ ENNReal.ofReal (σ^2 / ((1 + c) * factor C * S)) ≤ R ∧
      ∀ (N : ℕ) (r : ℝ), (∀ i, n i = N) → (∀ i, ρ i = r) →
        0 < Fintype.card ι ∧ 0 < N ∧ 0 < r ∧
        ENNReal.ofReal (σ^2 / ((1 + c) * factor C) *
          max ((p : ℝ) / (Fintype.card ι * (N : ℝ)))
            ((p : ℝ)^2 / (r * Fintype.card ι * (N : ℝ)^2))) ≤ R := by
  intro S R
  have hi := F.information_integrable_of_bound π hI
  have ht := P.direct_trace_van_trees F hρ O hs hP π
    (fun i => (hi.smul (n i : ℝ)).norm) f hf
  obtain ⟨h₁,h₂⟩ := F.precision_bounds π hd hσ hρ hC hI ht
  refine ⟨h₁,fun c hc hdom => ?_⟩
  obtain ⟨hpos,hb⟩ := h₂ c hc hdom
  refine ⟨hpos,hb,fun N r hn hr => ?_⟩
  obtain ⟨hm,hN,hr',he⟩ := equal_precision hd hn hr hpos
  refine ⟨hm,hN,hr',?_⟩
  rw [← he, ← div_eq_mul_inv, div_div]
  exact hb

/-- Prior dominance by the observed trace itself is sufficient. -/
theorem likelihood_rate (L : (F.iidRecords n).Likelihood (P.observe O))
    (h : L.AssumptionOne π) {c : ℝ} (hc : 0 ≤ c)
    (hdom : π.information.trace ≤ c * (∫ θ, Matrix.trace (L.information θ) ∂π.law))
    (f : O.Output → E p) (hf : Measurable f) :
    0 < ∑ i, precision p (n i) (ρ i) ∧
    ENNReal.ofReal (σ^2 / ((1 + c) * factor C * ∑ i, precision p (n i) (ρ i))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (F.law θ) (n i))).bind (P.observe O) ∂π.law := by
  have he := hdom.trans (mul_le_mul_of_nonneg_left
    (P.iid_integrated_contraction F hρ O hs hP π L h) hc)
  have hh := (P.direct_rate F hρ O hs hP π hd hσ hC hI f hf).2 c hc he
  exact ⟨hh.1,hh.2.1⟩

end IndexedProtocol
end FormalDP
end
