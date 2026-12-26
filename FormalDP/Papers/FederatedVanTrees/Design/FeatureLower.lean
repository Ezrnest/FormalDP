import FormalDP.Papers.FederatedVanTrees.Design.FeatureRecords

/-!
# Balanced features and ancillary sites

The projected trace bound ignores sites with empty feature sets. The rate
retains its diameter cap at zero privacy, zero coverage or zero sample size.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate
namespace FeatureRecords

/-- The sum of the two error terms, capped at dimension. -/
def rate (p s q n : ℕ) (ρ : ℝ) : ℝ :=
  if 0 < q ∧ 0 < n ∧ 0 < ρ then
    min (p : ℝ) (p / ((q : ℝ) * n) + p * (s : ℝ) / (q * ρ * n^2))
  else p

variable {p s q N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {β C : ℝ} (S : ι → Finset (Fin p)) (M : ∀ i, Site (S i) (X i))
    (hρ : ∀ i, 0 ≤ ρ i) (hβ : 0 ≤ β)
    (hsite : ∀ i, (S i).Nonempty → (S i).card = s ∧ n i = N ∧ ρ i = β)
    (hq : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card = q)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

include hβ in
theorem rate_lower (p q N : ℕ) (hs : 0 < s) (hC : β ≤ C) :
    rate p s q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C)) ≤
      p / (information (1/2) + (4/3 * N) * q * min 1 ((Real.exp (2 * β) - 1) * N / s)) := by
  let t := min 1 ((Real.exp (2 * β) - 1) * N / s)
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (show 0 ≤ 2 * β by positivity))
  have ht : 0 ≤ t := le_min zero_le_one (by positivity)
  have h₀ : rate p s q N β ≤ p := by unfold rate; split; exact min_le_left _ _; exact le_rfl
  have hf := factor_pos C
  have h₁ : rate p s q N β * (q * (N : ℝ) * t) ≤ p * (1 + factor C) := by
    by_cases h : 0 < q ∧ 0 < N ∧ 0 < β
    · obtain ⟨hq',hn',hb'⟩ := h
      rw [rate, ite_eq_left ⟨hq',hn',hb'⟩]
      apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      rw [add_mul, mul_add (p : ℝ) 1]
      apply add_le_add
      · calc
          _ = p * t := by field_simp
          _ ≤ p * (1 : ℝ) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      · have hk := kappa_le hβ hC
        have hle : t ≤ factor C * β * N / s :=
          (min_le_right _ _).trans (by gcongr)
        calc
          _ ≤ p * (s : ℝ) / (q * β * N^2) * (q * (N : ℝ) * (factor C * β * N / s)) := by gcongr
          _ = p * factor C := by field_simp
    · have h' : q = 0 ∨ N = 0 ∨ β = 0 := by
        by_cases hq' : 0 < q
        · by_cases hn' : 0 < N
          · exact Or.inr (Or.inr (le_antisymm (not_lt.mp (fun hb => h ⟨hq',hn',hb⟩)) hβ))
          · exact Or.inr (Or.inl (Nat.eq_zero_of_not_pos hn'))
        · exact Or.inl (Nat.eq_zero_of_not_pos hq')
      rcases h' with rfl | rfl | rfl <;> simp [t] <;> positivity
  have hπ : information (1/2) = 4 * Real.pi^2 := by unfold information; ring
  rw [hπ]
  change _ ≤ (p : ℝ) / (4 * Real.pi^2 + (4/3 * N) * q * t)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination 4 * Real.pi^2 * h₀ + 4/3 * h₁

def sample (n : ι → ℕ) : FederatedSample (cube p (1/2)) X n :=
  fun i _ => (M i).model

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem info_bound (n : ι → ℕ) (θ : E p) (hθ : θ ∈ cube p (1/2)) (i : ι) :
    ((4/3 * (n i : ℝ)) • coordinateMask (S i) - (sample S M n).info θ i).PosSemidef := by
  rw [FederatedSample.info_eq_sum]
  have h := ((M i).bound θ hθ).smul (Nat.cast_nonneg (α := ℝ) (n i))
  rw [smul_sub, smul_smul, mul_comm] at h
  simpa only [sample, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ] using h

include hρ hβ hsite hq in
/-- Common-prior lower bound with arbitrary ancillary sites. Only sites with
observed features have to share the sample size and privacy budget. -/
theorem bayes_of_info (F : FederatedSample (cube p (1/2)) X n)
    (hinfo : ∀ θ ∈ cube p (1/2), ∀ i, ((4/3 * (n i : ℝ)) • coordinateMask (S i) -
      F.info θ i).PosSemidef) (hp : 0 < p) (hs : 0 < s) (hC : β ≤ C)
    (P : InteractiveEstimator X n ρ (E p)) :
    ENNReal.ofReal (rate p s q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤
      ∫⁻ θ, P.risk (F.law θ) θ ∂prior p (1/2) := by
  let c := 4/3 * (N : ℝ)
  let t := (Real.exp (2 * β) - 1) * (N : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
    (Nat.cast_nonneg _)
  let e (i : ι) := c * (S i).card * min 1 (t / s)
  have he : ∑ i, e i ≤ p * (c * q * min 1 (t / s)) := by
    have hu := target_incidence_sum Finset.univ S (fun j _ => hq j)
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hu
    simp only [e, ← Finset.sum_mul, ← Finset.mul_sum, hu]
    exact le_of_eq (by ring)
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hi := fun i => F.integrable_info_of_bound ha i _
    (fun θ hθ => hinfo θ hθ i)
  refine (ENNReal.ofReal_le_ofReal (rate_lower hβ p q N hs hC)).trans ?_
  refine F.projected_bayes ha hρ hi (Set.Subset.refl _) (ContinuousLinearMap.id ℝ (E p)) 1
    (by simp [rectangularOperatorMatrix_id]) (by rw [sub_self]; exact Matrix.PosSemidef.zero)
    (by simp) (by exact_mod_cast hp) (by positivity) e he ?_ P
  intro θ hθ i
  rw [Matrix.one_mul]
  have h := hinfo θ hθ i
  have hj := h.trace_nonneg
  rw [Matrix.trace_sub, sub_nonneg, Matrix.trace_smul, smul_eq_mul, coordinateMask_trace] at hj
  rcases (S i).eq_empty_or_nonempty with h₀ | h₀
  · left
    simpa [e,h₀] using hj
  obtain ⟨hw,hn,hb⟩ := hsite i h₀
  rcases le_total 1 (t / s) with hle | hle
  · left
    simpa [e,c,min_eq_left hle,hn] using hj
  right
  refine ⟨c,hc,?_,?_⟩
  · rw [hn] at h
    have hu := ((coordinateMask_bounds (S i)).2.smul hc).add h
    rwa [smul_sub, sub_add_sub_cancel] at hu
  · unfold e
    rw [hb, hn, hw, min_eq_right hle]
    change c * t ≤ _
    exact le_of_eq (by field_simp)

include hρ hβ hsite hq in
/-- Uniform lower bound with arbitrary ancillary sites. Only sites with
observed features have to share the sample size and privacy budget. -/
theorem lower_of_info (F : FederatedSample (cube p (1/2)) X n)
    (hinfo : ∀ θ ∈ cube p (1/2), ∀ i, ((4/3 * (n i : ℝ)) • coordinateMask (S i) -
      F.info θ i).PosSemidef) (hp : 0 < p) (hs : 0 < s) (hC : β ≤ C) :
    ENNReal.ofReal (rate p s q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤
      federatedMinimaxRisk n ρ (cube p (1/2)) F.law id := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  letI := probability p ha
  exact federatedMinimaxRisk_lower_of_bayes (prior p (1/2))
    (prior_ae_mem_of_tsupport_subset (density p (1/2)) (measurable_density p ha) (support p ha))
    (bayes_of_info S hρ hβ hsite hq F hinfo hp hs hC)

include hρ hβ hsite hq in
theorem lower (hp : 0 < p) (hs : 0 < s) (hC : β ≤ C) :
    ENNReal.ofReal (rate p s q N β / (4 * Real.pi^2 + 4/3 * (1 + factor C))) ≤
      federatedMinimaxRisk n ρ (cube p (1/2)) (sample S M n).law id :=
  lower_of_info S hρ hβ hsite hq _ (info_bound S M n) hp hs hC

end FeatureRecords
end FormalDP
end
