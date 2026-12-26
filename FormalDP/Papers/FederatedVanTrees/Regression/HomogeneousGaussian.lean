import FormalDP.Papers.FederatedVanTrees.Regression.TargetRegression

/-!
# Gaussian rows of the homogeneous rate table

The sum of the sampling and privacy terms is within a factor two of
their maximum. We retain the radius cap and the zero-budget cases of
IV.1, IV.2 and IV.5.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior
namespace FedRate

/-- Homogeneous sampling and privacy terms on a bounded target set.
The squared-radius cap is also the convention at zero precision. -/
def homogeneous (cap variance : ℝ) (d m n : ℕ) (ρ : ℝ) : ℝ :=
  if 0 < m ∧ 0 < n ∧ 0 < ρ then
    min cap (variance * (d / ((m : ℝ) * n) + (d : ℝ)^2 / (ρ * m * (n : ℝ)^2)))
  else cap

variable {d m n : ℕ} {ρ v c : ℝ}

theorem homogeneous_comparison (hd : 0 < d) (hc : 0 ≤ c) (hv : 0 < v) (hρ : 0 ≤ ρ) :
    let a := capped c v (m * precision d n ρ)
    a ≤ homogeneous c v d m n ρ ∧ homogeneous c v d m n ρ ≤ 2 * a := by
  intro a
  unfold homogeneous
  split
  next h =>
    obtain ⟨hm,hn,hp⟩ := h
    let x := (d : ℝ) / (m * (n : ℝ))
    let y := (d : ℝ)^2 / (ρ * m * (n : ℝ)^2)
    have hx : 0 < x := by unfold x; positivity
    have hy : 0 < y := by unfold y; positivity
    have he : a = min c (v * max x y) := by
      have hh : 0 < m * precision d n ρ := by unfold precision; positivity
      unfold a
      rw [capped,ite_eq_right hh.ne',div_eq_mul_inv]
      congr 2
      unfold precision x y
      have hmin (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (min x y)⁻¹ = max x⁻¹ y⁻¹ := by
        rcases le_total x y with h | h
        · rw [min_eq_left h,max_eq_left (inv_anti₀ hx h)]
        · rw [min_eq_right h,max_eq_right (inv_anti₀ hy h)]
      rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (m : ℝ)),
        hmin _ _ (by positivity) (by positivity)]
      congr 1 <;> field_simp
    rw [he]
    change min c (v * max x y) ≤ min c (v * (x+y)) ∧ min c (v * (x+y)) ≤ _
    constructor
    · exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
        (max_le (by linarith) (by linarith)) hv.le)
    · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      exact min_le_min (by linarith) (by
        have hxy : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
        nlinarith [mul_le_mul_of_nonneg_left hxy hv.le])
  next h =>
    have hz : m = 0 ∨ n = 0 ∨ ρ = 0 := by
      contrapose! h
      exact ⟨Nat.pos_of_ne_zero h.1,Nat.pos_of_ne_zero h.2.1,hρ.lt_of_ne h.2.2.symm⟩
    have he : a = c := by
      unfold a capped precision
      rcases hz with h|h|h
      · simp [h]
      · simp [h]
      · simp [h, min_eq_right (by positivity : 0 ≤ (n:ℝ) / d)]
    rw [he]
    constructor <;> linarith

theorem homogeneous_lower (hd : 0 < d) (hc : 0 ≤ c) (hv : 0 < v) (hρ : 0 ≤ ρ)
    {k : ℝ} (hk : 0 < k) :
    homogeneous c v d m n ρ / (2 * k) ≤ capped c v (m * precision d n ρ) / k := by
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by rw [mul_comm]; exact (homogeneous_comparison hd hc hv hρ).2)) hk.le

end FedRate
open FedRate
namespace FedGaussian
variable {p r : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ι → ℕ} {ρ : ι → ℝ}
    {N : ℕ} {β C : ℝ} (hn : ∀ i, n i = N) (hr : ∀ i, ρ i = β)
    (hβ : 0 ≤ β) (hC : β ≤ C)
local notation "m" => Fintype.card ι

include hn hr hβ hC in
/-- Homogeneous mean row of `tab:known-rates-full-transcript`, with
the parameter cube and the noise variance of IV.1. -/
theorem mean_homogeneous {σ : ℝ} (hp : 0 < p) (hσ : 0 < σ) :
    ENNReal.ofReal (homogeneous p (σ^2) p m N β / (2 * (Real.pi^2 + factor C))) ≤
      federatedMinimaxRisk (X := fun _ => E p) n ρ (cube p 1)
        (fun θ i => Measure.pi (fun _ : Fin (n i) => gaussianLocationLaw θ σ)) id := by
  have hf := factor_pos C
  have h := mean n hp hσ (fun i => (hr i).symm ▸ hβ) (fun i => (hr i).symm ▸ hC)
  simp only [hn, hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact le_trans (ENNReal.ofReal_le_ofReal (homogeneous_lower hp (by positivity)
    (pow_pos hσ _) hβ (by positivity))) h

variable (P : (i : ι) → Fin (n i) → Measure (E p)) [∀ i j, IsProbabilityMeasure (P i j)]
    (hP : ∀ i j, MemLp id 2 (P i j))

include hn hr hβ hC hP in
theorem regression_homogeneous {σ c : ℝ} (hp : 0 < p) (hσ : 0 < σ) (hc : 0 ≤ c)
    (hcov : ∀ i j, (c • (1 : Matrix (Fin p) (Fin p) ℝ) - designMoment (P i j)).PosSemidef) :
    ENNReal.ofReal (homogeneous p (σ^2) p m N β / (2 * (Real.pi^2 + c * factor C))) ≤
      federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ (cube p 1)
        (regressionLaw P (fun _ => σ)) id := by
  have hf := factor_pos C
  have h := regression P hP hp hσ hc (ρ := ρ)
    (fun i => (hr i).symm ▸ hβ) (fun i => (hr i).symm ▸ hC) hcov
  simp only [hn, hr, Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at h
  exact le_trans (ENNReal.ofReal_le_ofReal (homogeneous_lower hp (by positivity)
    (pow_pos hσ _) hβ (by positivity))) h

include hβ hC hP in
/-- Both target rows, for any target dimension r. Only the clients in
A are required to share the noise, sample size and privacy budget. -/
theorem target_homogeneous (S : ι → Matrix (Fin p) (Fin p) ℝ)
    (hcov : ∀ i j, designMoment (P i j) = S i)
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (hρ : ∀ i, 0 ≤ ρ i)
    (L : E r →L[ℝ] E p) (hrank : 0 < r)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1)
    (A : Finset ι) {s : ℝ} (hs : 0 < s)
    (hrel : ∀ i ∈ A, S i = rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ ∧
      n i = N ∧ ρ i = β ∧ σ i = s)
    (hother : ∀ i ∉ A,
      let W := rectangularOperatorMatrix L * (rectangularOperatorMatrix L)ᵀ
      W * S i * W = 0) :
    ENNReal.ofReal (homogeneous 1 (s^2) r A.card N β / (2 * (Real.pi^2 + factor C))) ≤
      projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ
        (Metric.closedBall 0 1) (regressionLaw P σ) L.adjoint := by
  have hf := factor_pos C
  exact le_trans (ENNReal.ofReal_le_ofReal (homogeneous_lower hrank zero_le_one
    (pow_pos hs _) hβ (by positivity)))
    (target_ambient P hP S hcov hσ hρ L hrank hL A hs hβ hC hrel hother)

end FedGaussian

end FormalDP
end
