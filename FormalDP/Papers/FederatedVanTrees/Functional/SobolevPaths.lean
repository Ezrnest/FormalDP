import FormalDP.Papers.FederatedVanTrees.Functional.WeakSobolevRates

/-!
# IV.9 with a uniform Sobolev bound on curve fluctuations

The independent-design construction also permits a uniform Sobolev
bound on the centered paths. Here that property is retained
in the parameter set throughout the minimax reduction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Resolution TrigonometricSystem Sobolev RandomCurve CurveRates CosinePrior

namespace WeakSobolevRates
variable {α R B c C : ℝ} {p : ℕ}

def pathClass (α R B : ℝ) :=
  {P : RandomCurve (uniform 1) | P.mean ∈ weakBall 1 α R ∧
    ∀ᵐ u ∂P.law, ∃ g ∈ weakBall 1 α B, ∀ x, (P.path u).eval x = P.mean.eval x + g.eval x}

theorem pathClass_subset (α R : ℝ) (hB : 0 ≤ B) :
    pathClass α R B ⊆ admissible (weakBall 1 α R) B := by
  intro P hP
  refine ⟨hP.1,?_⟩
  filter_upwards [hP.2] with u hu
  obtain ⟨g,hg,he⟩ := hu
  have hh : (P.path u).toLp - P.mean.toLp = g.toLp := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (P.path u).toLp P.mean.toLp,(P.path u).memLp.coeFn_toLp,
      P.mean.memLp.coeFn_toLp,g.memLp.coeFn_toLp] with x hs hp hm h
    rw [hs,Pi.sub_apply]
    change (P.path u).memLp.toLp _ x - P.mean.memLp.toLp _ x = g.memLp.toLp _ x
    rw [hp,hm,h,he,add_sub_cancel_left]
  rw [hh]
  exact (sq_le_sq₀ (norm_nonneg _) hB).mp (weakBall_norm hg)

/-- Effective coefficient radius of the deviation. -/
def pathScale (α B : ℝ) := Real.sqrt (B^2 / weakConstant 1 α)

theorem pathScale_pos (hα : 0 ≤ α) (hB : 0 < B) : 0 < pathScale α B :=
  Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hB) (weakConstant_pos 1 hα))

theorem perturbed_paths (hα : 0 ≤ α) (hB : 0 < B) (hp : 0 < p)
    (j : Fin p ↪ (Fin 1 → ℕ)) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2*p^(1/(1:ℝ)))
    (θ : E p) (hθ : ‖θ‖^2 ≤ 1 / cost α R / (p:ℝ)^(2*α)) :
    perturbed (features j) (radius_pos hp (2*α) (sq_pos_of_pos (pathScale_pos hα hB))) θ ∈
      pathClass α R B := by
  have hc := weakConstant_pos 1 hα
  have hh (r i) : (j r i : ℝ) + 1 ≤ 2*p^(1/((1:ℕ):ℝ)) := by simpa using hj r i
  have ha := radius_pos hp (2*α) (sq_pos_of_pos (pathScale_pos hα hB))
  refine ⟨weak_features Nat.one_pos hp hα j hh θ ?_,?_⟩
  · rw [cost,one_div,inv_div] at hθ
    simpa using hθ
  · change ∀ᵐ η ∂prior p (radius p (2*α) (pathScale α B ^ 2)),
      ∃ g ∈ weakBall 1 α B, ∀ x, ((features j).regression (θ + η)).eval x =
        ((features j).regression θ).eval x + g.eval x
    filter_upwards [CosineLocation.ae_cube p ha] with η hη
    refine ⟨(features j).regression η, weak_features Nat.one_pos hp hα j hh η ?_,?_⟩
    · have h := (norm_sq_le p _ hη).trans_eq
        (radius_sq hp (2*α) (sq_pos_of_pos (pathScale_pos hα hB)))
      rw [pathScale,Real.sq_sqrt (by positivity)] at h
      simpa only [Nat.cast_one,div_one] using h
    · intro x
      exact inner_add_right _ _ _

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : ι → ℝ} (hα : 1/2 < α) (hR : 0 < R)
    (hB : 0 < B) (hc : 0 ≤ c) {Q : ι → Measure (Box 1)} [∀ i, IsProbabilityMeasure (Q i)]
    (hQ : ∀ i, Q i ≤ ENNReal.ofReal c • uniform 1)

def pathRisk (α R B : ℝ) (Q : ι → Measure (Box 1)) (k n : ι → ℕ) (ρ : ι → ℝ) :=
  risk (Y := fun i => Dataset (Box 1 × E 1) (k i)) n ρ
    (pathClass α R B) (fun P i => P.independent (Q i) (k i)) RandomCurve.mean

theorem pathRisk_le (α R : ℝ) (h : 0 ≤ B) (Q : ι → Measure (Box 1)) (k n : ι → ℕ)
    (ρ : ι → ℝ) : pathRisk α R B Q k n ρ ≤ independentRiskOn (weakBall 1 α R) B Q k n ρ := by
  unfold pathRisk independentRiskOn risk federatedMinimaxRisk
  exact iInf_mono fun _ => iSup₂_le fun P hP => le_iSup_of_le P
    (le_iSup_of_le (pathClass_subset α R h hP) le_rfl)

include hα hR hB hc hQ

theorem path_lower_at (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (hC : ∀ i, ρ i ≤ C) (hp : 0 < p) :
    ENNReal.ofReal (((p:ℝ)^(2*α) + ∑ i, independentPrecision (2*α) p (k i) (n i) (ρ i))⁻¹ /
      independentFactor α R (pathScale α B) c C) ≤ pathRisk α R B Q k n ρ := by
  have ha : 0 < α := by linarith
  obtain ⟨j,hj⟩ := frequencies Nat.one_pos hp
  exact independent_at_of_submodel (cost_pos ha hR) (pathScale_pos ha.le hB) hc hQ
    k n hρ hC hp (features j) (perturbed_paths ha.le hB hp j (by simpa using hj))

/-- The extra Sobolev constraint preserves the general lower bound. -/
theorem path_general (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal (((p:ℝ)^(2*α) +
      ∑ i, independentPrecision (2*α) p (k i) (n i) (ρ i))⁻¹ /
      independentFactor α R (pathScale α B) c C)) ≤ pathRisk α R B Q k n ρ :=
  iSup₂_le fun _ hp => path_lower_at hα hR hB hc hQ k n hρ hC hp

/-- All four terms of the homogeneous lower bound, including the cap. -/
theorem path_homogeneous (k N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ +
      (ENNReal.ofReal (m * k * N)) ^ (-(2 * α / (2 * α + 1))) +
      (ENNReal.ofReal (ε * m * k * (N : ℝ)^2)) ^ (-(α / (α + 1))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2))⁻¹) ≤
      ENNReal.ofReal (independentMultiplier α (independentFactor α R (pathScale α B) c C)) *
        pathRisk α R B Q (fun _ => k) (fun _ => N) (fun _ => ε) := by
  have ha : 0 < α := by linarith
  have hK := Resolution.constant_pos (cost_pos ha hR)
    (add_nonneg hc (variation_pos (pathScale_pos ha.le hB)).le) C
  intro m
  refine independent_combine (Nat.cast_nonneg _) hε (by linarith) hK fun p hp => ?_
  simpa [independentFactor] using path_lower_at hα hR hB hc hQ
    (fun _ => k) (fun _ => N) (fun _ => hε) (fun _ => hC) hp

end WeakSobolevRates
end FormalDP
end
