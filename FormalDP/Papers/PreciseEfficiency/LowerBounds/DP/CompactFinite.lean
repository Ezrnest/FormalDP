import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FiniteWindowCountTransfer
import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactCountState
import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactRisk

/-!
# Finite-alphabet compact lower bounds

The lower halves of `eq:compact-finite-relative-risk` and
`eq:compact-finite-minimax-risk`. The actual count experiment gives the same
full-direction profile constant as the upper-bound charts. No separate DQM
representation or equality of two abstract constants is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace FormalDP
variable {d p m : ℕ} {κ lam : ℝ}

/-- Every neighborhood of the center has normalized minimax risk at least
its full-direction count-profile value. The neighborhood need not be compact,
and the probability derivative need not have full rank. -/
theorem dpCompactFinite_minimax_lower_of_mem_nhds
    (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {K : Set (E p)} (hK : K ∈ 𝓝 θ₀) :
    dpExpandingWindowValue κ (dpCompactCountInput q (fun _ => B) lam θ₀)
      (fun h => quadraticLoss W (J h)) univ ≤
    liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W K) atTop := by
  have hσ : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  apply (approxDPMinimax_liminf_iff_sequences (fun θ => categoricalLaw (q θ)) ψ
    ε δ hε hδ W (fun _ => K) (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹) _).mpr
  intro M
  apply countChannelModel_value_le_sequence_liminf q θ₀ B hq ψ J hψ W hW ε δ hε hδ
    hτ hlam hshare (fun n => (M n).val) (fun n => (M n).property) univ (fun _ => K)
  intro h _
  have ht : Tendsto (fun n => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)
      atTop (𝓝 θ₀) := by
    simpa using (tendsto_const_nhds (x := θ₀)).add (hσ.smul_const h)
  exact ht.eventually hK

/-- The local count lower bound yields relative compact risk at least one
when its exact constant is positive and continuous at an interior center. -/
theorem dpCompactFinite_relative_lower_at_interior
    (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {K : Set (E p)} (hθ₀ : θ₀ ∈ interior K)
    (C : E p → ℝ) (hCpos : ∀ θ ∈ K, 0 < C θ)
    (hCcont : ContinuousWithinAt C K θ₀)
    (hCeq : ENNReal.ofReal (C θ₀) =
      dpExpandingWindowValue κ (dpCompactCountInput q (fun _ => B) lam θ₀)
        (fun h => quadraticLoss W (J h)) univ) :
    1 ≤ liminf (fun n => dpCompactRelativeMinimaxRisk (fun θ => categoricalLaw (q θ))
      ψ K C W n (ε n) (δ n)) atTop := by
  let r := fun n => dpCompactRelativeMinimaxRisk (fun θ => categoricalLaw (q θ))
    ψ K C W n (ε n) (δ n)
  have hC0 := hCpos θ₀ (interior_subset hθ₀)
  have he (ξ : ℝ) (hξ : 0 < ξ) :
      ENNReal.ofReal ((C θ₀ + ξ)⁻¹) * ENNReal.ofReal (C θ₀) ≤ liminf r atTop := by
    obtain ⟨a, ha, hball⟩ := Metric.continuousWithinAt_iff.mp hCcont ξ hξ
    let S := K ∩ Metric.ball θ₀ a
    have hS : S ∈ 𝓝 θ₀ := inter_mem (mem_interior_iff_mem_nhds.mp hθ₀)
      (Metric.ball_mem_nhds _ ha)
    have hlow := dpCompactFinite_minimax_lower_of_mem_nhds q θ₀ B hq ψ J hψ W hW
      ε δ hε hδ hτ hlam hshare hS
    rw [← hCeq] at hlow
    apply (mul_le_mul_right hlow (ENNReal.ofReal ((C θ₀ + ξ)⁻¹))).trans
    rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hs : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      unfold dpSigmaSq; positivity
    have hi := scaled_localMinimax_le_dpCompactRelativeMinimax
      (fun θ => categoricalLaw (q θ)) ψ (show S ⊆ K from inter_subset_left)
      C W hs (add_pos hC0 hξ) (fun θ hθ =>
        ⟨hCpos θ hθ.1, by
          have hh := hball hθ.1 hθ.2
          rw [Real.dist_eq] at hh
          linarith [(abs_lt.mp hh).2]⟩)
    convert hi using 1 <;> first
    | rfl
    | rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_rev]
  have ht : Tendsto (fun j : ℕ => ENNReal.ofReal ((C θ₀ + 1 / ((j : ℝ) + 1))⁻¹) *
      ENNReal.ofReal (C θ₀)) atTop (𝓝 1) := by
    have hi := (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).inv₀ (by simpa using hC0.ne')
    have hm := ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto _ |>.comp hi)
      (Or.inr ENNReal.ofReal_ne_top : ENNReal.ofReal ((C θ₀ + 0)⁻¹) ≠ 0 ∨
        ENNReal.ofReal (C θ₀) ≠ ⊤)
    simpa only [Function.comp_def, add_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hC0.le), inv_mul_cancel₀ hC0.ne',
      ENNReal.ofReal_one] using hm
  exact le_of_tendsto ht (Eventually.of_forall fun j => he _ (by positivity))

/-- Every point in a set equal to the closure of its interior contributes its
continuous finite count constant to the compact minimax lower bound. This
includes boundary maximizers; compactness is needed only to select a maximum. -/
theorem dpCompactFinite_minimax_lower_on_closure
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {K : Set (E p)} (hregular : K = closure (interior K))
    (hq : ∀ θ ∈ K, HasFDerivAt (fun t => (q t).val)
      (fderiv ℝ (fun t => (q t).val) θ) θ)
    (hψ : ∀ θ ∈ K, HasFDerivAt ψ (fderiv ℝ ψ θ) θ)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (C : E p → ℝ) (hCcont : ContinuousOn C K)
    (hCeq : ∀ θ ∈ K, ENNReal.ofReal (C θ) = dpExpandingWindowValue κ
      (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam θ)
      (fun h => quadraticLoss W (fderiv ℝ ψ θ h)) univ) :
    ∀ θ ∈ K, ENNReal.ofReal (C θ) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk (fun t => categoricalLaw (q t)) ψ n (ε n) (δ n) W K) atTop := by
  intro θ hθ
  obtain ⟨t, ht, hlim⟩ := mem_closure_iff_seq_limit.mp (hregular ▸ hθ)
  have hCt := (hCcont θ hθ).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hlim, Eventually.of_forall fun n => interior_subset (ht n)⟩)
  apply le_of_tendsto (ENNReal.continuous_ofReal.tendsto _ |>.comp hCt)
  apply Eventually.of_forall
  intro n
  dsimp only [Function.comp_def]
  rw [hCeq (t n) (interior_subset (ht n))]
  exact dpCompactFinite_minimax_lower_of_mem_nhds q (t n) _
    (hq (t n) (interior_subset (ht n))) ψ _ (hψ (t n) (interior_subset (ht n))) W hW
    ε δ hε hδ hτ hlam hshare (mem_interior_iff_mem_nhds.mp (ht n))

end FormalDP
