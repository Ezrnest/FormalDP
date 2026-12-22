import FormalDP.Papers.PreciseEfficiency.LowerBounds.ApproximateDP
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.ProfilePair

/-!
# Papers / PreciseEfficiency / LowerBounds / DP / ProfileSequence

Sequence-level assembly for finite profile-pair certificates.  The profile
kernel may depend on both the sample size and the feasible estimator.  This
is the form needed when a finite-dimensional profile limit is supplied by a
separate contraction argument; the theorem deliberately stops at a pair and
does not construct a full tangent-space kernel.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal RealInnerProductSpace Topology

namespace FormalDP

variable {p : ℕ}

/-! ### Moving profile pair to minimax -/

/- A sequence of finite profile-pair lower bounds survives the moving-window
minimax liminf.  The profile risk bridge is quantified over every feasible
estimator at every sample size, so the global approximate-DP candidate class
is preserved exactly. -/
theorem approxDPMinimaxRisk_liminf_ge_profilePair_sequence
    {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (target : Θ → E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (a b : ℕ → Θ) (T : ℕ → Set Θ)
    (ha : ∀ᶠ n in atTop, a n ∈ T n)
    (hb : ∀ᶠ n in atTop, b n ∈ T n)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (profile : ∀ n (K : EstimatorKernel X n p),
      IsApproxDP K (ε n) (δ n) → ProfileKernel κ (E p) (E p))
    (hRiskA : ∀ n (K : EstimatorKernel X n p)
      (hK : IsApproxDP K (ε n) (δ n)),
      profileRisk (profile n K hK) (Measure.dirac (target (a n)))
          (fun z => quadraticLoss W (target (a n)) z) ≤
        quadraticRisk K (iidLaw (P (a n)) n) W (target (a n)))
    (hRiskB : ∀ n (K : EstimatorKernel X n p)
      (hK : IsApproxDP K (ε n) (δ n)),
      profileRisk (profile n K hK) (Measure.dirac (target (b n)))
          (fun z => quadraticLoss W (target (b n)) z) ≤
        quadraticRisk K (iidLaw (P (b n)) n) W (target (b n)))
    {C : ℝ≥0∞}
    (hpair : Tendsto
      (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        (ENNReal.ofReal (⟪target (a n) - target (b n),
            W (target (a n) - target (b n))⟫ / 8) *
          (1 - ENNReal.ofReal
            (dpProfileOmega κ (dist (target (a n)) (target (b n)))))))
      atTop (𝓝 C)) :
    C ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop := by
  have hpoint : ∀ᶠ n in atTop,
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          (ENNReal.ofReal (⟪target (a n) - target (b n),
              W (target (a n) - target (b n))⟫ / 8) *
            (1 - ENNReal.ofReal
              (dpProfileOmega κ (dist (target (a n)) (target (b n)))))) ≤
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          approxDPMinimaxRisk P target n (ε n) (δ n) W (T n) := by
    filter_upwards [ha, hb] with n ha_n hb_n
    have hmin := approxDPMinimaxRisk_ge_profilePair_of_risk_bridge
      P target W hW n (ε n) (δ n) hκ hκ1 (a n) (b n) (T n)
      ha_n hb_n (fun K hK => profile n K hK)
      (hRiskA n) (hRiskB n)
    exact mul_le_mul_right hmin (ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)))
  calc
    C = liminf
        (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          (ENNReal.ofReal (⟪target (a n) - target (b n),
              W (target (a n) - target (b n))⟫ / 8) *
            (1 - ENNReal.ofReal
              (dpProfileOmega κ (dist (target (a n)) (target (b n))))))) atTop :=
      hpair.liminf_eq.symm
    _ ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop :=
      liminf_le_liminf hpoint (by isBoundedDefault) (by isBoundedDefault)

/-! ### Profile Bayes to minimax -/

/- The full profile/Bayes interface is kept as a strict adapter.  A separate
profile-limit argument must provide the first hypothesis; this theorem only
turns profile risk domination into the iid Bayes premise consumed by the
approximate-DP minimax quantifier. -/
theorem approxDP_localMinimax_liminf_of_profile_bayes_sequences
    {X : Type*} [MeasurableSpace X]
    (P : E p → Measure X) (θ₀ : E p)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (R τ : ℕ → ℝ≥0) (W : E p →L[ℝ] E p)
    (π : ℕ → Measure (E p)) [∀ n, IsProbabilityMeasure (π n)]
    (hT : ∀ᶠ n in atTop, ∀ᵐ θ ∂π n,
      θ ∈ localParameterWindow θ₀ (R n) (τ n))
    {κ : ℝ}
    (profile : ∀ n, {K : EstimatorKernel X n p //
      IsApproxDP K (ε n) (δ n)} → ProfileKernel κ (E p) (E p))
    {C : ℝ≥0∞}
    (hProfileBayes : ∀ K : ∀ n, {K : EstimatorKernel X n p //
      IsApproxDP K (ε n) (δ n)},
      C ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ∫⁻ θ, profileRisk (profile n (K n)) (Measure.dirac θ)
          (fun z => quadraticLoss W θ z) ∂π n) atTop)
    (hRiskBridge : ∀ K : ∀ n, {K : EstimatorKernel X n p //
      IsApproxDP K (ε n) (δ n)}, ∀ n θ,
      profileRisk (profile n (K n)) (Measure.dirac θ)
          (fun z => quadraticLoss W θ z) ≤
        iidQuadraticRisk P id (K n).val W θ) :
    C ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
      approxDPMinimaxRisk P id n (ε n) (δ n) W
        (localParameterWindow θ₀ (R n) (τ n))) atTop := by
  have hBayes : ∀ K : ∀ n, {K : EstimatorKernel X n p //
      IsApproxDP K (ε n) (δ n)},
      C ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ∫⁻ θ, iidQuadraticRisk P id (K n).val W θ ∂π n) atTop := by
    intro K
    apply (hProfileBayes K).trans
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [] with n
    have hintegral :
        (∫⁻ θ, profileRisk (profile n (K n)) (Measure.dirac θ)
            (fun z => quadraticLoss W θ z) ∂π n) ≤
          ∫⁻ θ, iidQuadraticRisk P id (K n).val W θ ∂π n := by
      exact lintegral_mono (fun θ => hRiskBridge K n θ)
    simpa [mul_comm] using
      (mul_le_mul_right hintegral
        (ENNReal.ofReal (dpSigmaSq n (ε n) (δ n))))
  exact approxDP_localMinimax_liminf_of_bayes_sequences P θ₀ ε δ hε hδ
    R τ W π hT C hBayes

end FormalDP
