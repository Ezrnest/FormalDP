import FormalDP.PrivateStatistics.Risk.ProfilePair
import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.PrivateStatistics.Risk.ConstrainedMinimax

/-!
# Papers / PreciseEfficiency / LowerBounds / DP / ProfilePair

The profile two-point lower bound is often consumed after a finite-profile
input law has been formed.  This file records the same bound in the
`profileRisk` notation, using Dirac input laws for the two fixed profile
points.  It is only a notation-level bridge: it does not assert a profile
limit, a minimax identity, or attainment by a particular kernel.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace FormalDP

variable {p : ℕ} {κ : ℝ}

/-- The profile pair-risk lower bound read as a sum of `profileRisk`s under
the two fixed input laws `δₓ` and `δᵧ`. -/
theorem ProfileKernel.profileRisk_dirac_pair_lower
    (K : ProfileKernel κ (E p) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x y : E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (⟪x - y, W (x - y)⟫ / 4) *
        (1 - ENNReal.ofReal (dpProfileOmega κ (dist x y))) ≤
      profileRisk K (Measure.dirac x)
        (fun z => quadraticLoss W x z) +
      profileRisk K (Measure.dirac y)
        (fun z => quadraticLoss W y z) := by
  have hpair := K.quadraticRisk_pair_lower hκ hκ1 x y W hW
  simpa [profileRisk] using hpair

/-! A two-point profile minimax consequence -/

/-- On the two-point input set `{x, y}`, at least one of the two Dirac
profile risks pays half of the pair-risk lower bound.  This is the finite
profile minimax bridge used when a profile kernel is evaluated on a fixed
finite pair; it makes no claim about a full tangent-space or all-input
minimax problem. -/
theorem ProfileKernel.profileRisk_dirac_pair_max_lower
    (K : ProfileKernel κ (E p) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x y : E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (⟪x - y, W (x - y)⟫ / 8) *
        (1 - ENNReal.ofReal (dpProfileOmega κ (dist x y))) ≤
      max
        (profileRisk K (Measure.dirac x)
          (fun z => quadraticLoss W x z))
        (profileRisk K (Measure.dirac y)
          (fun z => quadraticLoss W y z)) := by
  have hpair := K.profileRisk_dirac_pair_lower hκ hκ1 x y W hW
  have hsum :
      profileRisk K (Measure.dirac x)
          (fun z => quadraticLoss W x z) +
        profileRisk K (Measure.dirac y)
          (fun z => quadraticLoss W y z) ≤
      max
          (profileRisk K (Measure.dirac x)
            (fun z => quadraticLoss W x z))
          (profileRisk K (Measure.dirac y)
            (fun z => quadraticLoss W y z)) +
        max
          (profileRisk K (Measure.dirac x)
            (fun z => quadraticLoss W x z))
          (profileRisk K (Measure.dirac y)
            (fun z => quadraticLoss W y z)) := by
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have htwice :
      ENNReal.ofReal (⟪x - y, W (x - y)⟫ / 4) *
          (1 - ENNReal.ofReal (dpProfileOmega κ (dist x y))) ≤
        2 * max
          (profileRisk K (Measure.dirac x)
            (fun z => quadraticLoss W x z))
          (profileRisk K (Measure.dirac y)
            (fun z => quadraticLoss W y z)) := by
    exact hpair.trans (by simpa [two_mul, add_comm] using hsum)
  have hhalf :
      (ENNReal.ofReal (⟪x - y, W (x - y)⟫ / 4) *
          (1 - ENNReal.ofReal (dpProfileOmega κ (dist x y)))) / 2 ≤
        max
          (profileRisk K (Measure.dirac x)
            (fun z => quadraticLoss W x z))
          (profileRisk K (Measure.dirac y)
            (fun z => quadraticLoss W y z)) := by
    apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).2
    simpa [mul_comm, two_mul] using htwice
  calc
    ENNReal.ofReal (⟪x - y, W (x - y)⟫ / 8) *
          (1 - ENNReal.ofReal (dpProfileOmega κ (dist x y))) =
        (ENNReal.ofReal (⟪x - y, W (x - y)⟫ / 4) *
          (1 - ENNReal.ofReal (dpProfileOmega κ (dist x y)))) / 2 := by
      have hreal :
          ⟪x - y, W (x - y)⟫ / 8 =
            (⟪x - y, W (x - y)⟫ / 4) / 2 := by
        ring
      rw [hreal, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num only [ENNReal.ofReal_ofNat]
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      ac_rfl
    _ ≤ _ := hhalf

/-! A minimax adapter with an explicit profile-risk bridge -/

/-- A fixed finite profile pair controls any constrained minimax problem when
each feasible estimator has an explicitly supplied profile-kernel risk
bridge at the two parameters.  The bridge hypotheses are deliberately
pointwise in the feasible estimator; they do not assert that all private
experiments admit a profile limit. -/
theorem constrainedMinimaxRisk_ge_profilePair_of_risk_bridge
    {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (target : Θ → E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W)
    (n : ℕ) (feasible : EstimatorKernel X n p → Prop)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (a b : Θ) (T : Set Θ) (ha : a ∈ T) (hb : b ∈ T)
    (profile : ∀ K : EstimatorKernel X n p, feasible K →
      ProfileKernel κ (E p) (E p))
    (hRiskA : ∀ (K : EstimatorKernel X n p) (hK : feasible K),
      profileRisk (profile K hK) (Measure.dirac (target a))
          (fun z => quadraticLoss W (target a) z) ≤
        quadraticRisk K (iidLaw (P a) n) W (target a))
    (hRiskB : ∀ (K : EstimatorKernel X n p) (hK : feasible K),
      profileRisk (profile K hK) (Measure.dirac (target b))
          (fun z => quadraticLoss W (target b) z) ≤
        quadraticRisk K (iidLaw (P b) n) W (target b)) :
    ENNReal.ofReal (⟪target a - target b,
      W (target a - target b)⟫ / 8) *
        (1 - ENNReal.ofReal (dpProfileOmega κ
          (dist (target a) (target b)))) ≤
      constrainedMinimaxRisk P target n feasible W T := by
  rw [le_constrainedMinimaxRisk_iff]
  intro K hK
  have hpair := ProfileKernel.profileRisk_dirac_pair_max_lower
    (profile K hK) hκ hκ1 (target a) (target b) W hW
  have hprofile :
      max
          (profileRisk (profile K hK) (Measure.dirac (target a))
            (fun z => quadraticLoss W (target a) z))
          (profileRisk (profile K hK) (Measure.dirac (target b))
            (fun z => quadraticLoss W (target b) z)) ≤
        max
          (quadraticRisk K (iidLaw (P a) n) W (target a))
          (quadraticRisk K (iidLaw (P b) n) W (target b)) := by
    exact max_le
      ((hRiskA K hK).trans (le_max_left _ _))
      ((hRiskB K hK).trans (le_max_right _ _))
  have hworst :
      max
          (quadraticRisk K (iidLaw (P a) n) W (target a))
          (quadraticRisk K (iidLaw (P b) n) W (target b)) ≤
        worstCaseQuadraticRisk P target K W T := by
    exact max_le
      (le_worstCaseQuadraticRisk P target K W T a ha)
      (le_worstCaseQuadraticRisk P target K W T b hb)
  exact hpair.trans (hprofile.trans hworst)

/-- Approximate-DP specialization of
`constrainedMinimaxRisk_ge_profilePair_of_risk_bridge`.  The only privacy
assumption is the global `(ε,δ)` predicate used by `approxDPMinimaxRisk`; the
finite profile bridge remains an explicit hypothesis for every feasible
estimator. -/
theorem approxDPMinimaxRisk_ge_profilePair_of_risk_bridge
    {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (target : Θ → E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W)
    (n : ℕ) (ε δ : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (a b : Θ) (T : Set Θ) (ha : a ∈ T) (hb : b ∈ T)
    (profile : ∀ K : EstimatorKernel X n p, IsApproxDP K ε δ →
      ProfileKernel κ (E p) (E p))
    (hRiskA : ∀ (K : EstimatorKernel X n p) (hK : IsApproxDP K ε δ),
      profileRisk (profile K hK) (Measure.dirac (target a))
          (fun z => quadraticLoss W (target a) z) ≤
        quadraticRisk K (iidLaw (P a) n) W (target a))
    (hRiskB : ∀ (K : EstimatorKernel X n p) (hK : IsApproxDP K ε δ),
      profileRisk (profile K hK) (Measure.dirac (target b))
          (fun z => quadraticLoss W (target b) z) ≤
        quadraticRisk K (iidLaw (P b) n) W (target b)) :
    ENNReal.ofReal (⟪target a - target b,
      W (target a - target b)⟫ / 8) *
        (1 - ENNReal.ofReal (dpProfileOmega κ
          (dist (target a) (target b)))) ≤
      approxDPMinimaxRisk P target n ε δ W T := by
  simpa only [approxDPMinimaxRisk, constrainedMinimaxRisk] using
    (constrainedMinimaxRisk_ge_profilePair_of_risk_bridge
      P target W hW n (fun K => IsApproxDP K ε δ) hκ hκ1 a b T ha hb
      profile hRiskA hRiskB)

end FormalDP
