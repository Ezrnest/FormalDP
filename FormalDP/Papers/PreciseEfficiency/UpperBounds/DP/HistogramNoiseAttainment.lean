import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramAttainment
import FormalDP.PrivateStatistics.Risk.ProfileNoise

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramNoiseAttainment

This module supplies the finite-dimensional centered-noise specialization of
the generic histogram attainment bridge.  The query, its calibrated
replacement radius, and the uniform candidate window remain explicit.  The
noise law contributes its weighted second moment through the exact additive
risk identity, so the resulting statement is a finite-histogram upper-bound
interface rather than an unproved projective or uniform attainment theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X Θ : Type*} [MeasurableSpace X] {d : ℕ}

/-- A sequence of finite-dimensional centered-noise histogram releases gives
an approximate-DP minimax upper bound when the query error is uniformly
bounded on a candidate window.  The theorem makes the two finite-sample
obligations visible: calibrated query sensitivity proves privacy, while the
operator-norm query term and the noise second moment control risk. -/
theorem approxDP_finiteHistogram_centeredNoise_attainment_bridge
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (target : Θ → E d) (ε δ : ℕ → ℝ) (κ : ℝ)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (T U : ℕ → Set Θ) (a R : ℕ → ℝ) (C : ℝ)
    (q : ∀ n : ℕ, Dataset X n → E d)
    (hq : ∀ n, Measurable (q n))
    (N : ∀ n : ℕ, FiniteDimensionalCenteredNoise d)
    (hprofile : ∀ n : ℕ, ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      (N n).noiseKernel x A ≤
        profileFactor κ (dist x y) * (N n).noiseKernel y A +
          profileDefect κ (dist x y))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hSens : ∀ n, ∀ S T : Dataset X n, Adjacent S T →
      dist (q n S) (q n T) ≤ dpCalibratedEta κ (ε n) (δ n))
    (hwindow : ∀ n, T n ⊆ U n)
    (hR : ∀ n θ, θ ∈ U n →
      0 ≤ R n ∧ ∀ S : Dataset X n, ‖q n S - target θ‖ ≤ R n)
    (ha : ∀ n, 0 ≤ a n)
    (hquery : Tendsto (fun n => a n * (‖W‖ * R n ^ 2))
      atTop (𝓝 0))
    (hnoise : Tendsto (fun n => a n * (N n).weightedSecondMoment W)
      atTop (𝓝 C)) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop ≤
      ENNReal.ofReal C := by
  let M : ∀ n : ℕ, Mechanism X (E d) n := fun n =>
    (N n).mechanism (q n) (hq n)
  have hM : ∀ n, IsApproxDP (M n) (ε n) (δ n) := by
    intro n
    dsimp [M]
    rw [← (N n).toProfileKernel_mechanism_eq_mechanism κ
      (hprofile n) (q n) (hq n)]
    exact isApproxDP_of_profileKernel_of_calibration
      ((N n).toProfileKernel κ (hprofile n)) (q n) (hq n)
      hκ hκ1 (hε n) (hδ n) (hSens n)
  have hRisk : ∀ n θ, θ ∈ U n →
      mechanismRisk (M n) (iidLaw (P θ) n)
          (fun z => quadraticLoss W (target θ) z) ≤
        ENNReal.ofReal (‖W‖ * R n ^ 2) +
          ENNReal.ofReal ((N n).weightedSecondMoment W) := by
    intro n θ hθ
    obtain ⟨hRn, hbound⟩ := hR n θ hθ
    have hRiskEq := (N n).mechanismRisk_noise_quadratic W hW
      (iidLaw (P θ) n) (q n) (hq n) (target θ)
    have hpoint : ∀ S : Dataset X n,
        ENNReal.ofReal ⟪target θ - q n S,
            W (target θ - q n S)⟫ ≤
          ENNReal.ofReal (‖W‖ * R n ^ 2) := by
      intro S
      let u : E d := target θ - q n S
      have hu : ‖u‖ ≤ R n := by
        dsimp [u]
        simpa [norm_sub_rev] using hbound S
      have hquad : ⟪u, W u⟫ ≤ ‖W‖ * R n ^ 2 := by
        calc
          ⟪u, W u⟫ ≤ ‖u‖ * ‖W u‖ := real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖W‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (W.le_opNorm u) (norm_nonneg u)
          _ = ‖W‖ * ‖u‖ ^ 2 := by ring
          _ ≤ ‖W‖ * R n ^ 2 :=
            mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (norm_nonneg u) hRn).mpr hu)
              (norm_nonneg W)
      dsimp [u] at hquad ⊢
      exact ENNReal.ofReal_le_ofReal hquad
    have hlin :
        (∫⁻ S : Dataset X n, ENNReal.ofReal
          ⟪target θ - q n S, W (target θ - q n S)⟫
          ∂iidLaw (P θ) n) ≤
          ENNReal.ofReal (‖W‖ * R n ^ 2) := by
      calc
        _ ≤ ∫⁻ _ : Dataset X n, ENNReal.ofReal (‖W‖ * R n ^ 2)
            ∂iidLaw (P θ) n := lintegral_mono (hpoint)
        _ = ENNReal.ofReal (‖W‖ * R n ^ 2) := by simp
    calc
      mechanismRisk (M n) (iidLaw (P θ) n)
          (quadraticLoss W (target θ)) =
          (∫⁻ S : Dataset X n, ENNReal.ofReal
            ⟪target θ - q n S, W (target θ - q n S)⟫
            ∂iidLaw (P θ) n) +
            ENNReal.ofReal ((N n).weightedSecondMoment W) := by
        simpa [M] using hRiskEq
      _ ≤ ENNReal.ofReal (‖W‖ * R n ^ 2) +
            ENNReal.ofReal ((N n).weightedSecondMoment W) :=
        add_le_add hlin le_rfl
  apply approxDP_finiteHistogram_profile_attainment_bridge
    P target ε δ W T U a
    (fun n => ‖W‖ * R n ^ 2)
    (fun n => (N n).weightedSecondMoment W) C M
    (fun _ z => z) (fun _ => measurable_id)
    hM hwindow
  · intro n
    exact mul_nonneg (norm_nonneg W) (sq_nonneg (R n))
  · intro n
    exact (N n).weightedSecondMoment_nonneg W hW
  · exact ha
  · exact hRisk
  · exact hquery
  · exact hnoise

end FormalDP
