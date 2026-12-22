import FormalDP.PrivateStatistics.Risk.ApproximateDPLaplace
import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.UniformRisk

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / LaplaceMinimax

Finite-sample minimax interfaces for the pure-DP additive Laplace release.
The theorem below is an upper bound for a concrete constant-query mechanism;
it does not assert minimax attainment or optimality among all private releases.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FormalDP

/-! ### Scalar constant-query candidate -/

/-- A constant-query Laplace release is a pure-`ε`-DP minimax candidate on any
bounded scalar parameter window.  The query-location error and the Laplace
noise variance are retained separately in the proof and assembled in the
displayed bound. -/
theorem laplaceRelease_constant_approxDP_minimax_le
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (n : ℕ) (ε c R : ℝ) (hε : 0 < ε) (T : Set ℝ)
    (hT : ∀ θ ∈ T, |θ - c| ≤ R) :
    approxDPMinimaxRisk P scalarE1 n ε 0
        (ContinuousLinearMap.id ℝ (E 1)) T ≤
      ENNReal.ofReal (R ^ 2 + 2 * ε⁻¹ ^ 2) := by
  let M := laplaceRelease
    (fun _ : Dataset X n => c) measurable_const ε⁻¹
  have hM : IsApproxDP M ε 0 := by
    dsimp [M]
    apply isApproxDP_laplaceRelease_unit
    · exact hε
    · intro S T hST
      simp
  apply (approxDPMinimaxRisk_le_mechanism P scalarE1 M hM
    scalarE1 scalarE1_measurable (ContinuousLinearMap.id ℝ (E 1)) T).trans
  unfold mechanismWorstCaseRisk
  apply iSup_le
  intro θ
  change mechanismRisk M (iidLaw (P θ.val) n)
      (fun z : ℝ => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
        (scalarE1 θ.val) (scalarE1 z)) ≤ _
  simp_rw [quadraticLoss_scalarE1]
  change mechanismRisk
      (laplaceRelease (fun _ : Dataset X n => c) measurable_const ε⁻¹)
      (iidLaw (P θ.val) n)
      (fun z : ℝ => ENNReal.ofReal ((z - θ.val) ^ 2)) ≤ _
  rw [mechanismRisk_laplaceRelease_additive]
  have hconst :
      (∫⁻ S : Dataset X n,
        ENNReal.ofReal (((fun _ : Dataset X n => c) S - θ.val) ^ 2)
          ∂iidLaw (P θ.val) n) = ENNReal.ofReal ((c - θ.val) ^ 2) := by
    simp
  rw [hconst]
  rw [← ENNReal.ofReal_add (sq_nonneg (c - θ.val)) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hθ := hT θ.val θ.property
  have hR : 0 ≤ R := (abs_nonneg (θ.val - c)).trans hθ
  have hsquares : |θ.val - c| ^ 2 ≤ R ^ 2 :=
    (sq_le_sq₀ (abs_nonneg (θ.val - c)) hR).mpr hθ
  have heq : (c - θ.val) ^ 2 = |θ.val - c| ^ 2 := by
    calc
      (c - θ.val) ^ 2 = (θ.val - c) ^ 2 := by ring
      _ = |θ.val - c| ^ 2 := by rw [sq_abs]
  rw [heq]
  exact add_le_add_left hsquares _


/-- A moving-query pure-DP Laplace release gives the normalized minimax upper
bound on a moving singleton window.  Query sensitivity and finite normalized
query error stay explicit; the Laplace variance identity supplies the constant
`2` without any asymptotic privacy calibration assumption. -/
theorem laplaceRelease_approxDP_minimax_limsup_le_of_query_sequence_term
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (q : ∀ n : ℕ, Dataset X n → ℝ) (hq : ∀ n, Measurable (q n))
    (θ ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n)
    (hSens : ∀ n, ∀ S T : Dataset X n, Adjacent S T →
      |q n S - q n T| ≤ 1)
    (hquery : ∀ n, (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2)
      ∂iidLaw (P (θ n)) n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => (ε n) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2)
          ∂iidLaw (P (θ n)) n).toReal) atTop (𝓝 0)) :
    limsup (fun n => ENNReal.ofReal ((ε n) ^ 2) *
      approxDPMinimaxRisk P scalarE1 n (ε n) 0
        (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) atTop ≤
      ENNReal.ofReal 2 := by
  let M : ∀ n : ℕ, Mechanism X ℝ n := fun n =>
    laplaceRelease (q n) (hq n) (ε n)⁻¹
  have hM : ∀ n, IsApproxDP (M n) (ε n) 0 := by
    intro n
    dsimp [M]
    apply isApproxDP_laplaceRelease_unit
    · exact hε n
    · exact hSens n
  have hupper := approxDP_mechanismSequence_risk_limsup_upperBound
    P scalarE1 ε (fun _ : ℕ => (0 : ℝ))
      (ContinuousLinearMap.id ℝ (E 1))
      (fun n => ({θ n} : Set ℝ))
      (fun n => (ε n) ^ 2) M hM
      (fun _ : ℕ => fun z : ℝ => scalarE1 z)
      (fun _ => scalarE1_measurable)
  apply hupper.trans
  have hM_eq (n : ℕ) : M n = laplaceRelease (q n) (hq n) (ε n)⁻¹ := by rfl
  have hRiskFinite (n : ℕ) :
      (mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))) ≠ ⊤ := by
    rw [hM_eq, mechanismRisk_laplaceRelease_additive]
    exact (ENNReal.add_ne_top).2 ⟨hquery n, ENNReal.ofReal_ne_top⟩
  have hWorstEq (n : ℕ) :
      mechanismWorstCaseRisk P scalarE1 (M n) (fun z : ℝ => scalarE1 z)
        (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ) =
      mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2)) := by
    unfold mechanismWorstCaseRisk
    apply le_antisymm
    · apply iSup_le
      intro u
      have hu : u.val = θ n := Set.mem_singleton_iff.mp u.property
      rw [hu]
      rw [show (fun z : ℝ => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
          (scalarE1 (θ n)) ((fun z : ℝ => scalarE1 z) z)) =
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2)) by
            funext z
            simpa using quadraticLoss_scalarE1 (θ n) z]
    · have hle := le_iSup (fun u : ({θ n} : Set ℝ) =>
        mechanismRisk (M n) (iidLaw (P u.val) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
            (scalarE1 u.val) (scalarE1 z))) ⟨θ n, by simp⟩
      simpa [quadraticLoss_scalarE1] using hle
  have hnoise : Tendsto
      (fun n => (ε n) ^ 2 * (2 * (ε n)⁻¹ ^ 2)) atTop (𝓝 2) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).congr'
    filter_upwards [] with n
    have hεne : ε n ≠ 0 := (hε n).ne'
    field_simp [hεne]
  have hrisk := mechanismRisk_laplaceRelease_dep_scaledRisk_tendsto_of_query_term
    (fun n => iidLaw (P (θ n)) n) q hq θ
      (fun n => (ε n)⁻¹) (fun n => (ε n) ^ 2) 2
      hquery hquery_term hnoise
  have hright :
      limsup (fun n => ENNReal.ofReal ((ε n) ^ 2) *
        mechanismWorstCaseRisk P scalarE1 (M n) (fun z : ℝ => scalarE1 z)
          (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) atTop =
      ENNReal.ofReal 2 := by
    have hright_eq :
        (fun n => ENNReal.ofReal ((ε n) ^ 2) *
          mechanismWorstCaseRisk P scalarE1 (M n) (fun z : ℝ => scalarE1 z)
            (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) =
        (fun n => ENNReal.ofReal ((ε n) ^ 2) *
          ENNReal.ofReal ((mechanismRisk (M n) (iidLaw (P (θ n)) n)
            (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)) := by
      funext n
      rw [hWorstEq n, ENNReal.ofReal_toReal (hRiskFinite n)]
    rw [hright_eq]
    exact limsup_ofReal_mul_ofReal_eq_of_tendsto
      (fun n => (ε n) ^ 2)
      (fun n => (mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      (2 : ℝ)
      (fun n => sq_nonneg _)
      (by simpa [hM_eq] using hrisk)
  exact le_of_eq hright

end FormalDP
