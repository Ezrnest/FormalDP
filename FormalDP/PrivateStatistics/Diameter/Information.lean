import FormalDP.Privacy.MixtureDensity.PairEnergy
import FormalDP.Statistics.Scores.Transport.RecordOperator
import FormalDP.PrivateStatistics.Diameter.Barycentric
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import FormalDP.Statistics.Scores.Conditional
import FormalDP.Statistics.Scores.Transport.ConditionalScore
import FormalDP.Privacy.MixtureDensity.Density
import FormalDP.Statistics.Scores.Moments.SecondMoment
import FormalDP.Statistics.Diameter.FisherBounds
import FormalDP.Probability.BoundedStatistics
import FormalDP.Statistics.Scores.Basic
import FormalDP.Statistics.Diameter.Region

/-!
# PrivateStatistics / Diameter / Information

Likelihood ratios of fixed-record outputs define operators that bound private Fisher information.
-/

section

/-! RN Hilbert operators for private fixed-record output families. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}

/-- Privacy supplies the component absolute continuity needed by the RN operator pairing. -/
theorem fixedRecordOutput_absolutelyContinuous (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (i : Fin n) (x : X) :
    fixedRecordOutput M i (iidLaw P n) x ≪ M.kernel ∘ₘ iidLaw P n := by
  have he := component_mixture_equivalent_of_renyi
    (fixedRecordOutput M i (iidLaw P n)) P renyiOrderTwo (fun _ _ => 2 * ρ)
    (fun s t => fixedRecordOutput_renyi M hρ hM i (iidLaw P n) renyiOrderTwo s t) x
  rw [fixedRecordOutput_mixture] at he
  exact he.1

/-- Pairing the sum of actual RN Hilbert operators against every output L² test gives
the output-score pairing. Weighted moments retain the manuscript's exact form. -/
theorem rnDensityOperator_sum_pairing (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ)
    (Λ : ∀ i : Fin n, KernelL2Density (fixedRecordOutput M i (iidLaw P n))
      (M.kernel ∘ₘ iidLaw P n))
    (hΛ : ∀ i, AEStronglyMeasurable (Λ i).toFun P)
    (hw : ∀ i, Integrable (fun x => ‖(Λ i).toFun x‖^2 * ‖s.toFun x‖^2) P)
    (a : E p) (g : Lp ℝ 2 (M.kernel ∘ₘ iidLaw P n)) :
    (∑ i : Fin n, ⟪weightedScoreOperator s (Λ i).toFun (hΛ i) (hw i) a, g⟫) =
      ∫ y, ⟪(kernelScore (iidScore s n) M.kernel).toFun y, a⟫ * g y
        ∂(M.kernel ∘ₘ iidLaw P n) := by
  exact rnDensityOperator_sum_pairing_of_ae M s (fun i => (Λ i).toFun) hΛ hw
    (fun i => Filter.Eventually.of_forall (fixedRecordOutput_absolutelyContinuous M hρ hM i))
    (fun i => Filter.Eventually.of_forall (Λ i).represents) a g

/-- The pairing identity identifies the actual L² vector in every score direction. -/
theorem rnDensityOperator_sum_eq_direction (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ)
    (Λ : ∀ i : Fin n, KernelL2Density (fixedRecordOutput M i (iidLaw P n))
      (M.kernel ∘ₘ iidLaw P n))
    (hΛ : ∀ i, AEStronglyMeasurable (Λ i).toFun P)
    (hw : ∀ i, Integrable (fun x => ‖(Λ i).toFun x‖^2 * ‖s.toFun x‖^2) P)
    (a : E p) :
    (∑ i : Fin n, weightedScoreOperator s (Λ i).toFun (hΛ i) (hw i) a) =
      ((kernelScore (iidScore s n) M.kernel).memLp.inner_const a).toLp
        (fun y => ⟪(kernelScore (iidScore s n) M.kernel).toFun y, a⟫) := by
  apply ext_inner_right ℝ
  intro g
  rw [sum_inner, rnDensityOperator_sum_pairing M s hρ hM Λ hΛ hw a g, L2.inner_def]
  apply integral_congr_ae
  have hd : MemLp (fun y => ⟪(kernelScore (iidScore s n) M.kernel).toFun y, a⟫)
      2 (M.kernel ∘ₘ iidLaw P n) :=
    (kernelScore (iidScore s n) M.kernel).memLp.inner_const a
  filter_upwards [hd.coeFn_toLp] with y hy
  change _ = g y * hd.toLp _ y
  rw [hy]
  exact mul_comm _ _

end FormalDP
end

end

section

/-! Actual private fixed-record L² densities and their uniform weighted bounds. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {P : Measure X} [IsProbabilityMeasure P] {n : ℕ}

/-- The sharp order-two bound relative to the true mechanism output law. -/
theorem fixedRecordOutput_renyi_two_le_output (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (i : Fin n) (x : X) :
    renyiDivergence renyiOrderTwo (fixedRecordOutput M i (iidLaw P n) x)
      (M.kernel ∘ₘ iidLaw P n) ≤ (2 * ρ : ℝ) := by
  have he := renyiDivergence_component_mixture_le
    (fixedRecordOutput M i (iidLaw P n)) P renyiOrderTwo (2 * ρ) x
    (fun y => fixedRecordOutput_renyi M hρ hM i (iidLaw P n) renyiOrderTwo x y)
  rwa [fixedRecordOutput_mixture] at he

/-- Canonical L²-valued RN representatives, with existence proved from privacy. -/
def fixedRecordDensityL2 (M : Mechanism X Y n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : IsZCDP M ρ) (i : Fin n) :
    KernelL2Density (fixedRecordOutput M i (iidLaw P n)) (M.kernel ∘ₘ iidLaw P n) :=
  kernelL2DensityOfRenyi (fixedRecordOutput_renyi_two_le_output M hρ hM i)

/-- The original exponential L² norm bound is uniform over every input, including null inputs. -/
theorem fixedRecordDensityL2_norm_sq_le (M : Mechanism X Y n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : IsZCDP M ρ) (i : Fin n) (x : X) :
    ‖(fixedRecordDensityL2 (P := P) M hρ hM i).toFun x‖^2 ≤ Real.exp (2 * ρ) :=
  kernelL2DensityOfRenyi_norm_sq_le _ x

/-- The canonical fixed-record density is strongly measurable as an L²-valued map. -/
theorem fixedRecordDensityL2_stronglyMeasurable (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (i : Fin n) :
    StronglyMeasurable (fixedRecordDensityL2 (P := P) M hρ hM i).toFun :=
  (fixedRecordDensityL2 (P := P) M hρ hM i).stronglyMeasurable

/-- Privacy supplies the manuscript weighted moment condition without extra assumptions. -/
theorem fixedRecordDensityL2_weighted_moment (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (i : Fin n) {p : ℕ} (s : Score P p) :
    Integrable (fun x => ‖(fixedRecordDensityL2 (P := P) M hρ hM i).toFun x‖^2 * ‖s.toFun x‖^2) P :=
  (fixedRecordDensityL2 (P := P) M hρ hM i).weighted_moment_of_bound s
    (fixedRecordDensityL2_stronglyMeasurable M hρ hM i).aestronglyMeasurable
    (fixedRecordDensityL2_norm_sq_le M hρ hM i)
end FormalDP
end

end

section

/-! Global L² diameter bounds for actual private record densities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace FormalDP

/-- Use the sharper of the small-budget asymptotic certificate and a
four-comparison bound valid at every budget. Both are squared diameters. -/
def densityDiameterBound (ρ : ℝ) : ℝ :=
  let κ := Real.exp (2 * ρ) - 1
  if ρ ≤ 1 then min (κ + (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ) (5 / 2 * κ)
  else 5 / 2 * κ

theorem densityDiameterBound_le (ρ : ℝ) :
    densityDiameterBound ρ ≤ 5 / 2 * (Real.exp (2 * ρ) - 1) := by
  unfold densityDiameterBound
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem densityDiameterBound_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < densityDiameterBound ρ := by
  have he : 0 < Real.exp (2 * ρ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  unfold densityDiameterBound
  split_ifs
  · exact lt_min (by positivity) (by positivity)
  · positivity

/-- The normalization differs from sqrt(2ρ) by a budget-only factor tending to one. -/
theorem densityDiameterBound_ratio_tendsto :
    Tendsto (fun ρ : ℝ => Real.sqrt (densityDiameterBound ρ / (2 * ρ)))
      (𝓝[>] 0) (𝓝 1) := by
  have ht := (barycentricRemainder_tendsto.const_add 1).sqrt
  have he : (fun ρ : ℝ => Real.sqrt (densityDiameterBound ρ / (2 * ρ))) =ᶠ[𝓝[>] 0]
      (fun ρ => Real.sqrt (1 + barycentricRemainder ρ)) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      barycentricRemainder_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with ρ hρ hρ1 hr
    have hp : 0 < ρ := hρ
    have hκ : 2 * ρ ≤ Real.exp (2 * ρ) - 1 := by linarith [Real.add_one_le_exp (2 * ρ)]
    have hsmall : 2 * ρ * (1 + barycentricRemainder ρ) ≤ 5 / 2 * (Real.exp (2 * ρ) - 1) := by
      change barycentricRemainder ρ < 1 at hr
      nlinarith
    simp only [densityDiameterBound, ite_eq_left hρ1.le, barycentric_bound_factorization hp, min_eq_left hsmall]
    congr 1
    field_simp
  simpa using ht.congr' he.symm

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {P : Measure X} [IsProbabilityMeasure P] {n : ℕ}


private theorem fixedRecordDensityL2_pair_energy (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (i : Fin n) (x x' : X) :
    ‖(fixedRecordDensityL2 (P := P) M hρ hM i).toFun x -
      (fixedRecordDensityL2 (P := P) M hρ hM i).toFun x'‖^2 =
        ∫ y, (likelihoodRatio (fixedRecordOutput M i (iidLaw P n) x) (M.kernel ∘ₘ iidLaw P n) y -
          likelihoodRatio (fixedRecordOutput M i (iidLaw P n) x') (M.kernel ∘ₘ iidLaw P n) y)^2
          ∂M.kernel ∘ₘ iidLaw P n := by
  rw [real_l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub
    ((fixedRecordDensityL2 (P := P) M hρ hM i).toFun x)
    ((fixedRecordDensityL2 (P := P) M hρ hM i).toFun x'),
    (fixedRecordDensityL2 (P := P) M hρ hM i).represents x,
    (fixedRecordDensityL2 (P := P) M hρ hM i).represents x'] with y hy hx hx'
  simp only [hy, Pi.sub_apply, hx, hx', likelihoodRatio]

/-- A global bound from both directions of the pairwise comparison and the
two comparisons to the actual output law. -/
theorem fixedRecordDensityL2_pair_bound (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (i : Fin n) (x x' : X) :
    ‖(fixedRecordDensityL2 (P := P) M hρ hM i).toFun x -
      (fixedRecordDensityL2 (P := P) M hρ hM i).toFun x'‖^2 ≤
        5 / 2 * (Real.exp (2 * ρ) - 1) := by
  rw [fixedRecordDensityL2_pair_energy]
  exact likelihoodRatio_pair_energy_le _ _ _
    (fixedRecordOutput_renyi M hρ hM i (iidLaw P n) renyiOrderTwo x x')
    (fixedRecordOutput_renyi M hρ hM i (iidLaw P n) renyiOrderTwo x' x)
    (fixedRecordOutput_renyi_two_le_output M hρ hM i x)
    (fixedRecordOutput_renyi_two_le_output M hρ hM i x')

/-- Norm differences use the actual L² equivalence classes, uniformly over all input pairs. -/
theorem fixedRecordDensityL2_norm_sub_sq_le (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hM : IsZCDP M ρ) (i : Fin n) (x x' : X) :
    ‖(fixedRecordDensityL2 (P := P) M hρ.le hM i).toFun x -
      (fixedRecordDensityL2 (P := P) M hρ.le hM i).toFun x'‖^2 ≤ densityDiameterBound ρ := by
  simp only [densityDiameterBound, ite_eq_left hρ1]
  refine le_min ?_ (fixedRecordDensityL2_pair_bound M hρ.le hM i x x')
  rw [fixedRecordDensityL2_pair_energy]
  exact (fixedRecordOutput_actual_energy M P hρ hρ1 hM i x' x).2

/-- Pointwise diameter bound, including inputs with zero marginal probability. -/
theorem fixedRecordDensityL2_diameter_le (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hM : IsZCDP M ρ) (i : Fin n) :
    DiameterLE (fixedRecordDensityL2 (P := P) M hρ.le hM i).toFun
      (Real.sqrt (densityDiameterBound ρ)) := by
  intro x x'
  exact (Real.le_sqrt (norm_nonneg _) (densityDiameterBound_pos hρ).le).mpr
    (fixedRecordDensityL2_norm_sub_sq_le M hρ hρ1 hM i x x')
/-- At zero budget the canonical density family is constant in L². -/
theorem fixedRecordDensityL2_eq_zeroBudget (M : Mechanism X Y n)
    (hM : IsZCDP M 0) (i : Fin n) (x x' : X) :
    (fixedRecordDensityL2 (P := P) M (by norm_num) hM i).toFun x =
      (fixedRecordDensityL2 (P := P) M (by norm_num) hM i).toFun x' := by
  have hl : fixedRecordOutput M i (iidLaw P n) x =
      fixedRecordOutput M i (iidLaw P n) x' := by
    apply measure_eq_of_renyi_two_le_zero
    simpa using fixedRecordOutput_renyi M (by norm_num : (0 : ℝ) ≤ 0) hM i
      (iidLaw P n) renyiOrderTwo x x'
  apply Lp.ext
  filter_upwards [(fixedRecordDensityL2 (P := P) M (by norm_num) hM i).represents x,
    (fixedRecordDensityL2 (P := P) M (by norm_num) hM i).represents x'] with y hy hy'
  rw [hy, hy', hl]

/-- The squared diameter certificate covers the entire closed small-budget interval. -/
theorem fixedRecordDensityL2_norm_sub_sq_le_nonneg (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hM : IsZCDP M ρ) (i : Fin n) (x x' : X) :
    ‖(fixedRecordDensityL2 (P := P) M hρ hM i).toFun x -
      (fixedRecordDensityL2 (P := P) M hρ hM i).toFun x'‖^2 ≤ densityDiameterBound ρ := by
  rcases eq_or_lt_of_le hρ with he | hp
  · subst ρ
    rw [fixedRecordDensityL2_eq_zeroBudget M hM i x x']
    simp [densityDiameterBound]
  · exact fixedRecordDensityL2_norm_sub_sq_le M hp hρ1 hM i x x'

/-- The piecewise certificate controls every nonnegative budget, including zero. -/
theorem fixedRecordDensityL2_norm_sub_sq_le_all (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (i : Fin n) (x x' : X) :
    ‖(fixedRecordDensityL2 (P := P) M hρ hM i).toFun x -
      (fixedRecordDensityL2 (P := P) M hρ hM i).toFun x'‖^2 ≤ densityDiameterBound ρ := by
  by_cases hρ1 : ρ ≤ 1
  · exact fixedRecordDensityL2_norm_sub_sq_le_nonneg M hρ hρ1 hM i x x'
  · simp only [densityDiameterBound, ite_eq_right hρ1]
    exact fixedRecordDensityL2_pair_bound M hρ hM i x x'

/-- Every positive-budget density family admits the same common global normalization. -/
theorem fixedRecordDensityL2_diameter_le_all (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 < ρ) (hM : IsZCDP M ρ) (i : Fin n) :
    DiameterLE (fixedRecordDensityL2 (P := P) M hρ.le hM i).toFun
      (Real.sqrt (densityDiameterBound ρ)) := by
  intro x x'
  exact (Real.le_sqrt (norm_nonneg _) (densityDiameterBound_pos hρ).le).mpr
    (fixedRecordDensityL2_norm_sub_sq_le_all M hρ.le hM i x x')
end FormalDP
end

end

section

/-! Complete private record-operator representation and Fisher/HS identities.
Manuscript: `lem:cond-score-operator`, applied to zCDP output kernels. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}

/-- The actual RN score operator for one record, with all existence conditions discharged. -/
def privateRecordScoreOperator (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (i : Fin n) :
    E p →L[ℝ] Lp ℝ 2 (M.kernel ∘ₘ iidLaw P n) :=
  weightedScoreOperator s (fixedRecordDensityL2 M hρ hM i).toFun
    (fixedRecordDensityL2_stronglyMeasurable M hρ hM i).aestronglyMeasurable
    (fixedRecordDensityL2_weighted_moment M hρ hM i s)

/-- The finite sum equals the entire output-score operator, including the zero-sample case. -/
theorem privateRecordScoreOperator_sum (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    (∑ i : Fin n, privateRecordScoreOperator M s hρ hM i) =
      scoreDirectionOperator (kernelScore (iidScore s n) M.kernel) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [sum_apply]
  exact rnDensityOperator_sum_eq_direction M s hρ hM
      (fun i => fixedRecordDensityL2 M hρ hM i)
      (fun i => (fixedRecordDensityL2_stronglyMeasurable M hρ hM i).aestronglyMeasurable)
      (fun i => fixedRecordDensityL2_weighted_moment M hρ hM i s) a

/-- The record sum takes values in centered L² of the actual output law. -/
theorem privateRecordScoreOperator_sum_centered (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (a : E p) :
    (∫ y, (∑ i : Fin n, privateRecordScoreOperator M s hρ hM i) a y
      ∂(M.kernel ∘ₘ iidLaw P n)) = 0 := by
  rw [privateRecordScoreOperator_sum]
  exact scoreDirectionOperator_centered _ a

/-- The Gram operator of the private record sum is the actual output-score Fisher operator. -/
theorem privateRecordScoreOperator_sum_gram (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    gram (∑ i : Fin n, privateRecordScoreOperator M s hρ hM i) =
      fisherInformation (kernelScore (iidScore s n) M.kernel) := by
  rw [privateRecordScoreOperator_sum, scoreDirectionOperator_gram]

/-- The Hilbert--Schmidt energy is the trace of released Fisher information. -/
theorem privateRecordScoreOperator_sum_hilbertSchmidt (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    hilbertSchmidtNorm (∑ i : Fin n, privateRecordScoreOperator M s hρ hM i)^2 =
      Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) := by
  rw [← trace_operatorMatrix_gram, privateRecordScoreOperator_sum_gram]
end FormalDP
end

end

section

/-! Actual measurable unit-diameter L² statistics for each private record. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {P : Measure X} [IsProbabilityMeasure P] {n : ℕ}

local instance (Q : Measure Y) : MeasurableSpace (Lp ℝ 2 Q) := borel _
local instance (Q : Measure Y) : BorelSpace (Lp ℝ 2 Q) := ⟨rfl⟩
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

/-- The normalized density has a global diameter at most one, with no exceptional inputs. -/
def normalizedDensityStatistic (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 < ρ) (hM : IsZCDP M ρ) (i : Fin n) :
    UnitDiameterStatistic X (Lp ℝ 2 (M.kernel ∘ₘ iidLaw P n)) :=
  statisticOfDiameter (fixedRecordDensityL2 M hρ.le hM i).toFun
    (fixedRecordDensityL2_stronglyMeasurable M hρ.le hM i).measurable
    (Real.sqrt_pos.mpr (densityDiameterBound_pos hρ))
    (fixedRecordDensityL2_diameter_le_all M hρ hM i)

/-- The normalization agrees exactly with the RN density divided by the common scale. -/
theorem normalizedDensityStatistic_apply (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 < ρ) (hM : IsZCDP M ρ) (i : Fin n) (x : X) :
    (normalizedDensityStatistic (P := P) M hρ hM i).toFun x =
      (Real.sqrt (densityDiameterBound ρ))⁻¹ •
        (fixedRecordDensityL2 (P := P) M hρ.le hM i).toFun x := rfl

/-- Normalization produces the finite second moment needed by the original scoreOperator. -/
theorem normalizedDensityStatistic_memLp (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 < ρ) (hM : IsZCDP M ρ) (i : Fin n) :
    MemLp (normalizedDensityStatistic (P := P) M hρ hM i).toFun 2 P :=
  (normalizedDensityStatistic M hρ hM i).memLp P 2
end FormalDP
end

end

section

/-! The actual mean density statistic and the exact output-operator scaling. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}
local instance (Q : Measure Y) : MeasurableSpace (Lp ℝ 2 Q) := borel _
local instance (Q : Measure Y) : BorelSpace (Lp ℝ 2 Q) := ⟨rfl⟩
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

/-- The normalized record statistic has the correspondingly scaled RN score operator. -/
theorem normalizedDensityStatistic_scoreOperator (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) (i : Fin n) :
    scoreOperator s (normalizedDensityStatistic M hρ hM i).toFun
      (normalizedDensityStatistic_memLp M hρ hM i) =
        (Real.sqrt (densityDiameterBound ρ))⁻¹ • privateRecordScoreOperator M s hρ.le hM i := by
  apply ContinuousLinearMap.ext
  intro a
  change (∫ x, ⟪s.toFun x, a⟫ • ((Real.sqrt (densityDiameterBound ρ))⁻¹ •
    (fixedRecordDensityL2 M hρ.le hM i).toFun x) ∂P) =
    (Real.sqrt (densityDiameterBound ρ))⁻¹ •
      ∫ x, ⟪s.toFun x, a⟫ • (fixedRecordDensityL2 M hρ.le hM i).toFun x ∂P
  simp_rw [smul_comm (⟪s.toFun _, a⟫ : ℝ) ((Real.sqrt (densityDiameterBound ρ))⁻¹)]
  exact integral_smul _ _

/-- The actual mean of unit-diameter density statistics; the empty mean is zero. -/
def privateAverageStatistic (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    UnitDiameterStatistic X (Lp ℝ 2 (M.kernel ∘ₘ iidLaw P n)) :=
  UnitDiameterStatistic.average (fun i => normalizedDensityStatistic M hρ hM i)

/-- Exact operator assembly with the common diameter scale, including zero samples. -/
theorem privateAverageStatistic_operator (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    scoreDirectionOperator (kernelScore (iidScore s n) M.kernel) =
      ((n : ℝ) * Real.sqrt (densityDiameterBound ρ)) •
        scoreOperator s (privateAverageStatistic (P := P) M hρ hM).toFun
          ((privateAverageStatistic (P := P) M hρ hM).memLp P 2) := by
  rw [← privateRecordScoreOperator_sum M s hρ.le hM]
  change _ = _ • scoreOperator s (UnitDiameterStatistic.average _).toFun _
  rw [scoreOperator_average]
  simp_rw [normalizedDensityStatistic_scoreOperator]
  rw [← Finset.smul_sum, smul_smul, smul_smul]
  by_cases hn : n = 0
  · subst n
    simp
  · have hD : Real.sqrt (densityDiameterBound ρ) ≠ 0 :=
      (Real.sqrt_pos.mpr (densityDiameterBound_pos hρ)).ne'
    have hc : ((n : ℝ) * Real.sqrt (densityDiameterBound ρ)) * (n : ℝ)⁻¹ *
        (Real.sqrt (densityDiameterBound ρ))⁻¹ = 1 := by
      field_simp
    rw [hc, one_smul]

/-- The mean statistic gives the exact finite-budget Fisher scaling. -/
theorem privateAverageStatistic_fisher (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    fisherInformation (kernelScore (iidScore s n) M.kernel) =
      ((n : ℝ)^2 * densityDiameterBound ρ) •
        gram (scoreOperator s (privateAverageStatistic (P := P) M hρ hM).toFun
          ((privateAverageStatistic (P := P) M hρ hM).memLp P 2)) := by
  rw [← scoreDirectionOperator_gram, privateAverageStatistic_operator M s hρ hM,
    gram_real_smul, mul_pow, Real.sq_sqrt (densityDiameterBound_pos hρ).le]

/-- Released Fisher information is a budget-scaled actual generator of the original region. -/
theorem privateFisher_exists_generator (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    ∃ J ∈ diameterInformationGenerators s,
      fisherInformation (kernelScore (iidScore s n) M.kernel) =
        ((n : ℝ)^2 * densityDiameterBound ρ) • J := by
  refine ⟨_, hilbertStatistic_mem_diameterInformationGenerators s
    (privateAverageStatistic (P := P) M hρ hM), ?_⟩
  exact privateAverageStatistic_fisher M s hρ hM
end FormalDP
end

end

section

/-! Common-factor information-region contraction and its trace consequences.
Manuscript: `thm:diameter-contraction`, `cor:fisher-trace-contraction`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace FormalDP

/-- A common inflation factor, independent of the experiment and mechanism. -/
def privacyContractionFactor (ρ : ℝ) : ℝ :=
  Real.sqrt (densityDiameterBound ρ / (2 * ρ))

theorem privacyContractionFactor_tendsto :
    Tendsto privacyContractionFactor (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  densityDiameterBound_ratio_tendsto

/-- The common inflation factor exactly recovers the finite-budget certificate. -/
theorem privacyContractionFactor_identity {ρ : ℝ} (hρ : 0 < ρ) :
    2 * ρ * privacyContractionFactor ρ ^ 2 = densityDiameterBound ρ := by
  rw [privacyContractionFactor, Real.sq_sqrt (div_nonneg (densityDiameterBound_pos hρ).le
    (by positivity))]
  field_simp

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] {n : ℕ}

/-- The original region, with an explicit budget-only factor tending to one. -/
theorem privateFisher_diameterInformationRegion (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    ∃ J ∈ diameterInformationRegion s,
      fisherInformation (kernelScore (iidScore s n) M.kernel) =
        (2 * ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2) • J := by
  obtain ⟨J, hJ, he⟩ := privateFisher_exists_generator M s hρ hM
  refine ⟨J, subset_closure hJ, ?_⟩
  rw [he]
  congr 1
  calc
    (n : ℝ)^2 * densityDiameterBound ρ =
        (n : ℝ)^2 * (2 * ρ * privacyContractionFactor ρ ^ 2) := by
      rw [privacyContractionFactor_identity hρ]
    _ = _ := by ring

/-- The finite-budget Gamma trace bound, with the same common certificate. -/
theorem privateFisher_trace_le_envelope (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      ((n : ℝ)^2 * densityDiameterBound ρ) * traceInformationEnvelope s := by
  obtain ⟨J, hJ, he⟩ := privateFisher_exists_generator M s hρ hM
  rw [he, map_smul, Matrix.trace_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (diameterInformationRegion_trace_le_envelope s (subset_closure hJ))
    (mul_nonneg (sq_nonneg _) (densityDiameterBound_pos hρ).le)

/-- The input-Fisher trace consequence retains the sharp leading one-half constant. -/
theorem privateFisher_trace_le_fisher (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      ((n : ℝ)^2 * densityDiameterBound ρ / 4) *
        Matrix.trace (operatorMatrix p (fisherInformation s)) := by
  apply (privateFisher_trace_le_envelope M s hρ hM).trans
  convert mul_le_mul_of_nonneg_left (traceInformationEnvelope_le_quarter_fisher s)
    (mul_nonneg (sq_nonneg (n : ℝ)) (densityDiameterBound_pos hρ).le) using 1
  ring
/-- Both manuscript trace bounds use the same budget-only inflation factor. -/
theorem privateFisher_trace_contraction (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    (Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      (2 * ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2) * traceInformationEnvelope s) ∧
    (Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      (ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2 / 2) *
        Matrix.trace (operatorMatrix p (fisherInformation s))) := by
  have he : (n : ℝ)^2 * densityDiameterBound ρ =
      2 * ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2 := by
    rw [← privacyContractionFactor_identity hρ]
    ring
  constructor
  · simpa only [he] using privateFisher_trace_le_envelope M s hρ hM
  · calc
      _ ≤ ((n : ℝ)^2 * densityDiameterBound ρ / 4) *
          Matrix.trace (operatorMatrix p (fisherInformation s)) :=
        privateFisher_trace_le_fisher M s hρ hM
      _ = _ := by rw [he]; ring
end FormalDP
end

end

section

/-! Zero-budget Fisher endpoint and nonnegative-budget region representation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}

/-- A zero-budget record operator vanishes because its density statistic is constant. -/
theorem privateRecordScoreOperator_zeroBudget (M : Mechanism X Y n) (s : Score P p)
    (hM : IsZCDP M 0) (i : Fin n) :
    privateRecordScoreOperator M s (by norm_num) hM i = 0 := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P
  apply ContinuousLinearMap.ext
  intro a
  change (∫ x, ⟪s.toFun x, a⟫ •
    (fixedRecordDensityL2 (P := P) M (by norm_num) hM i).toFun x ∂P) = 0
  simp_rw [fixedRecordDensityL2_eq_zeroBudget M hM i _ x₀]
  rw [integral_smul_const, score_mean_inner, zero_smul]

/-- Zero privacy budget yields exactly zero released Fisher information. -/
theorem privateFisher_zeroBudget (M : Mechanism X Y n) (s : Score P p)
    (hM : IsZCDP M 0) :
    fisherInformation (kernelScore (iidScore s n) M.kernel) = 0 := by
  rw [← scoreDirectionOperator_gram, ← privateRecordScoreOperator_sum M s (by norm_num) hM]
  simp_rw [privateRecordScoreOperator_zeroBudget M s hM]
  simp

/-- The common-factor representation covers the full nonnegative-budget range. -/
theorem privateFisher_diameterInformationRegion_nonneg (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    ∃ J ∈ diameterInformationRegion s,
      fisherInformation (kernelScore (iidScore s n) M.kernel) =
        (2 * ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2) • J := by
  rcases eq_or_lt_of_le hρ with he | hp
  · subst ρ
    refine ⟨0, subset_closure (zero_mem_diameterInformationGenerators s), ?_⟩
    rw [privateFisher_zeroBudget M s hM]
    exact (smul_zero (A := E p →L[ℝ] E p)
      (2 * (0 : ℝ) * (n : ℝ)^2 * privacyContractionFactor 0 ^ 2)).symm
  · exact privateFisher_diameterInformationRegion M s hp hM
/-- Both trace bounds also include the zero-budget endpoint. -/
theorem privateFisher_trace_contraction_nonneg (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    (Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      (2 * ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2) * traceInformationEnvelope s) ∧
    (Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      (ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2 / 2) *
        Matrix.trace (operatorMatrix p (fisherInformation s))) := by
  rcases eq_or_lt_of_le hρ with he | hp
  · subst ρ
    simp [privateFisher_zeroBudget M s hM]
  · exact privateFisher_trace_contraction M s hp hM
end FormalDP
end

end
