import Mathlib.MeasureTheory.Measure.SeparableMeasure
import FormalDP.Statistics.Decision.NoData
import FormalDP.Statistics.Models.GridFluctuation
import FormalDP.Statistics.Models.SobolevRadius
import FormalDP.Papers.FederatedVanTrees.Functional.WeakSobolevRates

/-!
# Exact risk on a fixed grid with only spatial L² control

The spatial L² comparison class contains distributions for which the full radius is necessary,
regardless of sample size and privacy. The two distributions may vary
with the grid. Their random curves have a bounded L² deviation from
the mean and can even be chosen smooth for a positive deviation radius.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Resolution TrigonometricSystem Sobolev RandomCurve GridSignals

namespace CurveRates
variable {ι : Type*} [Fintype ι] {k : ℕ} (t : Fin k → Box 1) (n : ι → ℕ)
local notation "Curve" => RandomCurve (uniform 1)
local notation "Result" => Lp ℝ 2 (uniform 1)
local notation "Row" => Dataset (E 1) k
local notation "Seed" => Box 1 × Dataset (E 1) k

/-- The pooled, unprivatized data in the common design experiment. -/
def gridData (P : Curve) : Measure ((i : ι) → Dataset Row (n i)) :=
  Measure.pi fun i => iidLaw (P.common t) (n i)

instance (P : Curve) : IsProbabilityMeasure (gridData t n P) := by
  unfold gridData
  infer_instance

private def gridSeed (k : ℕ) (n : ι → ℕ) :=
  Measure.pi fun i => iidLaw ((uniform 1).prod (noise k)) (n i)

private def pooled (v : Seed → Row) (z : (i : ι) → Dataset Seed (n i)) :
    (i : ι) → Dataset Row (n i) := fun i j => v (z i j)

omit [Fintype ι] in
private theorem measurable_pooled {v : Seed → Row} (hv : Measurable v) : Measurable (pooled n v) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    hv.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

private theorem gridSeed_map (f b : Signal) (c : ℝ) (m : ℕ) :
    (gridSeed k n).map (pooled n ((GridSignals.variation f b c m).gridRead t)) =
      gridData t n (GridSignals.variation f b c m) := by
  let P := (uniform 1).prod (noise k)
  let v : Seed → Row := (GridSignals.variation f b c m).gridRead t
  have hv : Measurable v := (GridSignals.variation f b c m).gridRead_measurable t
  let A (i : ι) (x : Dataset Seed (n i)) : Dataset Row (n i) := fun j => v (x j)
  have hA (i : ι) : Measurable (A i) :=
    Measurable.of_eval fun j => hv.comp (measurable_pi_apply j)
  haveI prob (i : ι) : IsProbabilityMeasure ((iidLaw P (n i)).map (A i)) :=
    (Measure.isProbabilityMeasure_map_iff (hA i).aemeasurable).mpr inferInstance
  refine (Measure.pi_map_pi (μ := fun i => iidLaw P (n i)) (f := A)
    (fun i => (hA i).aemeasurable)).trans ?_
  exact congrArg Measure.pi (funext fun i => iidLaw_map P (n i) _ hv)

variable {S : Set Signal} {R B : ℝ} {U : Set (RandomCurve (uniform 1))}
    (hB : 0 ≤ B) (h₁ : flat 1 R ∈ S) (h₂ : flat 1 (-R) ∈ S)
    (hu : ∀ P ∈ admissible S B, (0 < B → SmoothPaths P) → P ∈ U)

include hB h₁ h₂ hu in
/-- Uniformly over any finite number of curves and any finite grid.
The estimator may randomize after seeing all individual measurements. -/
theorem grid_pooled_lower {Z : Type*} [MeasurableSpace Z]
    (K : Kernel ((i : ι) → Dataset Row (n i)) Z) [IsMarkovKernel K]
    {δ : Z → Lp ℝ 2 (uniform 1)} (hδ : Measurable δ) :
    ENNReal.ofReal (R^2) ≤ ⨆ P ∈ U, ∫⁻ y, ENNReal.ofReal (‖δ y - P.mean.toLp‖^2)
      ∂(gridData t n P).bind K := by
  obtain ⟨b,hb,he⟩ := alternatives t hB h₁ h₂
  letI : IsProbabilityMeasure (gridSeed k n) := by unfold gridSeed; infer_instance
  let f (c : ℝ) (m : ℕ) := pooled n ((curve (b m) c m).gridRead t)
  have hm (c : ℝ) (m : ℕ) : Measurable (f c m) :=
    measurable_pooled n ((curve (b m) c m).gridRead_measurable t)
  refine twoPoint_coupled_limit (gridData t n) U (fun P => P.mean.toLp)
    (θ := fun m => curve (b m) R m) (ξ := fun m => curve (b m) (-R) m)
    (fun m => hu _ (hb m).1 (fun h => ((hb m).2.2 h).1))
    (fun m => hu _ (hb m).2.1 (fun h => ((hb m).2.2 h).2))
    (gridSeed k n) (hm R) (hm (-R)) (fun m => gridSeed_map t n _ _ R m)
    (fun m => gridSeed_map t n _ _ (-R) m) (Eventually.of_forall fun z => ?_)
    (fun _ => (flat_distance 1 R).ge) K hδ
  have hs : ∀ᶠ m in atTop, ∀ i j, (curve (b m) R m).gridRead t (z i j) =
      (curve (b m) (-R) m).gridRead t (z i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => he (z i j)
  exact hs.mono fun _ h => funext fun i => funext fun j => h i j

/-- Infimum over all randomized estimators with access to the full data. -/
def pooledRisk (U : Set Curve) : ℝ≥0∞ :=
  ⨅ K : Kernel ((i : ι) → Dataset Row (n i)) Result, ⨅ _ : IsMarkovKernel K,
    ⨆ P ∈ U, ∫⁻ y, ENNReal.ofReal (‖y - P.mean.toLp‖^2) ∂(gridData t n P).bind K

include hB h₁ h₂ hu in
theorem pooled_exact (h : ∀ P ∈ U, ‖P.mean.toLp‖^2 ≤ R^2) :
    pooledRisk t n U = ENNReal.ofReal (R^2) := by
  refine le_antisymm ?_ (le_iInf fun K => le_iInf fun hK =>
    grid_pooled_lower t n hB h₁ h₂ hu K measurable_id)
  let K := Kernel.const ((i : ι) → Dataset Row (n i)) (Measure.dirac (0 : Result))
  refine iInf_le_of_le K (iInf_le_of_le (inferInstance : IsMarkovKernel K)
    (iSup₂_le fun P hP => ?_))
  have hm : (gridData t n P).bind K = Measure.dirac (0 : Result) := by
    simp [K]
  rw [hm,lintegral_dirac]
  simpa only [zero_sub,norm_neg] using ENNReal.ofReal_le_ofReal (h P hP)

variable (hU : ∀ P ∈ admissible S B, (0 < B →
    (Continuous P.mean.eval → ContinuousPaths P) ∧ (Smooth P.mean → SmoothPaths P)) → P ∈ U)
    (hS : ∀ P ∈ U, P.mean ∈ S)

include hB hU in
/-- Each mean can be held fixed while the full data eventually coincide
with the same measurement noise. This includes nonsymmetric mean classes. -/
theorem grid_reference_lower {Z : Type*} [MeasurableSpace Z]
    (K : Kernel ((i : ι) → Dataset Row (n i)) Z) [IsMarkovKernel K]
    {δ : Z → Lp ℝ 2 (uniform 1)} (hδ : Measurable δ) :
    noDataRisk S RegressionFunction.toLp ≤
      ⨆ P ∈ U, ∫⁻ y, ENNReal.ofReal (‖δ y - P.mean.toLp‖^2) ∂(gridData t n P).bind K := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : IsProbabilityMeasure (gridSeed k n) := by unfold gridSeed; infer_instance
  letI : MeasureTheory.IsSeparable (uniform 1) := isSeparable_of_sigmaFinite _
  refine noDataRisk_le_of_coupling (gridData t n) U (fun P => P.mean.toLp)
    S RegressionFunction.toLp (gridSeed k n) (measurable_pooled n measurable_snd)
    (fun f hf => ?_) K hδ
  obtain ⟨b,hb,he⟩ := noise_limit t hB hf
  let P (m : ℕ) := GridSignals.variation f (b m) 1 m
  refine ⟨P,fun m => pooled n ((P m).gridRead t),fun m =>
    ⟨hU _ (hb m).1 (hb m).2, rfl, measurable_pooled n ((P m).gridRead_measurable t),
      gridSeed_map t n f (b m) 1 m⟩,Eventually.of_forall fun z => ?_⟩
  have hs : ∀ᶠ m in atTop, ∀ i j, (P m).gridRead t (z i j) = (z i j).2 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => he (z i j)
  exact hs.mono fun _ h => funext fun i => funext fun j => h i j

include hB hU hS in
theorem pooled_eq_noData_of :
    pooledRisk t n U = noDataRisk S RegressionFunction.toLp := by
  refine le_antisymm (le_iInf fun y => ?_) (le_iInf fun K => le_iInf fun hK =>
    grid_reference_lower t n hB hU K measurable_id)
  let K := Kernel.const ((i : ι) → Dataset Row (n i)) (Measure.dirac y)
  refine iInf_le_of_le K (iInf_le_of_le (inferInstance : IsMarkovKernel K)
    (iSup₂_le fun P hP => ?_))
  have hm : (gridData t n P).bind K = Measure.dirac y := by simp [K]
  rw [hm,lintegral_dirac]
  exact le_iSup₂_of_le _ (hS _ hP) le_rfl

include hB in
theorem pooled_eq_noData (S : Set Signal) :
    pooledRisk t n (admissible S B) = noDataRisk S RegressionFunction.toLp :=
  pooled_eq_noData_of t n hB (fun _ h _ => h) (fun _ h => h.1)

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

include hB h₁ h₂ hu in
theorem common_lower_of_flat (ρ : ι → ℝ) :
    ENNReal.ofReal (R^2) ≤ risk (Y := fun _ => Row) n ρ U (fun P _ => P.common t)
      RandomCurve.mean := by
  unfold risk federatedMinimaxRisk
  exact le_iInf fun P => grid_pooled_lower t n hB h₁ h₂ hu
    (P.protocol.releaseKernel P.rounds) P.measurable

include hB h₁ h₂ hu in
theorem common_exact_of_flat {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (h : ∀ P ∈ U, ‖P.mean.toLp‖^2 ≤ R^2) :
    risk (Y := fun _ => Row) n ρ U (fun P _ => P.common t) RandomCurve.mean =
      ENNReal.ofReal (R^2) := by
  refine le_antisymm ?_ (common_lower_of_flat t n hB h₁ h₂ hu ρ)
  haveI prob (P : Curve) (i : ι) : IsProbabilityMeasure (iidLaw (P.common t) (n i)) :=
    iidLaw_isProbability _ _
  unfold risk
  apply federatedMinimaxRisk_le_const hρ 0
  intro P hP
  simpa only [zero_sub,norm_neg] using h P hP

include hB hU hS in
theorem common_eq_noData_of {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    risk (Y := fun _ => Row) n ρ U (fun P _ => P.common t) RandomCurve.mean =
      noDataRisk S RegressionFunction.toLp := by
  haveI prob (P : Curve) (i : ι) : IsProbabilityMeasure (iidLaw (P.common t) (n i)) :=
    iidLaw_isProbability _ _
  unfold risk federatedMinimaxRisk
  refine le_antisymm (le_iInf fun y => ?_) (le_iInf fun P => grid_reference_lower t n hB hU
    (P.protocol.releaseKernel P.rounds) P.measurable)
  refine iInf_le_of_le (InteractiveEstimator.constant n hρ y) (iSup₂_le fun P hP => ?_)
  rw [InteractiveEstimator.constant_risk]
  exact le_iSup₂_of_le _ (hS _ hP) le_rfl

include hB in
/-- The original model with an arbitrary set of possible means has
exactly the same minimax value as the experiment with no data. -/
theorem common_eq_noData (S : Set Signal) {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    commonRiskOn S B t n ρ = noDataRisk S RegressionFunction.toLp :=
  common_eq_noData_of t n hB (fun _ h _ => h) (fun _ h => h.1) hρ

theorem common_continuous_eq_noData {ρ : ι → ℝ} (hp : 0 < B) (hρ : ∀ i, 0 ≤ ρ i)
    (hc : ∀ f ∈ S, Continuous f.eval) :
    risk (Y := fun _ => Row) n ρ {P ∈ admissible S B | ContinuousPaths P}
      (fun P _ => P.common t) RandomCurve.mean = noDataRisk S RegressionFunction.toLp :=
  common_eq_noData_of t n (S := S) (U := {P ∈ admissible S B | ContinuousPaths P}) hp.le
    (fun _ h hs => ⟨h,(hs hp).1 (hc _ h.1)⟩) (fun _ h => h.1.1) hρ

include hB in
theorem common_symmetric {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hs : ∀ f ∈ S, ∃ g ∈ S, g.toLp = -f.toLp) :
    commonRiskOn S B t n ρ = ⨆ f ∈ S, ENNReal.ofReal (‖f.toLp‖^2) := by
  rw [common_eq_noData t n hB S hρ]
  exact noDataRisk_symmetric hs

section
variable {q : ℕ} {α : ℝ} {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
include hB hρ

theorem common_fourier (q : ℕ) (α R : ℝ) :
    commonRisk q α R B t n ρ = ⨆ f ∈ ball 1 q α R, ENNReal.ofReal (‖f.toLp‖^2) :=
  common_symmetric t n hB hρ (ball_symmetric 1 q α R)

theorem common_periodic (hα : 0 ≤ α) (R : ℝ) :
    commonRisk 1 α R B t n ρ = ENNReal.ofReal (R^2) :=
  common_exact_of_flat t n hB (flat_mem_ball (c := R) le_rfl) (flat_mem_ball (neg_sq R).le)
    (fun _ h _ => h) hρ (fun _ h => periodic_norm hα h.1)

/-- The unit-period formula changes for a normalized extension to a
larger torus. This holds even with positive smoothness and finite radii. -/
theorem common_extension (hq : 2 ≤ q) (hα : 0 ≤ α) (hR : R ≠ 0) :
    commonRisk q α R B t n ρ ∈ Set.Ioc (ENNReal.ofReal (R^2)) (ENNReal.ofReal (q * R^2)) := by
  rw [common_fourier t n hB hρ]
  obtain ⟨f,hf,hn⟩ := exists_above_radius hq α hR
  constructor
  · exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ((sq_nonneg _).trans_lt hn)).mpr hn)
      (le_iSup₂_of_le f hf le_rfl)
  · refine iSup₂_le fun g hg => ENNReal.ofReal_le_ofReal ?_
    simpa using ball_norm (by omega : 0 < q) hα hg

theorem common_intrinsic (α R : ℝ) :
    commonRiskOn (intrinsicBall 1 α R) B t n ρ = ENNReal.ofReal (R^2) :=
  common_exact_of_flat t n hB (flat_mem_intrinsic (c := R) le_rfl) (flat_mem_intrinsic (neg_sq R).le)
    (fun _ h _ => h) hρ (fun _ h => differenceBall_norm h.1)

end

end CurveRates
open CurveRates
namespace WeakSobolevRates
variable {ι : Type*} [Fintype ι] {k : ℕ} (α R : ℝ) {B : ℝ}
    (t : Fin k → Box 1) (n : ι → ℕ)

/-- Strengthen the path condition while keeping the same pointwise
mean and the same almost sure bound on the spatial L² deviation. -/
def smoothClass (α R B : ℝ) :=
  {P ∈ admissible (weakBall 1 α R) B | SmoothPaths P}

theorem pooled_common_exact (hB : 0 ≤ B) :
    pooledRisk t n (admissible (weakBall 1 α R) B) = ENNReal.ofReal (R^2) :=
  pooled_exact t n hB (flat_mem (c := R) le_rfl) (flat_mem (neg_sq R).le)
    (fun _ h _ => h) (fun _ h => weakBall_norm h.1)

theorem pooled_smooth_exact (hB : 0 < B) :
    pooledRisk t n (smoothClass α R B) = ENNReal.ofReal (R^2) :=
  pooled_exact t n hB.le (flat_mem (c := R) le_rfl) (flat_mem (neg_sq R).le)
    (fun _ h hs => ⟨h,hs hB⟩) (fun _ h => weakBall_norm h.1.1)

/-- A rate tending to zero cannot hold uniformly, even if the client
count, sample sizes and grid are all allowed to grow. The supremum over
laws is taken afresh at each design, as in minimax risk. -/
theorem pooled_no_vanishing_rate (hR : R ≠ 0) (hB : 0 < B)
    (m k : ℕ → ℕ) (u : ∀ j, Fin (k j) → Box 1) (N : ∀ j, Fin (m j) → ℕ)
    {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (nhds 0)) :
    ∀ᶠ j in atTop, r j < pooledRisk (u j) (N j) (smoothClass α R B) := by
  have hp : 0 < ENNReal.ofReal (R^2) := ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hR)
  filter_upwards [hr.eventually (gt_mem_nhds hp)] with j hj
  rw [pooled_smooth_exact α R (u j) (N j) hB]
  exact hj

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ρ : ι → ℝ}

/-- Under spatial L² control alone, the complete worst-case
risk is the squared radius on every finite common design. -/
theorem common_exact (hB : 0 ≤ B) (hρ : ∀ i, 0 ≤ ρ i) :
    commonRiskOn (weakBall 1 α R) B t n ρ = ENNReal.ofReal (R^2) :=
  common_exact_of_flat t n hB (flat_mem (c := R) le_rfl) (flat_mem (neg_sq R).le)
    (fun _ h _ => h) hρ (fun _ h => weakBall_norm h.1)

/-- For a strictly positive deviation bound, even restricting all paths
to smooth functions leaves the same obstruction. -/
theorem common_smooth_exact (hB : 0 < B) (hρ : ∀ i, 0 ≤ ρ i) :
    risk (Y := fun _ => Dataset (E 1) k) n ρ (smoothClass α R B)
      (fun P _ => P.common t) RandomCurve.mean = ENNReal.ofReal (R^2) :=
  common_exact_of_flat t n (S := weakBall 1 α R) (U := smoothClass α R B) hB.le
    (flat_mem (c := R) le_rfl) (flat_mem (neg_sq R).le)
    (fun _ h hs => ⟨h,hs hB⟩) hρ (fun _ h => weakBall_norm h.1.1)

end WeakSobolevRates

end FormalDP
end
