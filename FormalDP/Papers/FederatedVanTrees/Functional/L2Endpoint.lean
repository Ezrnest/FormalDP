import FormalDP.Statistics.Models.LocalizedSignals
import FormalDP.PrivateStatistics.FederatedTesting
import FormalDP.Papers.FederatedVanTrees.Functional.WeakSobolevRates

/-!
# Zero smoothness and experiments without effective observations

Under any finite observation design, the L² ball alone permits
opposite signals with full radius whose values eventually agree at
every sampled location. The zero estimator has exactly the minimax
risk. The proof permits atoms and requires no design density bound.
For arbitrary smoothness, opposite constants yield the same exact
risk if no positive-budget site has a nonempty measurement record.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Filter Resolution TrigonometricSystem Sobolev SobolevRegression CurveRates
open RandomCurve

namespace WeakSobolevRates
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : ι → ℝ} {d : ℕ} {R B : ℝ}

section
variable {Θ : Type*} {Y Z : ι → Type*} [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSpace (Z i)]
  {n : ι → ℕ} [MeasurableEq ((i : ι) → Dataset (Y i) (n i))]
  {S : Set Θ} {ν : Θ → (i : ι) → Measure (Y i)}
  {target : Θ → RegressionFunction (uniform d)}

/-- Each observation may use a different random design, error law
and finite number of function evaluations. -/
theorem finite_record_evaluations (hd : 0 < d)
    {ν : Θ → (i : ι) → Fin (n i) → Measure (Y i)}
    (e : RegressionFunction (uniform d) → Θ)
    (he : Set.MapsTo e (weakBall d 0 R) S) (ht : Function.LeftInverse target e)
    (P : (i : ι) → Fin (n i) → Measure (Z i)) [∀ i j, IsProbabilityMeasure (P i j)]
    (V : RegressionFunction (uniform d) → (i : ι) → Fin (n i) → Z i → Y i)
    (hv : ∀ f i j, Measurable (V f i j))
    (hl : ∀ f i j, (P i j).map (V f i j) = ν (e f) i j)
    (k : (i : ι) → Fin (n i) → ℕ)
    (u : (i : ι) → (j : Fin (n i)) → Z i → Fin (k i j) → Box d)
    (h : ∀ i j z f g, (∀ l, f.eval (u i j z l) = g.eval (u i j z l)) →
      V f i j z = V g i j z) :
    ENNReal.ofReal (R^2) ≤ federatedMinimaxRisk (X := Y) n ρ S
      (fun ξ i => Measure.pi (ν ξ i)) (fun ξ => (target ξ).toLp) := by
  let i₀ : Fin d := ⟨0,hd⟩
  let Ω := (i : ι) → Dataset (Z i) (n i)
  let Q : Measure Ω := Measure.pi fun i => Measure.pi (P i)
  haveI : IsProbabilityMeasure Q := Measure.pi.instIsProbabilityMeasure _
  let A (f : RegressionFunction (uniform d)) (i : ι) (x : Dataset (Z i) (n i)) :
      Dataset (Y i) (n i) := fun j => V f i j (x j)
  have hA (f : RegressionFunction (uniform d)) (i : ι) : Measurable (A f i) :=
    Measurable.of_eval fun j => (hv f i j).comp (measurable_pi_apply j)
  let F (f : RegressionFunction (uniform d)) (x : Ω) : (i : ι) → Dataset (Y i) (n i) :=
    fun i => A f i (x i)
  have hm (f : RegressionFunction (uniform d)) : Measurable (F f) :=
    Measurable.of_eval fun i => (hA f i).comp (measurable_pi_apply i)
  have hQ (f : RegressionFunction (uniform d)) :
      Q.map (F f) = Measure.pi fun i => Measure.pi (ν (e f) i) := by
    refine (Measure.pi_map_pi (μ := fun i => Measure.pi (P i)) (f := A f)
      (fun i => (hA f i).aemeasurable)).trans ?_
    apply congrArg Measure.pi
    funext i
    exact (Measure.pi_map_pi (μ := P i) (f := V f i) (fun j => (hv f i j).aemeasurable)).trans
      (congrArg Measure.pi (funext (hl f i)))
  refine federatedMinimaxRisk_coupled_limit (X := Y) (n := n) (μ := fun ξ i => Measure.pi (ν ξ i))
    (f := fun m => F (signal i₀ R m)) (g := fun m => F (signal i₀ (-R) m)) (fun x => (target x).toLp)
    (θ := fun m => e (signal i₀ R m)) (ξ := fun m => e (signal i₀ (-R) m))
    (fun m => he (signal_mem i₀ R m).1) (fun m => he (signal_mem i₀ R m).2)
    Q (fun m => hm (signal i₀ R m)) (fun m => hm (signal i₀ (-R) m))
    (fun m => hQ (signal i₀ R m)) (fun m => hQ (signal i₀ (-R) m)) ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    have hpt : ∀ᶠ m in atTop, ∀ i j l, (signal i₀ R m).eval (u i j (x i j) l) =
        (signal i₀ (-R) m).eval (u i j (x i j) l) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
      filter_upwards [signal_eventually i₀ R (u i j (x i j) l),
        signal_eventually i₀ (-R) (u i j (x i j) l)] with m h₁ h₂
      exact h₁.trans h₂.symm
    exact hpt.mono fun m hu => funext fun i => funext fun j =>
      h i j (x i j) (signal i₀ R m) (signal i₀ (-R) m) (hu i j)
  · intro m
    rw [ht _,ht _,signal_distance]

theorem finite_evaluations (hd : 0 < d) (e : RegressionFunction (uniform d) → Θ)
    (he : Set.MapsTo e (weakBall d 0 R) S) (ht : Function.LeftInverse target e)
    (P : (i : ι) → Measure (Z i)) [∀ i, IsProbabilityMeasure (P i)]
    (V : RegressionFunction (uniform d) → (i : ι) → Z i → Y i)
    (hv : ∀ f i, Measurable (V f i)) (hl : ∀ f i, (P i).map (V f i) = ν (e f) i)
    (k : ι → ℕ) (u : (i : ι) → Z i → Fin (k i) → Box d)
    (h : ∀ i z f g, (∀ j, f.eval (u i z j) = g.eval (u i z j)) → V f i z = V g i z) :
    ENNReal.ofReal (R^2) ≤ risk n ρ S ν target := by
  exact finite_record_evaluations (ν := fun ξ i _ => ν ξ i) hd e he ht
    (fun i _ => P i) (fun f i _ => V f i) (fun f i _ => hv f i) (fun f i _ => hl f i)
    (fun i _ => k i) (fun i _ => u i) (fun i _ => h i)

end

/-- IV.8 at zero smoothness on record-specific designs. The lower
bound holds for arbitrary sampling laws, including point masses. -/
theorem regression_records_zero (hd : 0 < d) (R σ : ℝ) {n : ι → ℕ}
    (Q : (i : ι) → Fin (n i) → Measure (Box d)) [∀ i j, IsProbabilityMeasure (Q i j)] :
    ENNReal.ofReal (R^2) ≤ recordMinimax n ρ Q σ (weakBall d 0 R) := by
  unfold recordMinimax
  refine finite_record_evaluations hd id (Set.mapsTo_id _) (fun _ => rfl)
    (fun i j => FeatureRegression.input (Q i j) σ)
    (fun f _ _ => FeatureRegression.observe f.eval)
    (fun f _ _ => FeatureRegression.observe_measurable f.measurable)
    (fun _ _ _ => rfl) (fun _ _ => 1) (fun _ _ z _ => z.1) ?_
  intro _ _ z f g he
  simp only [FeatureRegression.observe, he 0]

/-- For unrestricted L² regression functions the radius cap is exact. -/
theorem regression_zero (hd : 0 < d) (R σ : ℝ) (Q : ι → Measure (Box d))
    [∀ i, IsProbabilityMeasure (Q i)] (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    minimax n ρ Q σ (weakBall d 0 R) = ENNReal.ofReal (R^2) := by
  refine le_antisymm (regression_upper 0 R σ Q n hρ) ?_
  exact regression_records_zero hd R σ (n := n) (fun i _ => Q i)

theorem independent_zero (R : ℝ) (hB : 0 ≤ B) (Q : ι → Measure (Box 1))
    [∀ i, IsProbabilityMeasure (Q i)] (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    independentRiskOn (weakBall 1 0 R) B Q k n ρ = ENNReal.ofReal (R^2) := by
  refine le_antisymm (independent_upper 0 R B Q k n hρ) ?_
  unfold independentRiskOn
  haveI : MeasurableEq ((i : ι) → Dataset (Dataset (Box 1 × E 1) (k i)) (n i)) := by
    let Ω := (i : ι) → Dataset (Dataset (Box 1 × E 1) (k i)) (n i)
    constructor
    have he : Set.diagonal Ω = ⋂ i, ⋂ j, ⋂ r,
      {z : Ω × Ω | z.1 i j r = z.2 i j r} := by
      ext z
      simp only [Set.mem_diagonal_iff, Set.mem_iInter, Set.mem_setOf, Ω, Dataset, funext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun r => measurableSet_eq_fun (by fun_prop) (by fun_prop)
  refine finite_evaluations (Y := fun i => Dataset (Box 1 × E 1) (k i)) Nat.one_pos deterministic (fun _ hf => deterministic_mem hB hf)
    (fun _ => rfl)
    (fun i => (Measure.dirac ()).prod (iidLaw (FeatureRegression.input (Q i) 1) (k i)))
    (fun f i => (deterministic f).privateRead (k i))
    (fun f i => (deterministic f).privateRead_measurable (k i))
    (fun _ _ => rfl) k (fun _ z j => (z.2 j).1) ?_
  intro i z f g he
  funext j
  simp only [privateRead,deterministic,FeatureRegression.observe,he j]

theorem common_zero {k : ℕ} (R : ℝ) (hB : 0 ≤ B) (t : Fin k → Box 1) (n : ι → ℕ)
    (hρ : ∀ i, 0 ≤ ρ i) :
    commonRiskOn (weakBall 1 0 R) B t n ρ = ENNReal.ofReal (R^2) := by
  refine le_antisymm (common_upper 0 R B t n hρ) ?_
  simpa only [weakConstant_zero,div_one,mul_zero,Real.rpow_zero] using
    grid_exact le_rfl hB R t n ρ

section
variable {α : ℝ} {Θ : Type*} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {S : Set Θ} {ν : Θ → (i : ι) → Measure (Y i)}
    [∀ θ i, IsProbabilityMeasure (ν θ i)] {target : Θ → RegressionFunction (uniform d)}

/-- For constant alternatives it is enough to check equality of the
observation laws at sites carrying data and positive privacy budgets. -/
theorem flat_lower (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (e : RegressionFunction (uniform d) → Θ)
    (he : Set.MapsTo e (weakBall d α R) S) (ht : Function.LeftInverse target e)
    (ha : ∀ i, 0 < n i → 0 < ρ i → ν (e (flat d R)) i = ν (e (flat d (-R))) i) :
    ENNReal.ofReal (R^2) ≤ risk n ρ S ν target := by
  haveI prob (θ : Θ) (i : ι) : IsProbabilityMeasure (iidLaw (ν θ i) (n i)) :=
    iidLaw_isProbability _ _
  have hp := he (flat_mem (c := R) le_rfl)
  have hn := he (flat_mem (c := -R) (neg_sq R).le)
  unfold risk
  have h := federatedMinimaxRisk_two_point_active (X := Y) n
    (μ := fun θ i => iidLaw (ν θ i) (n i)) (fun θ => (target θ).toLp) hρ hp hn
    (fun i hi hi' => congrArg (fun m => iidLaw m (n i)) (ha i hi hi'))
  simpa only [ht _,flat_distance] using h

/-- IV.8 at the no-information endpoint, for all designs and all
orders. The sample-size and budget conditions may differ by site. -/
theorem regression_no_information (α R σ : ℝ) (Q : ι → Measure (Box d))
    [∀ i, IsProbabilityMeasure (Q i)] (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (hz : ∀ i, n i = 0 ∨ ρ i = 0) :
    minimax n ρ Q σ (weakBall d α R) = ENNReal.ofReal (R^2) := by
  refine le_antisymm (regression_upper α R σ Q n hρ) ?_
  haveI prob (f : RegressionFunction (uniform d)) (i : ι) :
      IsProbabilityMeasure (FeatureRegression.law (Q i) σ f.eval) :=
    (Measure.isProbabilityMeasure_map_iff (FeatureRegression.observe_measurable f.measurable).aemeasurable).mpr inferInstance
  unfold minimax
  exact flat_lower n hρ id (Set.mapsTo_id _) (fun _ => rfl) fun i hi h =>
    ((hz i).elim hi.ne' h.ne').elim

/-- A positive budget is ineffective on curves with no measurements. -/
theorem independent_no_information (α R : ℝ) (hB : 0 ≤ B) (Q : ι → Measure (Box 1))
    [∀ i, IsProbabilityMeasure (Q i)] (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (hz : ∀ i, n i = 0 ∨ ρ i = 0 ∨ k i = 0) :
    independentRiskOn (weakBall 1 α R) B Q k n ρ = ENNReal.ofReal (R^2) := by
  refine le_antisymm (independent_upper α R B Q k n hρ) ?_
  unfold independentRiskOn
  refine flat_lower n hρ deterministic (α := α) (fun _ hf => deterministic_mem hB hf)
    (fun _ => rfl) fun i hi h => ?_
  have hk := ((hz i).resolve_left hi.ne').resolve_left h.ne'
  have he : (deterministic (flat 1 R)).privateRead (k i) =
      (deterministic (flat 1 (-R))).privateRead (k i) := by
    funext z j
    exact (Nat.not_lt_zero _ (hk ▸ j.isLt : j.val < 0)).elim
  unfold RandomCurve.independent
  rw [he]
  rfl

theorem common_no_information {k : ℕ} (α R : ℝ) (hB : 0 ≤ B) (t : Fin k → Box 1)
    (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hz : ∀ i, n i = 0 ∨ ρ i = 0 ∨ k = 0) :
    commonRiskOn (weakBall 1 α R) B t n ρ = ENNReal.ofReal (R^2) := by
  refine le_antisymm (common_upper α R B t n hρ) ?_
  unfold commonRiskOn
  refine flat_lower n hρ deterministic (α := α) (fun _ hf => deterministic_mem hB hf)
    (fun _ => rfl) fun i hi h => ?_
  have hk := ((hz i).resolve_left hi.ne').resolve_left h.ne'
  exact RandomCurve.common_eq fun j => (Nat.not_lt_zero _ (hk ▸ j.isLt : j.val < 0)).elim

end

end WeakSobolevRates
end FormalDP
end
