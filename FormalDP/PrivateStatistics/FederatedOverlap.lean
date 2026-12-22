import FormalDP.Statistics.Decision.NoData
import FormalDP.PrivateStatistics.FederatedMinimax

/-!
# Common parts of the raw sampling laws

A submeasure shared by all parameters retains its total mass after any
interactive protocol. In particular, recordwise events on which the
sampling laws agree can be multiplied over clients and records. As the
common mass tends to one, even the separately optimized minimax risks
converge to the best constant decision risk.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Y Θ : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Y] {U : Set Θ} {ψ : Θ → Y}

theorem federatedMinimaxRisk_le_noData (hρ : ∀ i, 0 ≤ ρ i)
    {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    [∀ θ i, IsProbabilityMeasure (μ θ i)] :
    federatedMinimaxRisk n ρ U μ ψ ≤ noDataRisk U ψ := by
  refine le_iInf fun y => iInf_le_of_le (InteractiveEstimator.constant n hρ y)
    (iSup₂_le fun θ hθ => ?_)
  rw [InteractiveEstimator.constant_risk]
  exact le_iSup₂_of_le _ hθ le_rfl

section
variable [NormedSpace ℝ Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]

theorem federatedMinimaxRisk_overlap
    {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    (Q : Measure ((i : ι) → Dataset (X i) (n i))) [IsFiniteMeasure Q]
    (hQ : ∀ θ ∈ U, Q ≤ Measure.pi (μ θ)) :
    Q Set.univ * noDataRisk U ψ ≤ federatedMinimaxRisk n ρ U μ ψ := by
  exact le_iInf fun P => noDataRisk_le_of_overlap (fun θ => Measure.pi (μ θ)) U ψ
    Q hQ (P.protocol.releaseKernel P.rounds) P.measurable

/-- On each record event the restricted law is independent of the
parameter. Neither common densities nor identical site laws are required. -/
theorem federatedMinimaxRisk_record_overlap
    {P : Θ → (i : ι) → Fin (n i) → Measure (X i)}
    [∀ θ i j, IsProbabilityMeasure (P θ i j)]
    (A : (i : ι) → Fin (n i) → Set (X i))
    (Q : (i : ι) → Fin (n i) → Measure (X i)) [∀ i j, IsFiniteMeasure (Q i j)]
    (hQ : ∀ θ ∈ U, ∀ i j, (P θ i j).restrict (A i j) = Q i j) :
    (∏ i, ∏ j, Q i j Set.univ) * noDataRisk U ψ ≤
      federatedMinimaxRisk (X := X) n ρ U (fun θ i => Measure.pi (P θ i)) ψ := by
  let ν (i : ι) := Measure.pi (Q i)
  have he : (∏ i, ∏ j, Q i j Set.univ) = Measure.pi ν Set.univ := by
    simp only [ν,Measure.pi_univ]
  rw [he]
  refine federatedMinimaxRisk_overlap _ fun θ hθ => ?_
  have hi (i : ι) : (Measure.pi (P θ i)).restrict (Set.univ.pi (A i)) = ν i := by
    rw [Measure.restrict_pi_pi]
    simp only [hQ θ hθ,ν]
  rw [show ν = _ from (funext hi).symm, ← Measure.restrict_pi_pi]
  exact Measure.restrict_le_self

end

/-- The order of optimization is essential. The protocol is chosen
afresh for each sampling law and may use that law in its design. -/
theorem federatedMinimaxRisk_tendsto_noData (hρ : ∀ i, 0 ≤ ρ i)
    {μ : ℕ → Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    [∀ m θ i, IsProbabilityMeasure (μ m θ i)]
    {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 1))
    (h : ∀ m, a m * noDataRisk U ψ ≤ federatedMinimaxRisk n ρ U (μ m) ψ) :
    Tendsto (fun m => federatedMinimaxRisk n ρ U (μ m) ψ) atTop (𝓝 (noDataRisk U ψ)) := by
  have ht := ENNReal.Tendsto.mul_const (b := noDataRisk U ψ) ha (Or.inl one_ne_zero)
  rw [one_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds h
    (fun _ => federatedMinimaxRisk_le_noData hρ)

end FormalDP
end
