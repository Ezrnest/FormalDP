import FormalDP.Statistics.Decision.MinimumDistance
import FormalDP.PrivateStatistics.Mechanisms.SplitAverage
import FormalDP.Papers.FederatedVanTrees.Protocol.OneRound

/-!
# Recovery from a private moment with two error terms

A deterministic comparison on pairs of parameters suffices for one
simultaneous release per site. The common decoder need not know which
part of the discrepancy came from the sample and which from privacy.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace PrivateRecovery
open SplitAverage SubgaussianMaximum
variable (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] {p n : ℕ} {ρ D V A B C ε : ℝ}

theorem achieves (U : Set Θ) (μ : Θ → Measure X) [∀ θ, IsProbabilityMeasure (μ θ)]
    (ψ : Θ → Y) (m : Θ → E p) (f : X → E p) (hf : Measurable f)
    (hn : 0 < n) (hρ : 0 < ρ) (hD : 0 < D) (hd : DiameterLE f D)
    (hi : ∀ θ ∈ U, ∀ j, MemLp (fun x => f x j) 2 (μ θ))
    (hm : ∀ θ ∈ U, ∀ j, (∫ x, f x j ∂μ θ) = m θ j)
    (w : Fin p → ℝ) (hv : ∀ θ ∈ U, (∫ x, energy w (f x) ∂μ θ) ≤ V)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : ∀ θ ∈ U, ∀ η ∈ U, ∀ x y z u, m θ + x + y = m η + z + u →
      ‖ψ θ - ψ η‖^2 ≤ A * (B + energy w x + C * ‖y.ofLp‖^2) +
        A * (B + energy w z + C * ‖u.ofLp‖^2))
    (hε : 0 < ε) :
    OneRound.Achieves (X := fun _ : ι => X) (E p) (fun _ => n) (fun _ => ρ)
      U (fun θ _ => iidLaw (μ θ) n) ψ
      (ENNReal.ofReal (cost p (Fintype.card ι) n D ρ V (4*A) B C ε)) := by
  have ht : Continuous (fun y : E p => C * ‖y.ofLp‖^2) :=
    by
      have hh : Continuous (fun y : E p => y.ofLp) := PiLp.continuous_ofLp 2 _
      exact continuous_const.mul (hh.norm.pow 2)
  obtain ⟨T,hmT,he⟩ := MinimumDistance.two_errors U ψ m (energy w)
    (fun y => C * ‖y.ofLp‖^2) ht (energy_nonneg w) (fun _ => by positivity) ha hb h hε
  refine OneRound.achieves (fun _ => boundedGaussianMean f hf D n ρ)
    (fun _ => boundedGaussianMean_isZCDP f hf hD.le hd n hρ)
    (T ∘ mean ι id) (hmT.comp (measurable_mean ι measurable_id)) (fun θ hθ => ?_)
  refine SplitAverage.risk ι hf hn hρ hD (hi θ hθ) (hm θ hθ) w (hv θ hθ)
    (by positivity) hc (ψ θ) T hmT (fun x y => ?_)
  simpa only [mul_assoc] using he θ hθ x y

end PrivateRecovery
end FormalDP
end
