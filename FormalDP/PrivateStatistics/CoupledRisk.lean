import FormalDP.Privacy.PathKL
import FormalDP.Statistics.Decision.BinaryTesting

/-!
# Squared risk along coupled paths

Use the actual number of adjacency steps for each coupled pair, including
paths of length zero. The argument never constructs a shortest path.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open RelationPrivacy
variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {A : X → X → Prop} {ρ : ℝ} {K : Kernel X Y} [IsMarkovKernel K]
    {μ ν : Measure X} {γ : Measure (X × X)}

/-- The exponential is averaged after the pairwise comparison. Neither a
finite second moment nor a countable generator for the output is needed. -/
theorem IsZCDPKernel.paired_squared_path (h₁ : γ.fst = μ) (h₂ : γ.snd = ν)
    (hρ : 0 ≤ ρ) (hk : IsZCDPKernel K A ρ) (m : X × X → ℕ)
    (hp : ∀ᵐ z ∂γ, AdjPath A z.1 z.2 (m z))
    (g : Y → T) (hg : Measurable g) (a b : T) :
    ENNReal.ofReal (dist a b ^ 2 / 4) *
      (∫⁻ z, ENNReal.ofReal (Real.exp (-((m z : ℝ)^2 * ρ))) ∂γ) ≤
    (1 / 2 : ℝ≥0∞) * ((∫⁻ y, ENNReal.ofReal (dist (g y) a ^ 2) ∂μ.bind K) +
      ∫⁻ y, ENNReal.ofReal (dist (g y) b ^ 2) ∂ν.bind K) := by
  refine BinaryTesting.coupled_squared_dist (K := K) (L := K) h₁ h₂ (fun z => (m z : ℝ)^2 * ρ) ?_ g hg a b
  filter_upwards [hp] with z hz
  refine ⟨by positivity, ?_⟩
  simpa only [mul_pow, Real.sq_sqrt hρ] using
    klDiv_le_of_zcdp (sq_nonneg _) (path_renyi_le K hρ hk hz)

end FormalDP
