import FormalDP.PrivateStatistics.CoupledRisk

/-! Pointwise path certificates need no countable generator on the output. -/

open FormalDP MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {K : Kernel X Y} [IsMarkovKernel K] {A : X → X → Prop} {ρ : ℝ}
    {μ ν : Measure X} {γ : Measure (X × X)}

example (h₁ : γ.fst = μ) (h₂ : γ.snd = ν)
    (hρ : 0 ≤ ρ) (h : IsZCDPKernel K A ρ) (m : X × X → ℕ)
    (hp : ∀ᵐ z ∂γ, RelationPrivacy.AdjPath A z.1 z.2 (m z))
    (g : Y → ℝ) (hg : Measurable g) (a b : ℝ) :
    ENNReal.ofReal ((a - b)^2 / 4) *
      (∫⁻ z, ENNReal.ofReal (Real.exp (-((m z : ℝ)^2 * ρ))) ∂γ) ≤
    (1 / 2 : ℝ≥0∞) * ((∫⁻ y, ENNReal.ofReal ((g y - a)^2) ∂μ.bind K) +
      ∫⁻ y, ENNReal.ofReal ((g y - b)^2) ∂ν.bind K) := by
  simpa only [Real.dist_eq, sq_abs] using h.paired_squared_path h₁ h₂ hρ m hp g hg a b

-- A diagonal coupling gives the full squared midpoint bound at any budget.
example [IsProbabilityMeasure γ] (h₁ : γ.fst = μ) (h₂ : γ.snd = ν)
    (he : ∀ᵐ z ∂γ, z.1 = z.2) (hρ : 0 ≤ ρ) (h : IsZCDPKernel K A ρ)
    (g : Y → ℝ) (hg : Measurable g) (a b : ℝ) :
    ENNReal.ofReal ((a - b)^2 / 4) ≤
    (1 / 2 : ℝ≥0∞) * ((∫⁻ y, ENNReal.ofReal ((g y - a)^2) ∂μ.bind K) +
      ∫⁻ y, ENNReal.ofReal ((g y - b)^2) ∂ν.bind K) := by
  have hp : ∀ᵐ z ∂γ, RelationPrivacy.AdjPath A z.1 z.2 0 := by
    filter_upwards [he] with z hz
    rw [hz]
    exact .nil _
  simpa [Real.dist_eq] using h.paired_squared_path h₁ h₂ hρ (fun _ => 0) hp g hg a b
