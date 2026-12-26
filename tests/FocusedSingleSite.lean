import FormalDP.PrivateStatistics.SingleSiteVanTrees

/-! Single-site van Trees with only the shared library imported. -/

open FormalDP MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N p : ℕ} {Θ : Set (E p)} {ρ : ℝ} {Y : Type*} [MeasurableSpace Y]

-- A singular Fisher operator also has norm bounded by the trace with constant one.
example {X : Type*} [MeasurableSpace X] {μ : Measure X} (s : Score μ p) :
    ‖fisherInformation s‖ ≤ Matrix.trace (operatorMatrix p (fisherInformation s)) :=
  finite_dimensional_operator_norm_le_trace _ (fisherInformation_positiveSemidefinite s)

-- The input spaces may differ and need only measurable structures.
-- The output needs only a measurable structure and the risk can be infinite.
example {D : Fin N → Type*} [∀ j, MeasurableSpace (D j)]
    (F : DominatedSite Θ D) (hF : F.HasFiniteInformation)
    (π : CompactPrior Θ)
    (ht : Integrable (fun θ => Matrix.trace (operatorMatrix p (F.information θ))) π.law)
    (K : Kernel (∀ j, D j) Y) [IsMarkovKernel K] (hρ : 0 ≤ ρ) (hK : IsSampleZCDP K ρ)
    (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace +
      ∫ θ, min (Matrix.trace (operatorMatrix p (F.information θ)))
        ((Real.exp (2 * ρ) - 1) * (N : ℝ) * ‖F.information θ‖) ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(F.law θ).bind K ∂π.law :=
  F.private_trace K hF π ((F.fisher_integrable_iff_trace hF π).mpr ht) hρ hK f hf

-- With no privacy budget or no data, only the prior term remains.
example {X : Type*} [MeasurableSpace X] (hp : 0 < p)
    (F : DominatedSite Θ (fun _ : Fin N => X)) (hF : F.HasFiniteInformation)
    (π : CompactPrior Θ) (hi : Integrable (fun θ => ‖F.information θ‖) π.law)
    (M : Mechanism X Y N) (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (hz : ρ = 0 ∨ N = 0)
    (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / π.information.trace) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(F.law θ).bind M.kernel ∂π.law := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (F.private_trace_mechanism hF π hi M hρ hM f hf)
  refine div_le_div_of_nonneg_left (sq_nonneg _) (F.private_trace_denominator_pos hp hF π hρ) ?_
  refine add_le_of_nonpos_right (integral_nonpos fun θ => (min_le_right _ _).trans ?_)
  rcases hz with h | h <;> simp [h]
