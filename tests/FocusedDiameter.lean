import FormalDP.PrivateStatistics.Diameter.VanTrees

/-! Diameter and sampling bounds for an iid mechanism with arbitrary measurable output. -/

open FormalDP MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n p : ℕ} {Θ : Set (E p)} {ρ : ℝ}
    (F : DominatedFamily Θ X) (π : CompactPrior Θ)
    (hi : Integrable (fun θ => ‖F.information θ‖) π.law)

-- A model-specific integrable majorant keeps the full trace envelope available.
example (R : RegularExperiment (interior Θ) X) (hb : R.BoundedOnPrior π.density)
    (hI : Integrable (fun θ => ‖fisherInformation (R.score θ)‖) π.law)
    (Γ : E p → ℝ) (hg : Integrable Γ π.law)
    (hΓ : ∀ᵐ θ ∂π.law, traceInformationEnvelope (R.score θ) ≤ Γ θ)
    (M : Mechanism X Y n) (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ)
    (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace +
      ∫ θ, iidTraceCap n ρ (fisherInformation (R.score θ)) (Γ θ) ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(iidLaw (R.law θ) n).bind M.kernel ∂π.law :=
  R.private_iid_trace_of_envelope π hb hI Γ hg hΓ M hρ hM f hf

-- The global certificate gives a concrete scalar improvement at every budget.
example (b : ℝ) : densityDiameterBound b / 4 ≤ 5 / 8 * (Real.exp (2 * b) - 1) := by
  linarith [densityDiameterBound_le b]

-- Either integrability convention works for the original single-record law.
example : Integrable (fun θ => ‖F.information θ‖) π.law ↔
    Integrable (fun θ => Matrix.trace (operatorMatrix p (F.information θ))) π.law :=
  F.fisher_integrable_iff_trace π

include hi

-- All three bounds apply pointwise before averaging over the prior.
example (M : Mechanism X Y n) (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ)
    (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace +
      ∫ θ, min (min ((Real.exp (2 * ρ) - 1) * (n : ℝ)^2 * ‖F.information θ‖)
        ((n : ℝ) * Matrix.trace (operatorMatrix p (F.information θ))))
        (((n : ℝ)^2 * densityDiameterBound ρ / 4) *
          Matrix.trace (operatorMatrix p (F.information θ))) ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(iidLaw (F.law θ) n).bind M.kernel ∂π.law :=
  F.private_iid_trace π hi M hρ hM f hf

-- Zero budget leaves only the prior information, for every sample size.
example (M : Mechanism X Y n) (hM : IsZCDP M 0) (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / π.information.trace) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(iidLaw (F.law θ) n).bind M.kernel ∂π.law := by
  have hz (θ : E p) :
      min 0 ((n : ℝ) * Matrix.trace (operatorMatrix p (F.information θ))) = 0 := by
    apply min_eq_left
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    simp only [Matrix.trace, Matrix.diag_apply, DominatedFamily.information, scoreInformation_apply]
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_self_nonneg _
  simpa [densityDiameterBound, hz] using F.private_iid_trace π hi M le_rfl hM f hf

-- With no observations every mechanism satisfies the privacy condition.
example (M : Mechanism X Y 0) (hρ : 0 ≤ ρ) (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / π.information.trace) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(iidLaw (F.law θ) 0).bind M.kernel ∂π.law := by
  simpa using F.private_iid_trace π hi M hρ (isZCDP_zero_sample M ρ) f hf
