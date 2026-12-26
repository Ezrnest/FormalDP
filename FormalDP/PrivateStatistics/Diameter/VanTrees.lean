import FormalDP.PrivateStatistics.Diameter.Information
import FormalDP.PrivateStatistics.MatrixClient
import FormalDP.Statistics.DensityModels.DominatedFamily
import FormalDP.Statistics.VanTrees.ChannelTrace

/-!
# Single-site van Trees from the diameter-constrained information region

For iid records the diameter argument in `cor:fisher-trace-contraction`
and the matrix contraction apply to the same release. Their pointwise
minimum can be integrated before taking the reciprocal. The geometry
only needs an integrable majorant of its trace envelope.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

variable {p n : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Θ : Set (E p)} {ρ : ℝ}

/-- Three caps on one output Fisher trace. The input J is the information
of **one** observation. Γ bounds the unit-diameter trace envelope. -/
def iidTraceCap (n : ℕ) (ρ : ℝ) (J : E p →L[ℝ] E p) (Γ : ℝ) : ℝ :=
  min (min ((Real.exp (2 * ρ) - 1) * (n : ℝ)^2 * ‖J‖)
    ((n : ℝ) * Matrix.trace (operatorMatrix p J)))
    ((n : ℝ)^2 * densityDiameterBound ρ * Γ)

/-- Combine the two finite-sample contractions at a fixed input law.
There is no assumption of full rank, a positive budget or a nonempty sample. -/
theorem privateFisher_trace_le_iidTraceCap [MeasurableSpace.CountablyGenerated Y]
    {P : Measure X} [IsProbabilityMeasure P] (M : Mechanism X Y n) (s : Score P p)
    (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) {Γ : ℝ} (hΓ : traceInformationEnvelope s ≤ Γ) :
    Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      iidTraceCap n ρ (fisherInformation s) Γ := by
  refine le_min (singleClient_zcdp_information_min M s hρ hM) ?_
  rcases hρ.eq_or_lt with h | h
  · subst ρ
    simp [privateFisher_zeroBudget M s hM, densityDiameterBound]
  exact (privateFisher_trace_le_envelope M s h hM).trans
    (mul_le_mul_of_nonneg_left hΓ (mul_nonneg (sq_nonneg _) (densityDiameterBound_pos h).le))

/-- A uniform finite-budget consequence of the diameter method. The coefficient
multiplies the input trace, not its operator norm. -/
theorem privateFisher_trace_le_five_eighths [MeasurableSpace.CountablyGenerated Y]
    {P : Measure X} [IsProbabilityMeasure P] (M : Mechanism X Y n) (s : Score P p)
    (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      5 / 8 * (Real.exp (2 * ρ) - 1) * (n : ℝ)^2 *
        Matrix.trace (operatorMatrix p (fisherInformation s)) := by
  have ht := ((operatorMatrix_posSemidef_iff _).mpr
    (fisherInformation_positiveSemidefinite s)).trace_nonneg
  have h := privateFisher_trace_le_iidTraceCap M s hρ hM (traceInformationEnvelope_le_quarter_fisher s)
  refine (le_min_iff.mp h).2.trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (densityDiameterBound_le ρ)
    (sq_nonneg (n : ℝ))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) ht)).trans_eq (by ring)

/-- Insert any prior-a.e. integrable majorant of Γ, including Γ itself
when integrable. Output regularity is only needed after postprocessing. -/
theorem RegularExperiment.private_iid_trace_of_envelope (R : RegularExperiment (interior Θ) X)
    (π : CompactPrior Θ) (hb : R.BoundedOnPrior π.density)
    (hi : Integrable (fun θ => ‖fisherInformation (R.score θ)‖) π.law)
    (Γ : E p → ℝ) (hg : Integrable Γ π.law)
    (hΓ : ∀ᵐ θ ∂π.law, traceInformationEnvelope (R.score θ) ≤ Γ θ)
    (M : Mechanism X Y n) (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ)
    (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace +
      ∫ θ, iidTraceCap n ρ (fisherInformation (R.score θ)) (Γ θ) ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(iidLaw (R.law θ) n).bind M.kernel ∂π.law := by
  let G := fun _ : Fin n => R
  have ht := (R.integrable_norm_iff_trace π _ Filter.EventuallyEq.rfl).mp hi
  have hsample : Integrable (fun θ => Matrix.trace (operatorMatrix p
      (fisherInformation ((independent G).score θ)))) π.law := by
    change Integrable (fun θ => Matrix.trace (operatorMatrix p
      (fisherInformation (iidScore (R.score θ) n)))) π.law
    simp only [iidScore_fisher, map_smul, Matrix.trace_smul, smul_eq_mul]
    exact ht.const_mul _
  refine (independent G).readout_trace_bound π (independent_bounded G (fun _ => hb))
    hsample M.kernel f hf _ ?_ ?_
  · exact ((hi.const_mul _).inf (ht.const_mul _)).inf (hg.const_mul _)
  · filter_upwards [hΓ] with θ hθ
    exact privateFisher_trace_le_iidTraceCap (M.postprocess f hf) (R.score θ)
      hρ (hM.postprocess M f hf) hθ

private theorem DominatedFamily.prior_fisher_eq (F : DominatedFamily Θ X) (π : CompactPrior Θ) :
    (fun θ => fisherInformation
      (((F.compactModel π.compact.measurableSet).experiment π.nonempty).score θ)) =ᵐ[π.law]
        F.information :=
  π.ae_interior.mono fun _ hθ =>
    ((F.compactModel π.compact.measurableSet).experiment_fisher π.nonempty hθ).trans
      (F.compactModel_fisher π.compact.measurableSet hθ)

/-- For the one-record law, a prior-integrable trace also controls the
operator norm. No global extension of the original density is assumed. -/
theorem DominatedFamily.fisher_integrable_iff_trace (F : DominatedFamily Θ X) (π : CompactPrior Θ) :
    Integrable (fun θ => ‖F.information θ‖) π.law ↔
      Integrable (fun θ => Matrix.trace (operatorMatrix p (F.information θ))) π.law :=
  ((F.compactModel π.compact.measurableSet).experiment π.nonempty).integrable_norm_iff_trace
    π _ (F.prior_fisher_eq π)

/-- Finite-sample single-site bound in the original density model. The
universal Γ ≤ tr(I)/4 needs only integrability of the raw information.
The minimum remains inside the prior integral, including at zero budget. -/
theorem DominatedFamily.private_iid_trace (F : DominatedFamily Θ X) (π : CompactPrior Θ)
    (hi : Integrable (fun θ => ‖F.information θ‖) π.law)
    (M : Mechanism X Y n) (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace +
      ∫ θ, min (min ((Real.exp (2 * ρ) - 1) * (n : ℝ)^2 * ‖F.information θ‖)
        ((n : ℝ) * Matrix.trace (operatorMatrix p (F.information θ))))
        (((n : ℝ)^2 * densityDiameterBound ρ / 4) *
          Matrix.trace (operatorMatrix p (F.information θ))) ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(iidLaw (F.law θ) n).bind M.kernel ∂π.law := by
  let C := F.compactModel π.compact.measurableSet
  let R := C.experiment π.nonempty
  have he : (fun θ => fisherInformation (R.score θ)) =ᵐ[π.law] F.information :=
    F.prior_fisher_eq π
  have ht := (F.fisher_integrable_iff_trace π).mp hi
  let Γ := fun θ => (1 / 4 : ℝ) * Matrix.trace (operatorMatrix p (F.information θ))
  have hΓ : ∀ᵐ θ ∂π.law, traceInformationEnvelope (R.score θ) ≤ Γ θ := by
    filter_upwards [he] with θ hθ
    unfold Γ
    rw [← show fisherInformation (R.score θ) = F.information θ from hθ]
    exact traceInformationEnvelope_le_quarter_fisher _
  have hv := R.private_iid_trace_of_envelope π (C.experiment_bounded π.nonempty π.compact π.density)
    (hi.congr (he.symm.mono fun _ h => congrArg norm h)) Γ (ht.const_mul _) hΓ M hρ hM f hf
  refine le_trans (le_of_eq ?_) (hv.trans_eq ?_)
  · refine congrArg (fun d : ℝ => ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace + d))) ?_
    apply integral_congr_ae
    filter_upwards [he] with θ hθ
    rw [iidTraceCap, show fisherInformation (R.score θ) = F.information θ from hθ]
    unfold Γ
    refine congrArg (min _) ?_
    ring
  · apply lintegral_congr_ae
    filter_upwards [π.ae_interior] with θ hθ
    have h : R.law θ = F.law θ := (C.experiment_law π.nonempty hθ).trans
      (F.compactModel_law π.compact.measurableSet (interior_subset hθ))
    rw [h]

end FormalDP
end
