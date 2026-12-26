import FormalDP.PrivateStatistics.MatrixClient
import FormalDP.Privacy.RecordPrivacy
import FormalDP.Statistics.DensityModels.SiteExperiment
import FormalDP.Statistics.DensityModels.SamplingDensity
import FormalDP.Statistics.VanTrees.BoundaryRisk
import FormalDP.Statistics.VanTrees.ChannelTrace

/-!
# A single private channel on independent records

An independent experiment supplies the raw score. Contract its Fisher trace
at each parameter before integrating against the prior. The channel may
have arbitrary measurable output because the estimator is postprocessed
before projecting the score.
-/

open MeasureTheory ProbabilityTheory

namespace FormalDP.DominatedSite

noncomputable section

variable {N p : ℕ} {D : Fin N → Type*} [∀ j, MeasurableSpace (D j)]
    {Y : Type*} [MeasurableSpace Y] {Θ : Set (E p)} {ρ : ℝ}

variable (K : Kernel (∀ j, D j) Y) [IsMarkovKernel K]

/-- On every parameter slice, a nonintegrable squared loss has infinite
extended expectation. This applies to the actual channel output law. -/
theorem record_loss_top (f : Y → E p) (hf : Measurable f) (θ : E p) (μ : Measure Y)
    (h : ¬ Integrable (fun y => ‖f y - θ‖^2) μ) :
    (∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂μ) = ⊤ := by
  have hn : 0 ≤ᵐ[μ] fun y => ‖f y - θ‖^2 := Filter.Eventually.of_forall fun _ => sq_nonneg _
  apply ENNReal.not_lt_top.mp
  exact fun he => h ⟨((hf.sub measurable_const).norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr he⟩

theorem record_risk_aemeasurable (F : DominatedSite Θ D) (π : CompactPrior Θ)
    (f : Y → E p) (hf : Measurable f) :
    AEMeasurable (fun θ => ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(F.law θ).bind K) π.law := by
  have hs := π.compact.measurableSet
  have hΘ : Θ.Nonempty := π.nonempty.mono interior_subset
  let ν : Kernel Θ (∀ j, D j) :=
    ⟨fun θ => F.law θ, (F.samplingDensity hs hΘ).measurable_law⟩
  have : IsMarkovKernel ν := by
    constructor
    intro θ
    let : ∀ j, IsProbabilityMeasure (F.recordLaw θ j) := fun j => F.probability j θ θ.property
    exact inferInstanceAs (IsProbabilityMeasure (Measure.pi (F.recordLaw θ)))
  have hπ := π.ae_interior.mono fun _ h => interior_subset h
  rw [← Measure.restrict_eq_self_of_ae_mem hπ]
  apply aemeasurable_restrict_of_measurable_subtype hs
  refine Measurable.lintegral_kernel_prod_right (κ := K ∘ₖ ν)
    (f := fun θ y => ENNReal.ofReal (‖f y - (θ : E p)‖^2)) ?_
  exact (((hf.comp measurable_snd).sub (measurable_subtypeVal.comp measurable_fst)).norm.pow_const
    2).ennreal_ofReal

/-- A positive prior mass of non-square-integrable estimation errors forces
infinite Bayes risk, without any condition on the remaining parameter slices. -/
theorem record_bayes_loss_top (F : DominatedSite Θ D) (π : CompactPrior Θ)
    (f : Y → E p) (hf : Measurable f)
    (h : π.law {θ | ¬ Integrable (fun y => ‖f y - θ‖^2) ((F.law θ).bind K)} ≠ 0) :
    (∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(F.law θ).bind K ∂π.law) = ⊤ := by
  apply lintegral_eq_top_of_measure_eq_top_ne_zero (record_risk_aemeasurable K F π f hf)
  exact fun he => h (measure_mono_null (fun θ hθ => record_loss_top f hf θ _ hθ) he)

/-- Either prior integrability condition works for independent records with
arbitrary index and observation types, including singular Fisher information. -/
theorem fisher_integrable_iff_trace {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (F : DominatedSite Θ X) (hF : F.HasFiniteInformation)
    (π : CompactPrior Θ) :
    Integrable (fun θ => ‖F.information θ‖) π.law ↔
      Integrable (fun θ => Matrix.trace (operatorMatrix p (F.information θ))) π.law :=
  (F.experiment hF π.compact.measurableSet π.nonempty).integrable_norm_iff_trace π F.information
    (π.ae_interior.mono fun _ hθ => F.experiment_information hF π.compact.measurableSet π.nonempty hθ)

/-- The pointwise minimum is integrable even when the raw Fisher matrix is singular. -/
theorem private_trace_cap_integrable (F : DominatedSite Θ D) (hF : F.HasFiniteInformation)
    (π : CompactPrior Θ) (hi : Integrable (fun θ => ‖F.information θ‖) π.law) (ρ : ℝ) :
    Integrable (fun θ => min (Matrix.trace (operatorMatrix p (F.information θ)))
      ((Real.exp (2 * ρ) - 1) * (N : ℝ) * ‖F.information θ‖)) π.law :=
  ((F.fisher_integrable_iff_trace hF π).mp hi).inf (hi.const_mul _)

theorem private_trace_denominator_pos (hp : 0 < p) (F : DominatedSite Θ D)
    (hF : F.HasFiniteInformation) (π : CompactPrior Θ) (hρ : 0 ≤ ρ) :
    0 < π.information.trace +
      ∫ θ, min (Matrix.trace (operatorMatrix p (F.information θ)))
        ((Real.exp (2 * ρ) - 1) * (N : ℝ) * ‖F.information θ‖) ∂π.law := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  refine add_pos_of_pos_of_nonneg π.posDef.trace_pos (integral_nonneg_of_ae ?_)
  filter_upwards [π.ae_interior] with θ hθ
  have ht := (operatorMatrix_posSemidef_iff _).mpr
    (fisherInformation_positiveSemidefinite
      ((F.experiment hF π.compact.measurableSet π.nonempty).score θ))
  rw [F.experiment_information hF π.compact.measurableSet π.nonempty hθ] at ht
  have he : 0 ≤ Real.exp (2 * ρ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  exact le_min ht.trace_nonneg (by positivity)

/-- Single-site van Trees under record replacement. Incorporating the
readout into the channel removes countability assumptions on its original
output. The risk may be infinite and the minimum is inside the integral. -/
theorem private_trace (F : DominatedSite Θ D) (hF : F.HasFiniteInformation)
    (π : CompactPrior Θ) (hi : Integrable (fun θ => ‖F.information θ‖) π.law)
    (hρ : 0 ≤ ρ) (hK : IsSampleZCDP K ρ) (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace +
      ∫ θ, min (Matrix.trace (operatorMatrix p (F.information θ)))
        ((Real.exp (2 * ρ) - 1) * (N : ℝ) * ‖F.information θ‖) ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(F.law θ).bind K ∂π.law := by
  let M := F.experiment hF π.compact.measurableSet π.nonempty
  have ht : Integrable (fun θ =>
      Matrix.trace (operatorMatrix p (fisherInformation (M.score θ)))) π.law := by
    refine ((F.fisher_integrable_iff_trace hF π).mp hi).congr ?_
    filter_upwards [π.ae_interior] with θ hθ
    rw [show fisherInformation (M.score θ) = F.information θ from
      F.experiment_information hF π.compact.measurableSet π.nonempty hθ]
  have hb : M.BoundedOnPrior π.density :=
    RegularExperiment.independent_bounded (F.recordExperiment hF π.compact.measurableSet π.nonempty)
      (fun j => ((F.record hF j).compactModel π.compact.measurableSet).experiment_bounded
        π.nonempty π.compact π.density)
  refine (M.readout_trace_bound π hb ht K f hf _
    (private_trace_cap_integrable F hF π hi ρ) ?_).trans_eq ?_
  · let := Kernel.IsMarkovKernel.map K hf
    filter_upwards [π.ae_interior] with θ hθ
    rw [← F.experiment_information hF π.compact.measurableSet π.nonempty hθ]
    let G := F.recordExperiment hF π.compact.measurableSet π.nonempty
    have hu := singleClient_trace_zcdp_information
      (fun j => (G j).law θ) (fun j => (G j).score θ) (K.map f) hρ
      (isProductZCDP_iff_sample.mpr (hK.postprocess hf))
    rw [Fintype.card_fin] at hu
    exact hu
  · refine lintegral_congr_ae ?_
    filter_upwards [π.ae_interior] with θ hθ
    change (∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(M.law θ).bind K) = _
    rw [show M.law θ = F.law θ from F.experiment_law hF π.compact.measurableSet π.nonempty hθ]

/-- Common record space, with potentially different laws at every position. -/
theorem private_trace_mechanism {X : Type*} [MeasurableSpace X]
    (F : DominatedSite Θ (fun _ : Fin N => X))
    (hF : F.HasFiniteInformation) (π : CompactPrior Θ)
    (hi : Integrable (fun θ => ‖F.information θ‖) π.law)
    (M : Mechanism X Y N) (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ)
    (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace +
      ∫ θ, min (Matrix.trace (operatorMatrix p (F.information θ)))
        ((Real.exp (2 * ρ) - 1) * (N : ℝ) * ‖F.information θ‖) ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(F.law θ).bind M.kernel ∂π.law :=
  private_trace M.kernel F hF π hi hρ ((isSampleZCDP_iff M).mpr hM) f hf

end
end FormalDP.DominatedSite
