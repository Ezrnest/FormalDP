import FormalDP.LinearAlgebra.OrthogonalCompression
import FormalDP.Statistics.VanTrees.ProjectedRisk
import FormalDP.Statistics.VanTrees.PriorInformation
import FormalDP.Statistics.DensityModels.RegularSubmodel
import FormalDP.Statistics.DQM.Experiments.ProductKernel

/-!
# Matrix van Trees for an arbitrary observation kernel

The joint experiment of raw data and observation has the original raw
density with respect to the reference measure followed by the same kernel.
The observation is a deterministic projection of this experiment. This
gives the information matrix of the actual observation, without selecting
a dominating measure or a differentiable density for the output law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace RegularExperiment
variable {p d : ℕ} {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {U : Set (E p)} (M : RegularExperiment U Y) (K : Kernel Y W) [IsMarkovKernel K]

private theorem joint_density (θ : E p) :
    (M.ref ⊗ₘ K).withDensity (fun z => (M.density θ z.1 : ℝ≥0∞)) = M.law θ ⊗ₘ K := by
  rw [← M.withDensity θ, withDensity_compProd_input K (M.density θ) (M.measurable_density.comp
    measurable_prodMk_left)]

/-- Adjoining the random output retains the raw experiment's density
and score, evaluated at the first coordinate. -/
def withObservation : RegularExperiment U (Y × W) where
  ref := M.ref ⊗ₘ K
  sigma := SigmaFinite.of_map _ measurable_fst.aemeasurable (by
    rw [← Measure.fst, Measure.fst_compProd]
    infer_instance)
  law := ⟨fun θ => M.law θ ⊗ₘ K, measurable_of_density (ν := M.ref ⊗ₘ K) _
    (fun θ z => M.density θ z.1)
    (M.measurable_density.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (M.joint_density K)⟩
  markov := ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (M.law θ ⊗ₘ K))⟩
  score θ := jointScore (M.score θ) K
  measurable_score := M.measurable_score.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  density θ z := M.density θ z.1
  measurable_density := M.measurable_density.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  withDensity := M.joint_density K
  deriv θ hθ z b := M.deriv θ hθ z.1 b

theorem withObservation_fisher (θ) :
    fisherInformation ((M.withObservation K).score θ) = fisherInformation (M.score θ) :=
  selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (fisherInformation_selfAdjoint _) (jointScore_fisher_quadratic (M.score θ) K)

theorem withObservation_output (θ) :
    ((M.withObservation K).law θ).map Prod.snd = (K ∘ₖ M.law) θ :=
  Measure.snd_compProd _ _

/-- The parameter and observation marginal of the joint Bayes law. -/
theorem withObservation_preserving (π : Measure (E p)) [IsProbabilityMeasure π] :
    MeasurePreserving (Prod.map id Prod.snd)
      (π ⊗ₘ (M.withObservation K).law) (π ⊗ₘ (K ∘ₖ M.law)) := by
  have he : (M.withObservation K).law.map Prod.snd = K ∘ₖ M.law := by
    apply Kernel.ext
    intro θ
    rw [Kernel.map_apply _ measurable_snd, M.withObservation_output]
  exact ⟨by fun_prop, (Measure.compProd_map measurable_snd).symm.trans (by rw [he])⟩

variable [MeasurableSpace.CountableOrCountablyGenerated (E p) W]

/-- Jointly measurable representative of the projected score, agreeing
with the canonical score at every parameter, up to observation-null sets. -/
theorem measurable_output_score :
    ∃ t : ∀ θ, Score ((K ∘ₖ M.law) θ) p,
      Measurable (fun z : E p × W => (t z.1).toFun z.2) ∧
      ∀ θ, (t θ).toFun =ᵐ[(K ∘ₖ M.law) θ] (kernelScore (M.score θ) K).toFun := by
  obtain ⟨t, hm, hc⟩ := exists_measurable_observedScore (M.withObservation K).law
    (M.withObservation K).score (M.withObservation K).measurable_score measurable_snd
    (K ∘ₖ M.law) (M.withObservation_output K)
  exact ⟨t,hm,fun θ => kernelScore_unique (M.score θ) K (t θ)
    (hm.stronglyMeasurable.comp_measurable measurable_prodMk_left) (hc θ)⟩

theorem output_fisher_measurable :
    StronglyMeasurable (fun θ => fisherInformation (kernelScore (M.score θ) K)) := by
  obtain ⟨t, hm, he⟩ := M.measurable_output_score K
  convert fisherInformation_stronglyMeasurable (K ∘ₖ M.law) t hm using 1
  funext θ
  exact fisherInformation_congr_ae _ _ (he θ).symm

theorem output_trace_integrable (π : Measure (E p))
    (hi : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (M.score θ)))) π) :
    Integrable (fun θ => Matrix.trace (operatorMatrix p
      (fisherInformation (kernelScore (M.score θ) K)))) π := by
  apply hi.mono' ((continuous_trace_operatorMatrix.comp_stronglyMeasurable
    (M.output_fisher_measurable K)).aestronglyMeasurable)
  filter_upwards [] with θ
  have hl := ((loewnerLE_iff_matrix _ _).mp (kernelScore_fisher_le (M.score θ) K)).trace_nonneg
  have hn := ((operatorMatrix_posSemidef_iff _).mpr
    (fisherInformation_positiveSemidefinite (kernelScore (M.score θ) K))).trace_nonneg
  rw [Matrix.trace_sub, sub_nonneg] at hl
  rwa [Real.norm_eq_abs, abs_of_nonneg hn]


/-- The expected information of the observation itself. The pointwise
canonical scores may be used, since their Fisher field is measurable. -/
def outputInformation (π : Measure (E p)) :=
  averageFisherMatrix (K ∘ₖ M.law) π (fun θ => kernelScore (M.score θ) K)

private theorem output_statistics (π : Measure (E p))
    (hi : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (M.score θ)))) π) :
    ∃ t : ∀ θ, Score ((K ∘ₖ M.law) θ) p,
      Measurable (fun z : E p × W => (t z.1).toFun z.2) ∧
      (∀ θ, (t θ).toFun ∘ Prod.snd =ᵐ[(M.withObservation K).law θ]
        ((M.withObservation K).law θ)[((M.withObservation K).score θ).toFun |
          MeasurableSpace.comap Prod.snd inferInstance]) ∧
      Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (t θ)))) π ∧
      averageFisherMatrix (K ∘ₖ M.law) π t = M.outputInformation K π := by
  obtain ⟨t, hm, hc⟩ := exists_measurable_observedScore (M.withObservation K).law
    (M.withObservation K).score (M.withObservation K).measurable_score measurable_snd
    (K ∘ₖ M.law) (M.withObservation_output K)
  have he (θ) : fisherInformation (t θ) = fisherInformation (kernelScore (M.score θ) K) :=
    fisherInformation_congr_ae _ _ (kernelScore_unique (M.score θ) K (t θ)
      (hm.stronglyMeasurable.comp_measurable measurable_prodMk_left) (hc θ))
  refine ⟨t,hm,hc,?_,?_⟩
  · simp_rw [he]
    exact M.output_trace_integrable K π hi
  · unfold outputInformation averageFisherMatrix
    simp_rw [he]
    rfl

variable (ρ : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (hs : tsupport ρ ⊆ U)
    (hi : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (M.score θ))))
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
    (ψ : E p → E d) (hψ : ∀ θ ∈ tsupport ρ, DifferentiableAt ℝ ψ θ)
    (hD : Integrable (fderiv ℝ ψ) (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
    (T : W → E d) (hT : Measurable T)
local notation "πρ" => Measure.withDensity volume (fun θ => (ρ θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI))
local notation "Dπ" => rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πρ)

include hs hi hψ hD hT

/-- Theorem B.1 on the marginal Bayes law for any parameter-independent
randomized observation and any square-integrable error vector. -/
theorem vanTrees_kernel_matrix
    (he : MemLp (fun z : E p × W => T z.2 - ψ z.1) 2 (πρ ⊗ₘ (K ∘ₖ M.law))) :
    (operatorMatrix d (secondMoment (fun z : E p × W => T z.2 - ψ z.1) he) -
      Dπ * (Jπ + M.outputInformation K πρ)⁻¹ * (Dπ).transpose).PosSemidef := by
  obtain ⟨t, hm, hcond, ht, heq⟩ := M.output_statistics K πρ hi
  let R := M.withObservation K
  have hr : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (R.score θ)))) πρ := by
    simpa only [R, withObservation_fisher] using hi
  have hp := M.withObservation_preserving K πρ
  rw [← secondMoment_comp_measurePreserving _ he _ hp, ← heq]
  exact c1Prior_vanTrees_observation_matrix R.law ρ hc hI R.score
    R.measurable_score.aestronglyMeasurable hr R.density R.measurable_density R.withDensity
    (fun b => Filter.Eventually.of_forall fun y θ hθ => R.deriv θ (hs hθ) y b)
    ψ hψ hD measurable_snd (K ∘ₖ M.law) (M.withObservation_output K) t hm hcond ht T hT
    (c1Prior_fisher_posDef ρ hc hI) (he.comp_measurePreserving hp)

/-- The trace inequality remains valid for infinite risk and singular
observation information, including a constant observation. -/
theorem vanTrees_kernel_trace (hψm : Measurable ψ) :
    ENNReal.ofReal (Matrix.trace
      (Dπ * (Jπ + M.outputInformation K πρ)⁻¹ * (Dπ).transpose)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - ψ θ‖^2) ∂(K ∘ₖ M.law) θ ∂πρ := by
  obtain ⟨t, hm, hcond, ht, heq⟩ := M.output_statistics K πρ hi
  let R := M.withObservation K
  have hr : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (R.score θ)))) πρ := by
    simpa only [R, withObservation_fisher] using hi
  rw [← heq]
  exact c1Prior_vanTrees_observation_trace R.law ρ hc hI R.score
    R.measurable_score.aestronglyMeasurable hr R.density R.measurable_density R.withDensity
    (fun b => Filter.Eventually.of_forall fun y θ hθ => R.deriv θ (hs hθ) y b)
    ψ hψ hD measurable_snd (K ∘ₖ M.law) (M.withObservation_output K) t hm hcond ht T hT
    (c1Prior_fisher_posDef ρ hc hI) hψm


/-- Extended matrix formulation of B.1. Test the error against any
rectangular matrix, with no second moment assumption on the full vector.
In particular, one-row maps cover all scalar contrasts. -/
theorem vanTrees_kernel_contrast (hψm : Measurable ψ) {r : ℕ} (L : E d →L[ℝ] E r) :
    let A := rectangularOperatorMatrix L
    ENNReal.ofReal (Matrix.trace (A *
      (Dπ * (Jπ + M.outputInformation K πρ)⁻¹ * (Dπ).transpose) * A.transpose)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖L (T y - ψ θ)‖^2) ∂(K ∘ₖ M.law) θ ∂πρ := by
  intro A
  let D := ContinuousLinearMap.compL ℝ (E p) (E d) (E r) L
  have hρ : Measurable ρ := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have he : fderiv ℝ (L ∘ ψ) =ᵐ[πρ] fun x => D (fderiv ℝ ψ x) := by
    apply (ae_withDensity_iff hρ.coe_nnreal_ennreal).mpr
    filter_upwards [] with x hx
    have hx' : x ∈ tsupport ρ := subset_tsupport ρ (by simpa using hx)
    exact (L.hasFDerivAt.comp x (hψ x hx').hasFDerivAt).fderiv
  have hl := M.vanTrees_kernel_trace K ρ hc hI hs hi (L ∘ ψ)
    (fun x hx => L.differentiableAt.comp x (hψ x hx))
    ((D.integrable_comp hD).congr he.symm)
    (L ∘ T) (L.continuous.measurable.comp hT) (L.continuous.measurable.comp hψm)
  rw [integral_congr_ae he, D.integral_comp_comm hD] at hl
  simp only [A, D, ContinuousLinearMap.compL_apply, rectangularOperatorMatrix_comp,
    Matrix.transpose_mul, Matrix.mul_assoc, Function.comp_apply, map_sub] at hl ⊢
  exact hl

end RegularExperiment
end FormalDP
end
