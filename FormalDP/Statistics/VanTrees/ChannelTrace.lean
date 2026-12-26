import FormalDP.LinearAlgebra.InformationTrace
import FormalDP.LinearAlgebra.TraceVariational
import FormalDP.Statistics.VanTrees.BoundaryRisk
import FormalDP.Statistics.VanTrees.CompactDomain
import FormalDP.Statistics.VanTrees.TestChannel

/-!
# A scalar van Trees bound after an observation channel

For the identity target, a prior-almost-sure bound on the trace of the
projected Fisher information suffices. The risk is evaluated under the
actual output kernel and may be infinite.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {p : ℕ} {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

/-- The trace of the averaged information equals the average score energy. -/
theorem averageFisherMatrix_trace {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ]
    (K : Kernel A X) [IsMarkovKernel K] (s : ∀ θ, Score (K θ) p)
    (hs : MemLp (fun z : A × X => (s z.1).toFun z.2) 2 (μ ⊗ₘ K)) :
    (averageFisherMatrix K μ s).trace =
      ∫ θ, Matrix.trace (operatorMatrix p (fisherInformation (s θ))) ∂μ := by
  have he : averageFisherMatrix K μ s =
      operatorMatrix p (secondMoment (fun z : A × X => (s z.1).toFun z.2) hs) :=
    Matrix.ext fun i j => (experimentScore_secondMoment_matrix K s hs i j).symm
  rw [he, secondMoment_trace, Measure.integral_compProd hs.norm.integrable_sq]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [← secondMoment_score, secondMoment_trace]

/-- A scalar information cap for an arbitrary parameter-independent channel.
Only the input score needs a jointly measurable representative. -/
theorem BayesScoreIdentity.channel_trace_bound {Θ : Set (E p)}
    [MeasurableSpace.CountableOrCountablyGenerated (E p) W]
    (π : CompactPrior Θ) (input : Kernel (E p) X) [IsMarkovKernel input]
    (s : ∀ θ, Score (input θ) p) (hb : BayesScoreIdentity input π.score s)
    (K : Kernel X W) [IsMarkovKernel K]
    (hm : Measurable (fun z : E p × X => (s z.1).toFun z.2))
    (hi : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) π.law)
    (cap : E p → ℝ) (hc : Integrable cap π.law)
    (hle : ∀ᵐ θ ∂π.law,
      Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (s θ) K))) ≤ cap θ)
    (f : W → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace + ∫ θ, cap θ ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ w, ENNReal.ofReal (‖f w - θ‖^2) ∂(K ∘ₖ input) θ ∂π.law := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · simp [hp]
  let : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨t, ht, he, hti, hJ⟩ := HasTestScoreAt.projected_information input s K hm π.law hi
  have hs := experimentScore_memLp_of_integrable_trace (K ∘ₖ input) t ht.aestronglyMeasurable hti
  have hpos := π.posDef.add_posSemidef (averageFisherMatrix_posSemidef (K ∘ₖ input) t hs)
  have htrace : (π.information + averageFisherMatrix (K ∘ₖ input) π.law t).trace ≤
      π.information.trace + ∫ θ, cap θ ∂π.law := by
    rw [Matrix.trace_add, averageFisherMatrix_trace _ _ hs]
    refine add_le_add_right (integral_mono_ae hti hc ?_) _
    filter_upwards [hle] with θ hθ
    rwa [fisherInformation_congr_ae _ _ (he θ)]
  refine (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_left
    (sq_nonneg (p : ℝ)) hpos.trace_pos htrace).trans (dim_sq_div_trace_le_trace_inv hpos))).trans ?_
  rw [hJ, ← π.fisher]
  let I := ContinuousLinearMap.id ℝ (E p)
  have hd : fderiv ℝ I = fun _ => I := funext fun _ => I.hasFDerivAt.fderiv
  have hid : rectangularOperatorMatrix I = 1 := LinearMap.toMatrix_id _
  have hv := BayesScoreIdentity.channel_trace input π.density π.smooth π.energy s hb K hm hi
    I I.differentiable.differentiableOn (by rw [hd]; exact integrable_const _)
    I.continuous.measurable π.hasCompactSupport f hf
  simpa only [hd, integral_const, probReal_univ, one_smul, hid, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one] using! hv

/-- Deterministic postprocessing preserves the extended squared loss, even for
non-square-integrable estimators and arbitrary measurable output spaces. -/
theorem readout_loss (K : Kernel X W) (f : W → E p) (hf : Measurable f)
    (μ : Measure X) (θ : E p) :
    (∫⁻ v, ENNReal.ofReal (‖v - θ‖^2) ∂μ.bind (K.map f)) =
    ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂μ.bind K := by
  have he : μ.bind (K.map f) = (μ.bind K).map f := by
    rw [Measure.map_bind K.aemeasurable hf.aemeasurable]
    exact congrArg (Measure.bind μ) <| funext fun x => Kernel.map_apply K hf x
  rw [he, lintegral_map _ hf]
  exact ((measurable_id.sub measurable_const).norm.pow_const 2).ennreal_ofReal

namespace RegularExperiment

variable {Θ : Set (E p)} (M : RegularExperiment (interior Θ) X) (π : CompactPrior Θ)

/-- The original information field need only agree with the regular version
on a prior-full set. This allows arbitrary extensions outside the interior. -/
theorem integrable_norm_iff_trace (J : E p → (E p →L[ℝ] E p))
    (he : (fun θ => fisherInformation (M.score θ)) =ᵐ[π.law] J) :
    Integrable (fun θ => ‖J θ‖) π.law ↔
      Integrable (fun θ => Matrix.trace (operatorMatrix p (J θ))) π.law := by
  have hm : AEStronglyMeasurable J π.law :=
    (fisherInformation_stronglyMeasurable M.law M.score M.measurable_score).aestronglyMeasurable.congr he
  constructor
  · intro hi
    let tr := (Matrix.traceLinearMap (Fin p) ℝ ℝ).comp (operatorMatrix p).toLinearEquiv.toLinearMap
    exact tr.toContinuousLinearMap.integrable_comp ((integrable_norm_iff hm).mp hi)
  · intro ht
    refine ht.mono' hm.norm ?_
    filter_upwards [he] with θ hθ
    rw [Real.norm_of_nonneg (norm_nonneg _),
      ← show fisherInformation (M.score θ) = J θ from hθ]
    exact finite_dimensional_operator_norm_le_trace _ (fisherInformation_positiveSemidefinite _)

/-- A cap on the score projected onto the *estimate* suffices. Both the
independent-record and iid diameter bounds apply to this same experiment.
The original output space need not be countably generated. -/
theorem readout_trace_bound (hb : M.BoundedOnPrior π.density)
    (hi : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (M.score θ)))) π.law)
    (K : Kernel X W) [IsMarkovKernel K] (f : W → E p) (hf : Measurable f)
    (cap : E p → ℝ) (hc : Integrable cap π.law)
    (hle : letI := Kernel.IsMarkovKernel.map K hf
           ∀ᵐ θ ∂π.law,
             Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (M.score θ) (K.map f)))) ≤
               cap θ) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace + ∫ θ, cap θ ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ w, ENNReal.ofReal (‖f w - θ‖^2) ∂(M.law θ).bind K ∂π.law := by
  let := Kernel.IsMarkovKernel.map K hf
  have hid := M.bayes_identity π.density π.smooth π.energy π.inside hb hi
  exact (BayesScoreIdentity.channel_trace_bound π M.law M.score hid (K.map f)
    M.measurable_score hi cap hc hle id measurable_id).trans_eq
    (lintegral_congr fun θ => readout_loss K f hf _ θ)

end RegularExperiment

end FormalDP
end
