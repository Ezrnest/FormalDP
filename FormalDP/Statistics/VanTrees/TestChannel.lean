import FormalDP.Statistics.VanTrees.TestRisk
import FormalDP.Statistics.VanTrees.ProjectedRisk

/-!
# Van Trees bounds after a channel for weakly differentiable experiments

Construct one jointly measurable version of the output score. It agrees
with the pointwise projection for every parameter, so one may integrate
the canonical Fisher field without assuming measurability of the chosen
pointwise representatives.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
variable {p d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (K : Kernel (E p) Y) [IsMarkovKernel K] (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hs : ∀ θ, q θ ≠ 0 → HasTestScoreAt K θ (s θ))
    (hb : BayesScoreIdentity K (c1PriorScore q hc hI) s)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "rπ" => c1PriorScore q hc hI
variable {W : Type*} [MeasurableSpace W] [MeasurableSpace.CountableOrCountablyGenerated (E p) W]
    (L : Kernel Y W) [IsMarkovKernel L]
    (hm : Measurable (fun z : E p × Y => (s z.1).toFun z.2))

variable (hi : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ))))
    (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))
local notation "Jout" => averageFisherMatrix (L ∘ₖ K) πq (fun θ => kernelScore (s θ) L)

namespace HasTestScoreAt

/-- At each parameter the score is defined up to observation-null sets. -/
theorem congr_ae {μ : E p → Measure Y} {θ : E p} {v u : Score (μ θ) p}
    (h : HasTestScoreAt μ θ v) (he : u.toFun =ᵐ[μ θ] v.toFun) :
    HasTestScoreAt μ θ u := by
  intro f hf C hC b
  have hh := h f hf C hC b
  convert! hh using 1
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

include hm in
theorem measurable_projection :
    ∃ t : ∀ θ, Score ((L ∘ₖ K) θ) p,
      Measurable (fun z : E p × W => (t z.1).toFun z.2) ∧
      ∀ θ, (t θ).toFun =ᵐ[(L ∘ₖ K) θ] (kernelScore (s θ) L).toFun := by
  let R : Kernel (E p) (Y × W) := {
    toFun θ := K θ ⊗ₘ L
    measurable' := by
      apply Measure.measurable_of_measurable_coe
      intro A hA
      simp only [Measure.compProd_apply hA]
      exact (Kernel.measurable_kernel_prodMk_left hA).lintegral_kernel
  }
  letI : IsMarkovKernel R := ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (K θ ⊗ₘ L))⟩
  let z : ∀ θ, Score (R θ) p := fun θ => jointScore (s θ) L
  have hz : Measurable (fun x : E p × Y × W => (z x.1).toFun x.2) :=
    hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have he (θ) : (R θ).map Prod.snd = (L ∘ₖ K) θ := Measure.snd_compProd _ _
  obtain ⟨t,ht,hu⟩ := exists_measurable_observedScore R z hz measurable_snd (L ∘ₖ K) he
  exact ⟨t,ht,fun θ => kernelScore_unique (s θ) L (t θ)
    (ht.stronglyMeasurable.comp_measurable measurable_prodMk_left) (hu θ)⟩

include hm in
/-- Projection preserves integrability of the Fisher trace under any
parameter measure. The joint version has the canonical information. -/
theorem projected_information (π₀ : Measure (E p))
    (hi : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) π₀) :
    ∃ t : ∀ θ, Score ((L ∘ₖ K) θ) p,
      Measurable (fun z : E p × W => (t z.1).toFun z.2) ∧
      (∀ θ, (t θ).toFun =ᵐ[(L ∘ₖ K) θ] (kernelScore (s θ) L).toFun) ∧
      Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (t θ)))) π₀ ∧
      averageFisherMatrix (L ∘ₖ K) π₀ t = averageFisherMatrix (L ∘ₖ K) π₀ (fun θ => kernelScore (s θ) L) := by
  obtain ⟨t, htm, he⟩ := measurable_projection K s L hm
  have hf (θ) : fisherInformation (t θ) = fisherInformation (kernelScore (s θ) L) :=
    fisherInformation_congr_ae _ _ (he θ)
  refine ⟨t,htm,he,?_,?_⟩
  · apply hi.mono' ((continuous_trace_operatorMatrix.comp_stronglyMeasurable
      (fisherInformation_stronglyMeasurable (L ∘ₖ K) t htm)).aestronglyMeasurable)
    filter_upwards [] with θ
    have hl := ((loewnerLE_iff_matrix _ _).mp (kernelScore_fisher_le (s θ) L)).trace_nonneg
    have hn := ((operatorMatrix_posSemidef_iff _).mpr
      (fisherInformation_positiveSemidefinite (t θ))).trace_nonneg
    rw [Matrix.trace_sub, sub_nonneg, ← hf] at hl
    rwa [Real.norm_eq_abs, abs_of_nonneg hn]
  · unfold averageFisherMatrix
    simp_rw [hf]
    rfl

include hs hm hi

omit [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))] in
/-- The output scores are jointly measurable after modification and
satisfy the test derivative identity with the original information. -/
theorem projection_field :
    ∃ t : ∀ θ, Score ((L ∘ₖ K) θ) p,
      Measurable (fun z : E p × W => (t z.1).toFun z.2) ∧
      (∀ θ, q θ ≠ 0 → HasTestScoreAt (L ∘ₖ K) θ (t θ)) ∧
      Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (t θ)))) πq ∧
      averageFisherMatrix (L ∘ₖ K) πq t = Jout := by
  obtain ⟨t,ht,he,hti,htf⟩ := projected_information K s L hm πq hi
  exact ⟨t,ht,fun θ hθ => congr_ae (μ := L ∘ₖ K) ((hs θ hθ).kernel L) (he θ),hti,htf⟩

end HasTestScoreAt

variable (ψ : E p → E d) (hψon : DifferentiableOn ℝ ψ (tsupport q))
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ)
    (hD : Integrable (fderiv ℝ ψ) (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))
    (hψm : Measurable ψ) (hcompact : HasCompactSupport q)
local notation "Dπ" => rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
local notation "Jπ" => operatorMatrix p (fisherInformation (rπ))
variable (T : W → E d) (hT : Measurable T)
include hm hi hD hψm hcompact hT

namespace BayesScoreIdentity
include hb hψon

theorem channel_matrix
    (he : MemLp (fun z : E p × W => T z.2 - ψ z.1) 2 (πq ⊗ₘ (L ∘ₖ K))) :
    (operatorMatrix d (secondMoment (fun z : E p × W => T z.2 - ψ z.1) he) -
      Dπ * (Jπ + Jout)⁻¹ * (Dπ).transpose).PosSemidef := by
  obtain ⟨t,ht,hv,hti,htf⟩ := HasTestScoreAt.projected_information K s L hm πq hi
  rw [← htf]
  exact vanTrees_matrix (L ∘ₖ K) q hc hI t ((hb.channel L).congr_ae hv)
    ψ hψon hD hψm hcompact
    ht.aestronglyMeasurable hti T hT he

theorem channel_trace :
    ENNReal.ofReal (Matrix.trace (Dπ * (Jπ + Jout)⁻¹ * (Dπ).transpose)) ≤
      ∫⁻ θ, ∫⁻ w, ENNReal.ofReal (‖T w - ψ θ‖^2) ∂(L ∘ₖ K) θ ∂πq := by
  obtain ⟨t,ht,hv,hti,htf⟩ := HasTestScoreAt.projected_information K s L hm πq hi
  rw [← htf]
  exact vanTrees_trace (L ∘ₖ K) q hc hI t ((hb.channel L).congr_ae hv)
    ψ hψon hD hψm hcompact
    ht.aestronglyMeasurable hti T hT

theorem channel_contrast {r : ℕ} (R : E d →L[ℝ] E r) :
    let A := rectangularOperatorMatrix R
    ENNReal.ofReal (Matrix.trace (A *
      (Dπ * (Jπ + Jout)⁻¹ * (Dπ).transpose) * A.transpose)) ≤
      ∫⁻ θ, ∫⁻ w, ENNReal.ofReal (‖R (T w - ψ θ)‖^2) ∂(L ∘ₖ K) θ ∂πq := by
  intro A
  obtain ⟨t,ht,hv,hti,htf⟩ := HasTestScoreAt.projected_information K s L hm πq hi
  rw [← htf]
  exact vanTrees_contrast (L ∘ₖ K) q hc hI t ((hb.channel L).congr_ae hv)
    ψ hψon hD hψm hcompact
    ht.aestronglyMeasurable hti T hT R

end BayesScoreIdentity

namespace HasTestScoreAt
include hs hψ

theorem channel_matrix
    (he : MemLp (fun z : E p × W => T z.2 - ψ z.1) 2 (πq ⊗ₘ (L ∘ₖ K))) :
    (operatorMatrix d (secondMoment (fun z : E p × W => T z.2 - ψ z.1) he) -
      Dπ * (Jπ + Jout)⁻¹ * (Dπ).transpose).PosSemidef := by
  obtain ⟨t,ht,hd,hti,htf⟩ := projection_field K q s hs L hm hi
  rw [← htf]
  exact vanTrees_matrix (L ∘ₖ K) q hc hI t hd ψ hψ hD hψm hcompact
    ht.aestronglyMeasurable hti T hT he

theorem channel_trace :
    ENNReal.ofReal (Matrix.trace (Dπ * (Jπ + Jout)⁻¹ * (Dπ).transpose)) ≤
      ∫⁻ θ, ∫⁻ w, ENNReal.ofReal (‖T w - ψ θ‖^2) ∂(L ∘ₖ K) θ ∂πq := by
  obtain ⟨t,ht,hd,hti,htf⟩ := projection_field K q s hs L hm hi
  rw [← htf]
  exact vanTrees_trace (L ∘ₖ K) q hc hI t hd ψ hψ hD hψm hcompact
    ht.aestronglyMeasurable hti T hT

theorem channel_contrast {r : ℕ} (R : E d →L[ℝ] E r) :
    let A := rectangularOperatorMatrix R
    ENNReal.ofReal (Matrix.trace (A *
      (Dπ * (Jπ + Jout)⁻¹ * (Dπ).transpose) * A.transpose)) ≤
      ∫⁻ θ, ∫⁻ w, ENNReal.ofReal (‖R (T w - ψ θ)‖^2) ∂(L ∘ₖ K) θ ∂πq := by
  intro A
  obtain ⟨t,ht,hd,hti,htf⟩ := projection_field K q s hs L hm hi
  rw [← htf]
  exact vanTrees_contrast (L ∘ₖ K) q hc hI t hd ψ hψ hD hψm hcompact
    ht.aestronglyMeasurable hti T hT R

end HasTestScoreAt
end FormalDP
end
